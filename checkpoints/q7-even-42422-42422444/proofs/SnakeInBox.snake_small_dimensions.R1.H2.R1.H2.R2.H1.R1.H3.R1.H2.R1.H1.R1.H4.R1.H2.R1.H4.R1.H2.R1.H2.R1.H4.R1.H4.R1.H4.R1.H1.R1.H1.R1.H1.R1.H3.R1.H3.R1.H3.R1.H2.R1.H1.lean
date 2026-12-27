import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s39657 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522857) (lf 8781532961585907662860) (lf 57349)) (node (lf 10805813393) (lf 1008922873824018516) (lf 10805813393) (lf 10805813393)) (node (lf 118211393167559) (lf 7896161321232462676012) (lf 118211393167559) (lf 118211393167559)) (node (lf 123709823778976) (lf 9371954913417183887446) (lf 123709823778976) (lf 123709823778976))) (node (node (lf 13490069641) (lf 3391845) (lf 999881586957287446) (lf 13490069641)) (node (lf 10994466657705893576714) (lf 7895981168451274506268) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1695823) (lf 1117002666804314164) (lf 1695823) (lf 1695823)) (node (lf 1071985919098699946) (lf 1103496267042521096) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 14026940553) (lf 1008892087766876188) (lf 111062083518506) (lf 14026940553)) (node (lf 132503030833297) (lf 9371927859933582409756) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698569875) (lf 8043744286519220420662) (lf 14698569875) (lf 14698569875)) (node (lf 811091) (lf 134701180977188) (lf 811091) (lf 811091))) (node (node (lf 101165137297544) (lf 125353386082356) (lf 101165137297544) (lf 101165137297544)) (node (lf 69823216672815) (lf 954873077803057192) (lf 69823216672815) (lf 69823216672815)) (node (lf 122610245066907) (lf 1080990361923141696) (lf 122610245066907) (lf 122610245066907)) (node (lf 140204243140798) (lf 693629115311538184) (lf 140204243140798) (lf 140204243140798)))) (node (node (node (lf 1204359) (lf 3473719) (lf 7305604288900155785236) (lf 1204359)) (node (lf 12013838499) (lf 1080981565829988363) (lf 12013838499) (lf 12013838499)) (node (lf 48933703852101) (lf 8634058105779951190060) (lf 48933703852101) (lf 48933703852101)) (node (lf 15772442787) (lf 9371972930014716657754) (lf 15772442787) (lf 15772442787))) (node (node (lf 95117487743109) (lf 3285391) (lf 96767761055776) (lf 95117487743109)) (node (lf 24741897609229) (lf 1035913683047710748) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972619) (lf 1080981565829988404) (lf 14966972619) (lf 14966972619)) (node (lf 69826572574823) (lf 1103503963892465676) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14161207443) (lf 116557292929064) (lf 12752191550) (lf 14161207443)) (node (lf 1466515) (lf 9371999917527620468764) (lf 1466515) (lf 1466515)) (node (lf 1098999269653250196) (lf 9371981917422762115126) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2007269) (lf 1103490772168654896) (lf 2007269) (lf 2007269))) (node (node (lf 2214830107) (lf 139646432870411) (lf 2214830107) (lf 2214830107)) (node (lf 1441187619047604256) (lf 1117015860944044072) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1810589) (lf 8265105225299742343240) (lf 1810589) (lf 1810589)) (node (lf 3383707) (lf 936849886690279432) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2483134469) (lf 3342663) (lf 8191237155624174780436) (lf 2483134469)) (node (lf 88253503491431971867082756) (lf 1144037459715145824) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 58829979639883) (lf 9372026947921477763116) (lf 58829979639883) (lf 58829979639883)) (node (lf 61029808136231) (lf 9371999954911015813216) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1187979) (lf 3473785) (lf 122056528871456) (lf 1187979)) (node (lf 4228259887) (lf 1035913683047809052) (lf 4228259887) (lf 4228259887)) (node (lf 14027448521) (lf 1035953265466703924) (lf 14027448521) (lf 14027448521)) (node (lf 140203907735759) (lf 1103503964429336596) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14295474325) (lf 954857688062918700) (lf 891817185730150462) (lf 14295474325)) (node (lf 101717107859607) (lf 1116987273641295912) (lf 101717107859607) (lf 101717107859607)) (node (lf 118211661586583) (lf 1026937269984591936) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130743) (lf 1103496271203270726) (lf 16712130743) (lf 16712130743))) (node (node (lf 2214846487) (lf 116553870213131) (lf 2214846487) (lf 2214846487)) (node (lf 46734143692867) (lf 981879282806980652) (lf 46734143692867) (lf 46734143692867)) (node (lf 123710025162911) (lf 8412679184486756958292) (lf 123710025162911) (lf 123710025162911)) (node (lf 3260687) (lf 9127526408) (lf 3260687) (lf 3260687)))) (node (node (node (lf 73735) (lf 3178841) (lf 8191093041535610290198) (lf 73735)) (node (lf 127005875298467) (lf 774704900767809564) (lf 127005875298467) (lf 127005875298467)) (node (lf 14832722117) (lf 119852807749684) (lf 14832722117) (lf 14832722117)) (node (lf 61030076801099) (lf 9150666053121420951658) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1140957193) (lf 774704900767711243) (lf 891813892429758502) (lf 1140957193)) (node (lf 16040452263) (lf 8486457122796149047324) (lf 16040452263) (lf 16040452263)) (node (lf 8855446076609906933904) (lf 954863182198341686) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 62129856716849) (lf 16442933274) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 118209782145171) (lf 4295393287) (lf 13288276038) (lf 118209782145171)) (node (lf 12819259547) (lf 954863182198259752) (lf 12819259547) (lf 12819259547)) (node (lf 66526426865737) (lf 1035947767908483136) (lf 66526426865737) (lf 66526426865737)) (node (lf 2007277) (lf 7305541231908302716936) (lf 2007277) (lf 2007277))) (node (node (lf 12819095703) (lf 128651921014848) (lf 12819095703) (lf 12819095703)) (node (lf 13490495621) (lf 954857684640202796) (lf 13490495621) (lf 13490495621)) (node (lf 1843297) (lf 8855491114249139077204) (lf 1843297) (lf 1843297)) (node (lf 3293467) (lf 8191048000041778364428) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 155659) (lf 3178801) (lf 114358605185036) (lf 155659)) (node (lf 1008894837821505680) (lf 1080980466318344203) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 7896134315035445444742) (lf 8634031084182186917932) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7181492323) (lf 9150621006130030886998) (lf 7181492323) (lf 7181492323))) (node (node (lf 221195) (lf 3539301) (lf 828750302701420570) (lf 221195)) (node (lf 11611234467) (lf 8633850931400998748188) (lf 11611234467) (lf 11611234467)) (node (lf 7449747535) (lf 1008922871206674484) (lf 7449747535) (lf 7449747535)) (node (lf 15906726061) (lf 1103512759717183496) (lf 15906726061) (lf 15906726061))) (node (node (lf 1204243) (lf 1144000075715018759) (lf 101166881636400) (lf 1204243)) (node (lf 1080961229026328720) (lf 8855446047466539712540) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 46734814781461) (lf 9150548930943806783542) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023669) (lf 134702523793446) (lf 2023669) (lf 2023669))) (node (node (lf 10404098780955983101962) (lf 126450682724363) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 11732696719070564040734) (lf 1035944469373550632) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 999920078253867162) (lf 1117021358502264896) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3187075) (lf 87970057289736) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335435) (lf 3309887) (lf 7231844334202947633172) (lf 1335435)) (node (lf 15235080355) (lf 1144031962425442390) (lf 15235080355) (lf 15235080355)) (node (lf 12101460473106039078920) (lf 8855446056262632734764) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 195719848542276) (lf 8855491117547673960538) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 11611021453) (lf 3441009) (lf 12349341728) (lf 11611021453)) (node (lf 97318390292621) (lf 1144000075715215388) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040845519) (lf 1026940568519524404) (lf 16040845519) (lf 16040845519)) (node (lf 69826572574767) (lf 1103466581033435156) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1220629) (lf 136348770959400) (lf 999907981276201030) (lf 1220629)) (node (lf 1499191) (lf 94561490010152) (lf 1499191) (lf 1499191)) (node (lf 52232775721031) (lf 963880277192015936) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121147495) (lf 134702926594110) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214830101) (lf 963870384875814966) (lf 2214830101) (lf 2214830101)) (node (lf 5033746499) (lf 1053968763756265512) (lf 5033746499) (lf 5033746499)) (node (lf 69825498701911) (lf 8265123239698251857992) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260681) (lf 7305766411889671651336) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630814725) (lf 3178833) (lf 8191246162823429537812) (lf 4630814725)) (node (lf 125355869642914) (lf 1117018061242564708) (lf 125355869642914) (lf 125355869642914)) (node (lf 13893198019) (lf 963870381587218484) (lf 13893198019) (lf 13893198019)) (node (lf 131407143526567) (lf 8855473108646722584676) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1695889) (lf 3219847) (lf 93469494558756) (lf 1695889)) (node (lf 7449468971) (lf 1144000075715313692) (lf 7449468971) (lf 7449468971)) (node (lf 132505178595529) (lf 1144039658134208564) (lf 132505178595529) (lf 132505178595529)) (node (lf 131407411994799) (lf 1103472078725873686) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1237015) (lf 981879285827190828) (lf 122058542137406) (lf 1237015)) (node (lf 105015642742935) (lf 109955995041832) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108007568553951382) (lf 1117009263874179136) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577781975) (lf 16443326538) (lf 16577781975) (lf 16577781975))) (node (node (lf 4228112411) (lf 117657073008704) (lf 4228112411) (lf 4228112411)) (node (lf 46734143692805) (lf 1053936877918650412) (lf 46734143692805) (lf 46734143692805)) (node (lf 140202699612375) (lf 9371909876321398472788) (lf 140202699612375) (lf 140202699612375)) (node (lf 3195157) (lf 828743704692031500) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1122439) (lf 3440987) (lf 7305658333195195957270) (lf 1122439)) (node (lf 1035927981061849222) (lf 963856087935942684) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15906463885) (lf 128649974513716) (lf 15906463885) (lf 15906463885)) (node (lf 1630363545429098538) (lf 1103458883646619656) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 2214731785) (lf 85771235524636) (lf 107763280150566) (lf 2214731785)) (node (lf 62125695688745) (lf 9371900838335818137628) (lf 62125695688745) (lf 62125695688745)) (node (lf 5704933443) (lf 1026920777310011446) (lf 5704933443) (lf 5704933443)) (node (lf 202317723467824) (lf 1103478676466827296) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 10134659209) (lf 109960223064116) (lf 114362765934666) (lf 10134659209)) (node (lf 12752142490) (lf 1035927976698888232) (lf 12752142490) (lf 12752142490)) (node (lf 12691900407449987498056) (lf 1144034160575987776) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 2089087) (lf 5903624711100845686792) (lf 2089087) (lf 2089087))) (node (node (lf 1318945) (lf 131948912050187) (lf 1318945) (lf 1318945)) (node (lf 15369674949) (lf 1026915279751872556) (lf 15369674949) (lf 15369674949)) (node (lf 53332287299617) (lf 9372062998708729348180) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277089) (lf 7305631306099873546252) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 548899) (lf 3277107) (lf 8781650055176219508748) (lf 548899)) (node (lf 3422855203) (lf 981902375571374166) (lf 3422855203) (lf 3422855203)) (node (lf 8486466157489704943750) (lf 8043744281021662281772) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15504023779) (lf 9372026971011221946454) (lf 15504023779) (lf 15504023779))) (node (node (lf 1269899) (lf 3457383) (lf 87971265249306) (lf 1269899)) (node (lf 15772016811) (lf 819740897712701468) (lf 15772016811) (lf 15772016811)) (node (lf 6375989319) (lf 1080980466318344244) (lf 6375989319) (lf 6375989319)) (node (lf 1941733) (lf 1103472078054785036) (lf 1941733) (lf 1941733))) (node (node (lf 1812127763) (lf 94560953106443) (lf 891809489148756016) (lf 1812127763)) (node (lf 3691421747) (lf 8855464061865049227292) (lf 3691421747) (lf 3691421747)) (node (lf 12544182333624451366932) (lf 9150566945342316298294) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2023651) (lf 134701315194918) (lf 2023651) (lf 2023651))) (node (node (lf 14698127515) (lf 128652189450292) (lf 14698127515) (lf 14698127515)) (node (lf 17114325167) (lf 1144030862041055272) (lf 17114325167) (lf 17114325167)) (node (lf 14832853205) (lf 7896161336625625464904) (lf 14832853205) (lf 14832853205)) (node (lf 3285391) (lf 738665111585325064) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597603) (lf 3178821) (lf 8191075026037589147668) (lf 1597603)) (node (lf 1351717) (lf 1080983766665396314) (lf 1351717) (lf 1351717)) (node (lf 114912455598217) (lf 9371972904725949218860) (lf 114912455598217) (lf 114912455598217)) (node (lf 195719848296484) (lf 8855464099248444571744) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 11611119757) (lf 3391859) (lf 882793493800976416) (lf 11611119757)) (node (lf 792728653582860428) (lf 8412535038512355262492) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62128917192783) (lf 1117012562409111604) (lf 62128917192783) (lf 62128917192783)) (node (lf 110621361574202983892762670) (lf 1103475377126588436) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 46732801187861) (lf 94561490010123) (lf 13960151120) (lf 46732801187861)) (node (lf 11437512784544503578662) (lf 954857684640038952) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 47834326425623) (lf 1035937872303685696) (lf 47834326425623) (lf 47834326425623)) (node (lf 8523800663) (lf 16443179096) (lf 8523800663) (lf 8523800663))) (node (node (lf 88521223348365) (lf 1116992772475125814) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235326147) (lf 1144042956669141032) (lf 15235326147) (lf 15235326147)) (node (lf 105785658228184424395685918) (lf 8855446071655795523656) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3195149) (lf 7674737322161552801800) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221568645) (lf 3375445) (lf 114359142055956) (lf 13221568645)) (node (lf 1368103) (lf 1144040758518464614) (lf 1368103) (lf 1368103)) (node (lf 15772246211) (lf 1035927976698888244) (lf 15772246211) (lf 15772246211)) (node (lf 135805189808295) (lf 9371999957110039068772) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1302663) (lf 3408255) (lf 855774095059959844) (lf 1302663)) (node (lf 11879702699) (lf 8265042150715703230492) (lf 11879702699) (lf 11879702699)) (node (lf 14027399313) (lf 1144040757645852724) (lf 14027399313) (lf 14027399313)) (node (lf 140203773452463) (lf 1103496267982045206) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10256777044239291965446) (lf 1035922481624170540) (lf 999906875724726340) (lf 10256777044239291965446)) (node (lf 9076653869361651925158) (lf 123151745187880) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348821) (lf 1026938369496236096) (lf 53332287348821) (lf 53332287348821)) (node (lf 206716307161176) (lf 134705073340504) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 6375858207) (lf 123154362794048) (lf 6375858207) (lf 6375858207)) (node (lf 97926681115941660810297348) (lf 819749694476828716) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 140202699579599) (lf 8855446078252865290324) (lf 140202699579599) (lf 140202699579599)) (node (lf 3211543) (lf 828744804203675660) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1122313) (lf 3318163) (lf 891813891356016662) (lf 1122313)) (node (lf 22542605918217) (lf 1035913683047612444) (lf 22542605918217) (lf 22542605918217)) (node (lf 14832771213) (lf 954873077803057204) (lf 14832771213) (lf 14832771213)) (node (lf 131407546245347) (lf 1103472077786349576) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 5436088337) (lf 85766202163211) (lf 936839987864404006) (lf 5436088337)) (node (lf 62126769446957) (lf 9150548916650155622428) (lf 62126769446957) (lf 62126769446957)) (node (lf 14430150867) (lf 1144014369366474806) (lf 14430150867) (lf 14430150867)) (node (lf 132507124990160) (lf 1103496268653133856) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 12416376969) (lf 117656804573236) (lf 15972810840) (lf 12416376969)) (node (lf 532533) (lf 117653516058664) (lf 532533) (lf 532533)) (node (lf 1558297154224275482) (lf 1117015860944044096) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 1720444884563509310) (lf 666607517547266056) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10625612834976808796176) (lf 139646432968715) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 8412670170696942895236) (lf 1116987273641459756) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1585320401054597152) (lf 8634058128869695373398) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3162407) (lf 91268860657676) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204357) (lf 3473717) (lf 8191029990041315360788) (lf 1204357)) (node (lf 3422904355) (lf 1026938369496236043) (lf 3422904355) (lf 3422904355)) (node (lf 40136939708425) (lf 9371909854331165917228) (lf 40136939708425) (lf 40136939708425)) (node (lf 15772475619) (lf 8855446081551400173658) (lf 15772475619) (lf 15772475619))) (node (node (lf 9887580933094851559428) (lf 3441003) (lf 122056126218266) (lf 9887580933094851559428)) (node (lf 26941055131685) (lf 963856087936040988) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448519) (lf 1008923970718318644) (lf 14027448519) (lf 14027448519)) (node (lf 62129856929895) (lf 1103486371706159116) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10403094675) (lf 9060220968) (lf 11811881008) (lf 10403094675)) (node (lf 1499315) (lf 8855473069064303984668) (lf 1499315) (lf 1499315)) (node (lf 1098999269653364932) (lf 8855464076158700388406) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1859763) (lf 134702523826218) (lf 1859763) (lf 1859763))) (node (node (lf 8043492070650799079562) (lf 136348502523956) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1144019320927797406) (lf 1026940568519524392) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1843421) (lf 8855392028460266979400) (lf 1843421) (lf 1843421)) (node (lf 3449251) (lf 91268592222216) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1409359877) (lf 3211591) (lf 91269397528596) (lf 1409359877)) (node (lf 55528357437477) (lf 1026943867054456843) (lf 55528357437477) (lf 55528357437477)) (node (lf 110514207752328) (lf 8855491092258906521644) (lf 110514207752328) (lf 110514207752328)) (node (lf 1099004218327990436) (lf 9150621011627589025888) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 385035) (lf 3375481) (lf 111061412429856) (lf 385035)) (node (lf 1062946280693858444) (lf 963856087936139292) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12396716465226540187664) (lf 1053965465221333044) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 132507192090799) (lf 1103489670777962516) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10537312403) (lf 94567060209708) (lf 14899675230) (lf 10537312403)) (node (lf 101717107957927) (lf 1026915279751708712) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511405016791359471638) (lf 1144024264971190336) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7986667575) (lf 16443228222) (lf 7986667575) (lf 7986667575))) (node (node (lf 990878240020267148) (lf 109960223064128) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14161633475) (lf 94562295382060) (lf 14161633475) (lf 14161633475)) (node (lf 140202833862875) (lf 9371972920119112007752) (lf 140202833862875) (lf 140202833862875)) (node (lf 3326221) (lf 909801897425715208) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11074183301) (lf 3359063) (lf 130851816718356) (lf 11074183301)) (node (lf 88859811084653856798556166) (lf 1144042956669141003) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027415749) (lf 1144014369366392884) (lf 14027415749) (lf 14027415749)) (node (lf 1108012517094375590) (lf 9371999958209550696550) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1695903) (lf 9060220939) (lf 11006574628) (lf 1695903)) (node (lf 11745452199) (lf 7896161312436369653788) (lf 11745452199) (lf 11745452199)) (node (lf 132506252353737) (lf 1117024657037197364) (lf 132506252353737) (lf 132506252353737)) (node (lf 9372026984762365821102) (lf 1103469879971020826) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 14429642899) (lf 1144008871808172043) (lf 909835982286176326) (lf 14429642899)) (node (lf 9076653868811560468630) (lf 131948911951912) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769431) (lf 1117010363385823296) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712122612) (lf 16443621486) (lf 16712122612) (lf 16712122612))) (node (node (lf 14966595743) (lf 125351036977163) (lf 14966595743) (lf 14966595743)) (node (lf 15369543875) (lf 8043600165833586163756) (lf 15369543875) (lf 15369543875)) (node (lf 9371954918371161194654) (lf 9150611997831264501844) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3326231) (lf 7231817308207136849932) (lf 3326231) (lf 3326231)))) (node (node (node (lf 9740205152082650513412) (lf 3440993) (lf 891795195497594902) (lf 9740205152082650513412)) (node (lf 1333088032240467976) (lf 774704901304713244) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1062963874826322060) (lf 1026930672914726964) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 1071986469458690250) (lf 1103486371437723656) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 11879456909) (lf 981870486713761803) (lf 122056931524646) (lf 11879456909)) (node (lf 91880723694654925561987088) (lf 8486484144393913319452) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14698602707) (lf 8855337975369133785142) (lf 14698602707) (lf 14698602707)) (node (lf 132506990543024) (lf 134702523777060) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 12416458889) (lf 119852807651339) (lf 12416458889) (lf 12416458889)) (node (lf 434205) (lf 128649974513704) (lf 434205) (lf 434205)) (node (lf 122610379350171) (lf 1080989262411497536) (lf 122610379350171) (lf 122610379350171)) (node (lf 140204310257855) (lf 675614716802023432) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10625756967207516209168) (lf 1144024265575612488) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 98531217785703672605851654) (lf 8265042159511796252716) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123709958095056) (lf 8486511197877514797142) (lf 123709958095056) (lf 123709958095056)) (node (lf 3309863) (lf 936849886958714892) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 155653) (lf 3195179) (lf 891789697939456012) (lf 155653)) (node (lf 15100813469) (lf 1008922871206674443) (lf 15100813469) (lf 15100813469)) (node (lf 127008023060679) (lf 8043735273822407524396) (lf 127008023060679) (lf 127008023060679)) (node (lf 1859683) (lf 9150611998930776129622) (lf 1859683) (lf 1859683))) (node (node (lf 900799099506311300) (lf 3424613) (lf 10067050518) (lf 900799099506311300)) (node (lf 90068884478223274941366282) (lf 8043555121041219354652) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465227) (lf 1144024264971190324) (lf 5436465227) (lf 5436465227)) (node (lf 16175177963) (lf 134699301928968) (lf 16175177963) (lf 16175177963))) (node (node (lf 11879587985) (lf 1053928081825431563) (lf 11409227818) (lf 11879587985)) (node (lf 97318457409680) (lf 8412724189696705167388) (lf 97318457409680) (lf 97318457409680)) (node (lf 8043744303020015894674) (lf 8412679167994082541622) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 811059) (lf 1103503965503078436) (lf 811059) (lf 811059))) (node (node (lf 101165808402568) (lf 125351036878859) (lf 101165808402568) (lf 101165808402568)) (node (lf 69823216672799) (lf 1144024264971190312) (lf 69823216672799) (lf 69823216672799)) (node (lf 122610245001371) (lf 1117019159478976576) (lf 122610245001371) (lf 122610245001371)) (node (lf 140203706269886) (lf 7305631303900850290696) (lf 140203706269886) (lf 140203706269886)))) (node (node (node (lf 1335431) (lf 3522871) (lf 693635712381304852) (lf 1335431)) (node (lf 15235063971) (lf 1080981567642140758) (lf 15235063971) (lf 15235063971)) (node (lf 44535120437257) (lf 8855419034664868462636) (lf 44535120437257) (lf 44535120437257)) (node (lf 8634112179769926238370) (lf 8855473103149164445786) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 9731940485) (lf 3342703) (lf 891813892027105312) (lf 9731940485)) (node (lf 3288703013) (lf 1053928081825628188) (lf 3288703013) (lf 3288703013)) (node (lf 16040714443) (lf 1117010363385823284) (lf 16040714443) (lf 16040714443)) (node (lf 62129856897103) (lf 16442818572) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 12013756563) (lf 117656804573224) (lf 13154844740) (lf 12013756563)) (node (lf 3557187621) (lf 9150666010240467468316) (lf 3557187621) (lf 3557187621)) (node (lf 1761367) (lf 9150639002936354357302) (lf 1761367) (lf 1761367)) (node (lf 2007253) (lf 1103496269726875696) (lf 2007253) (lf 2007253))) (node (node (lf 15944730714125) (lf 100064618348598) (lf 15944730714125) (lf 15944730714125)) (node (lf 1597507) (lf 1080989262411497512) (lf 1597507) (lf 1597507)) (node (lf 1826911) (lf 8412679177889687191624) (lf 1826911) (lf 1826911)) (node (lf 3178761) (lf 101164197281800) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630618117) (lf 3457353) (lf 107762072190996) (lf 4630618117)) (node (lf 125905692565667) (lf 1053967664244621323) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979607107) (lf 100059853537332) (lf 58829979607107) (lf 58829979607107)) (node (lf 13208400242012121219142) (lf 9150666047623862812768) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1187975) (lf 3506553) (lf 130852622024736) (lf 1187975)) (node (lf 7449485359) (lf 1053928081825726492) (lf 7449485359) (lf 7449485359)) (node (lf 15101206735) (lf 1053967664244621364) (lf 15101206735) (lf 15101206735)) (node (lf 140203907735727) (lf 16442884116) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14295408773) (lf 954857684640038923) (lf 108864402407486) (lf 14295408773)) (node (lf 105015642841255) (lf 1144008871808172072) (lf 105015642841255) (lf 105015642841255)) (node (lf 122609976533143) (lf 1035944469373550656) (lf 122609976533143) (lf 122609976533143)) (node (lf 17114783975) (lf 134703462678598) (lf 17114783975) (lf 17114783975))) (node (node (lf 4228128799) (lf 116557561364544) (lf 4228128799) (lf 4228128799)) (node (lf 55530236715075) (lf 1008900880973856812) (lf 55530236715075) (lf 55530236715075)) (node (lf 140202833862863) (lf 8486466160781729382484) (lf 140202833862863) (lf 140202833862863)) (node (lf 3293455) (lf 1071931485487562760) (lf 3293455) (lf 3293455)))) (node (node (node (lf 188423) (lf 3342681) (lf 90170020102166) (lf 188423)) (node (lf 127005875364007) (lf 85765396955164) (lf 127005875364007) (lf 127005875364007)) (node (lf 15906463941) (lf 123151745286196) (lf 15906463941) (lf 15906463941)) (node (lf 61030076801067) (lf 9372026982006338224234) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 2214731789) (lf 85765396856839) (lf 101166210547750) (lf 2214731789)) (node (lf 16040583343) (lf 8634031075386093895708) (lf 16040583343) (lf 16040583343)) (node (lf 1728595) (lf 963870381587300406) (lf 1728595) (lf 1728595)) (node (lf 202317723713616) (lf 1103472079396962336) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 118209782210711) (lf 9060220980) (lf 1071965570348023878) (lf 118209782210711)) (node (lf 12819194011) (lf 963870381587218472) (lf 12819194011) (lf 12819194011)) (node (lf 66526963769417) (lf 1053962166686400576) (lf 66526963769417) (lf 66526963769417)) (node (lf 2007261) (lf 630578720528236552) (lf 2007261) (lf 2007261))) (node (node (lf 14966579351) (lf 128649974513675) (lf 14966579351) (lf 14966579351)) (node (lf 125908377215173) (lf 963864884029161516) (lf 125908377215173) (lf 125908377215173)) (node (lf 53332690018385) (lf 9371999948313946046548) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178785) (lf 8781343810401557757964) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 548875) (lf 3211569) (lf 999876089399148556) (lf 548875)) (node (lf 1335331) (lf 1117009264881107028) (lf 1335331) (lf 1335331)) (node (lf 8486430125394151096454) (lf 8855392013067104190508) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6913024067) (lf 9371981935014948159574) (lf 6913024067) (lf 6913024067))) (node (node (lf 352267) (lf 3359079) (lf 7231844337501482516506) (lf 352267)) (node (lf 129204227498147) (lf 8855211860285916020764) (lf 129204227498147) (lf 129204227498147)) (node (lf 5302214727) (lf 1026937269984591924) (lf 5302214727) (lf 5302214727)) (node (lf 16175177957) (lf 1103463281961631756) (lf 16175177957) (lf 16175177957))) (node (node (lf 1543675923) (lf 1144000076319801372) (lf 12349472816) (lf 1543675923)) (node (lf 131953275027600) (lf 9150593952646429409308) (lf 131953275027600) (lf 131953275027600)) (node (lf 48933972254741) (lf 8412697182392592056374) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007267) (lf 1103486373450989606) (lf 2007267) (lf 2007267))) (node (node (lf 10671595675) (lf 128649974415367) (lf 10671595675) (lf 10671595675)) (node (lf 12819292335) (lf 1053958868151468072) (lf 12819292335) (lf 12819292335)) (node (lf 999920078253801626) (lf 1144042956669141056) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3195139) (lf 6125057697579801018376) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597579) (lf 3350935) (lf 7305631310497920057364) (lf 1597579)) (node (lf 12013887651) (lf 1026940568519524363) (lf 12013887651) (lf 12013887651)) (node (lf 114912455614661) (lf 9150593961442522431532) (lf 114912455614661) (lf 114912455614661)) (node (lf 195719848542244) (lf 9371999951612480929882) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 95118293049477) (lf 3457393) (lf 8191210140623480274976) (lf 95118293049477)) (node (lf 95119232770189) (lf 819740898383806492) (lf 95119232770189) (lf 95119232770189)) (node (lf 8781650092566125297862) (lf 1035947767908483124) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826438324327) (lf 1103469879568367636) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 46731190509587) (lf 139647037456424) (lf 13289062470) (lf 46731190509587)) (node (lf 30239992635415) (lf 819749693805658152) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232775720983) (lf 981894675969933376) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121147479) (lf 134703463465030) (lf 8121147479) (lf 8121147479))) (node (node (lf 88521223397525) (lf 981884783385329718) (lf 88521223397525) (lf 88521223397525)) (node (lf 13356277955) (lf 1080990361923141672) (lf 13356277955) (lf 13356277955)) (node (lf 53332690001951) (lf 9371927884122838220872) (lf 53332690001951) (lf 53332690001951)) (node (lf 3293449) (lf 855758701897170952) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9463472261) (lf 3211601) (lf 108861583835156) (lf 9463472261)) (node (lf 125355399856260) (lf 1144039658134208523) (lf 125355399856260) (lf 125355399856260)) (node (lf 14698537163) (lf 981884780365135924) (lf 14698537163) (lf 14698537163)) (node (lf 127008828350631) (lf 9371981942711529554020) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1302667) (lf 3416479) (lf 792723700276658212) (lf 1302667)) (node (lf 4228243495) (lf 7822320292945868685340) (lf 4228243495) (lf 4228243495)) (node (lf 132506252353743) (lf 1053968763756265524) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203773485263) (lf 1103473178237517846) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10256632915856606773254) (lf 981879282806915083) (lf 108864805060676) (lf 10256632915856606773254)) (node (lf 135802505322647) (lf 116553870114856) (lf 135802505322647) (lf 135802505322647)) (node (lf 1108003719927611542) (lf 1144030862041055296) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16577781943) (lf 134704133767248) (lf 16577781943) (lf 16577781943))) (node (node (lf 6375596059) (lf 119855827861568) (lf 6375596059) (lf 6375596059)) (node (lf 55531042021381) (lf 1080958476085526572) (lf 55531042021381) (lf 55531042021381)) (node (lf 122610245099679) (lf 8855419056655101018196) (lf 122610245099679) (lf 122610245099679)) (node (lf 3227925) (lf 7305577262904345001996) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1237127) (lf 3473755) (lf 747680007421476886) (lf 1237127)) (node (lf 1035927981531652230) (lf 981870486713860124) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14832771269) (lf 131948912050228) (lf 14832771269) (lf 14832771269)) (node (lf 1630363545428901930) (lf 1103463281693196296) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 3288473609) (lf 819740903148535836) (lf 891803991590617126) (lf 3288473609)) (node (lf 62126769446959) (lf 8043744272225569259548) (lf 62126769446959) (lf 62126769446959)) (node (lf 5704933395) (lf 1035927976698970166) (lf 5704933395) (lf 5704933395)) (node (lf 132507192107185) (lf 134702523744288) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12416376981) (lf 116557292929076) (lf 13959364688) (lf 12416376981)) (node (lf 12752076954) (lf 1116992771199516712) (lf 12752076954) (lf 12752076954)) (node (lf 1794139) (lf 1026943867054456896) (lf 1794139) (lf 1794139)) (node (lf 69826438225983) (lf 7231790284410349322248) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 53330676293663) (lf 136348502523968) (lf 53330676293663) (lf 53330676293663)) (node (lf 14295801989) (lf 1035922479140831276) (lf 14295801989) (lf 14295801989)) (node (lf 1585320401457315920) (lf 8265123247394833252438) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326241) (lf 720652912099065868) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309875) (lf 130851279847436) (lf 77978150488493595035746308)) (node (lf 2886000675) (lf 981902375839809622) (lf 2886000675) (lf 2886000675)) (node (lf 1646665) (lf 8634040091381441675308) (lf 1646665) (lf 1646665)) (node (lf 15772459235) (lf 9372062999808240975958) (lf 15772459235) (lf 15772459235))) (node (node (lf 1400971) (lf 3539303) (lf 12349292570) (lf 1400971)) (node (lf 15771984035) (lf 85766202359836) (lf 15771984035) (lf 15771984035)) (node (lf 7449731143) (lf 1117009263874179124) (lf 7449731143) (lf 7449731143)) (node (lf 15906676909) (lf 1103473177566429196) (lf 15906676909) (lf 15906676909))) (node (node (lf 5570224147) (lf 94567328481320) (lf 108863462883376) (lf 5570224147)) (node (lf 3691405347) (lf 9150611967044938924060) (lf 3691405347) (lf 3691405347)) (node (lf 1531270608053633044) (lf 8412724203990356328502) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2023635) (lf 1103503965637296166) (lf 2023635) (lf 2023635))) (node (node (lf 10671579283) (lf 131950455947316) (lf 10671579283) (lf 10671579283)) (node (lf 17114325151) (lf 1008923970718318632) (lf 17114325151) (lf 17114325151)) (node (lf 1810651) (lf 8043735289215570313288) (lf 1810651) (lf 1810651)) (node (lf 3318163) (lf 90169080578056) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7158066364012550996100) (lf 3195205) (lf 8781370836397368541204) (lf 7158066364012550996100)) (node (lf 55528088969251) (lf 1117012563415990362) (lf 55528088969251) (lf 55528088969251)) (node (lf 114362699792580) (lf 8634112148975479734316) (lf 114362699792580) (lf 114362699792580)) (node (lf 125909316706469) (lf 9150612004428334268512) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 6346382602072256233604) (lf 3424627) (lf 8191237162221244547104) (lf 6346382602072256233604)) (node (lf 1062946280693907620) (lf 9150404801462079504412) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62128917192777) (lf 1144034160575987764) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192090855) (lf 1103478675661520916) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10182836931262867980292) (lf 94567328546860) (lf 122058139484248) (lf 10182836931262867980292)) (node (lf 11437512784544503578646) (lf 963864884028997672) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232641372183) (lf 1053952271081603136) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523800631) (lf 134705074077790) (lf 8523800631) (lf 8523800631))) (node (node (lf 720662262378037388) (lf 1144014369970962486) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13624729795) (lf 1144046255204073512) (lf 13624729795) (lf 13624729795)) (node (lf 105785658223678075989245982) (lf 9150593976835685220424) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3244301) (lf 891787498916200456) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10000375941) (lf 3391829) (lf 999880487445659668) (lf 10000375941)) (node (lf 30239724216359) (lf 1080992560946429963) (lf 30239724216359) (lf 30239724216359)) (node (lf 15772377291) (lf 1053942375476805684) (lf 15772377291) (lf 15772377291)) (node (lf 1108016365720846534) (lf 9372026978707803340900) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1433735) (lf 3441023) (lf 8191246171619522560036) (lf 1433735)) (node (lf 11879702695) (lf 8855337961075482624028) (lf 11879702695) (lf 11879702695)) (node (lf 16175079633) (lf 1080992560946430004) (lf 16175079633) (lf 16175079633)) (node (lf 9372026984762366017742) (lf 134700241453078) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 84023517546408279781031942) (lf 1053936877918584843) (lf 13154058308) (lf 84023517546408279781031942)) (node (lf 9076653869361651925142) (lf 125351036878888) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106603593) (lf 1035945568885194816) (lf 48934106603593) (lf 48934106603593)) (node (lf 25233924214) (lf 2007128) (lf 25233924214) (lf 25233924214))) (node (node (lf 10805829787) (lf 123151745286155) (lf 10805829787) (lf 10805829787)) (node (lf 117111478853827) (lf 7379517379178834346028) (lf 117111478853827) (lf 117111478853827)) (node (lf 140202699579551) (lf 9150593983432754987092) (lf 140202699579551) (lf 140202699579551)) (node (lf 3227927) (lf 6125012663782550487052) (lf 3227927) (lf 3227927)))) (node (node (node (lf 9740061023700435124228) (lf 3342687) (lf 101165136805910) (lf 9740061023700435124228)) (node (lf 26940786663433) (lf 1053928081825529884) (lf 26940786663433) (lf 26940786663433)) (node (lf 15906513037) (lf 963880277192015924) (lf 15906513037) (lf 15906513037)) (node (lf 131407411962059) (lf 1103473177297993736) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 5436219409) (lf 85771235622940) (lf 114360350015526) (lf 5436219409)) (node (lf 62125695672337) (lf 9371909845535072895004) (lf 62125695672337) (lf 62125695672337)) (node (lf 14698586323) (lf 8043681236124437119030) (lf 14698586323) (lf 14698586323)) (node (lf 132507124990128) (lf 134700912541728) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 10805747849) (lf 117653515960331) (lf 130856782774366) (lf 10805747849)) (node (lf 532525) (lf 119852807749672) (lf 532525) (lf 532525)) (node (lf 1558297154224209946) (lf 1144037459110920256) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 1720444884026638398) (lf 81372987424776) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 10625756950164884652048) (lf 963880280480464968) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1630279) (lf 1144008871808335916) (lf 1630279) (lf 1630279)) (node (lf 123710025212113) (lf 8855419057754612645974) (lf 123710025212113) (lf 123710025212113)) (node (lf 3211559) (lf 93467883945996) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1335429) (lf 3359031) (lf 8781325800401094754324) (lf 1335429)) (node (lf 87650737709102135901454371) (lf 1035945571099918422) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 48933703852103) (lf 8265123224305089069100) (lf 48933703852103) (lf 48933703852103)) (node (lf 15504007363) (lf 9150593986731289870426) (lf 15504007363) (lf 15504007363))) (node (node (lf 9887652990688889487364) (lf 3457387) (lf 738678305724858400) (lf 9887652990688889487364)) (node (lf 3288703019) (lf 981870486713958428) (lf 3288703019) (lf 3288703019)) (node (lf 14966989007) (lf 1026938369496236084) (lf 14966989007) (lf 14966989007)) (node (lf 69826572574827) (lf 1103490769752735756) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 12013707411) (lf 4295294987) (lf 122057602613296) (lf 12013707411)) (node (lf 12282388643) (lf 9371981903129110954012) (lf 12282388643) (lf 12282388643)) (node (lf 1098999269653364884) (lf 9150611981338590085174) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1728691) (lf 134701583630378) (lf 1728691) (lf 1728691))) (node (node (lf 1286173) (lf 136347495333899) (lf 1286173) (lf 1286173)) (node (lf 4362592305) (lf 1080983764853276712) (lf 4362592305) (lf 4362592305)) (node (lf 15101304989) (lf 9150539933640156676168) (lf 15101304989) (lf 15101304989)) (node (lf 3482023) (lf 7305703361494888349704) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483101701) (lf 3227975) (lf 936849887495585812) (lf 2483101701)) (node (lf 55528894308389) (lf 1053965467167572064) (lf 55528894308389) (lf 55528894308389)) (node (lf 114362699792520) (lf 9150638997438796218412) (lf 114362699792520) (lf 114362699792520)) (node (lf 9003074083391570215076) (lf 9371981940512506298464) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 647179) (lf 3408249) (lf 114359947362336) (lf 647179)) (node (lf 1433647) (lf 981870486714056732) (lf 1433647) (lf 1433647)) (node (lf 12396716473473078771728) (lf 1080987063388209204) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 140203907735783) (lf 1103490770289606676) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14295408787) (lf 94562295316491) (lf 15973417070) (lf 14295408787)) (node (lf 105015777091751) (lf 1035922479140667432) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511432038389123694614) (lf 963886874261880896) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17114800375) (lf 1103490773510832196) (lf 17114800375) (lf 17114800375))) (node (node (lf 990879889489035404) (lf 109955995140107) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15235375299) (lf 900814488306352172) (lf 15235375299) (lf 15235375299)) (node (lf 123710025195679) (lf 9371981927318366765128) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162383) (lf 936823495189987336) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221666949) (lf 3408215) (lf 828747003898052630) (lf 13221666949)) (node (lf 88859811120685952419553286) (lf 1144046255204073483) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14832771275) (lf 109955995140148) (lf 14832771275) (lf 14832771275)) (node (lf 1108016365720617126) (lf 9150666050922397696102) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1695919) (lf 136348502523915) (lf 130852890460196) (lf 1695919)) (node (lf 12819226795) (lf 8043735265026314502172) (lf 12819226795) (lf 12819226795)) (node (lf 123709085524113) (lf 1144046255204073524) (lf 123709085524113) (lf 123709085524113)) (node (lf 9372026984762097385646) (lf 1103473178505953306) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 12282224791) (lf 1144008872681259052) (lf 111063962566726) (lf 12282224791)) (node (lf 16711622839) (lf 136347495333928) (lf 16711622839) (lf 16711622839)) (node (lf 66526426882121) (lf 1144031961552699456) (lf 66526426882121) (lf 66526426882121)) (node (lf 136905708437688) (lf 5460866824533992112136) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10671579287) (lf 125353654517824) (lf 10671579287) (lf 10671579287)) (node (lf 125908377182403) (lf 8412535047308448284716) (lf 125908377182403) (lf 125908377182403)) (node (lf 9371954918371161129118) (lf 8634112170965712289876) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3195163) (lf 7305604284502109274124) (lf 3195163) (lf 3195163)))) (node (node (node (lf 9740205152083120300038) (lf 3490145) (lf 108861718052886) (lf 9740205152083120300038)) (node (lf 1333091880732508168) (lf 774704902110019612) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 1062970472298791052) (lf 1035937872303685684) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 1071986469458690218) (lf 1103489669972656136) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 14026940557) (lf 1008892084880637959) (lf 130853024677926) (lf 14026940557)) (node (lf 91882494582086001678942224) (lf 8634058096983858167836) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14430134467) (lf 9371846809433940754486) (lf 14430134467) (lf 14430134467)) (node (lf 974947) (lf 1103489671851704356) (lf 974947) (lf 974947))) (node (node (lf 828750302433935496) (lf 123154362794036) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 368669) (lf 131948912050216) (lf 368669) (lf 368669)) (node (lf 121510733439131) (lf 1117018059967332416) (lf 121510733439131) (lf 121510733439131)) (node (lf 140203773386943) (lf 8191029983444245594120) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10805829789) (lf 1144024264971190283) (lf 10805829789) (lf 10805829789)) (node (lf 98531217821732469624815622) (lf 8633977040986658373676) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123709958095008) (lf 8634085150467459645526) (lf 123709958095008) (lf 123709958095008)) (node (lf 3408169) (lf 12349177868) (lf 3408169) (lf 3408169)))))) (node (node (node (node (node (lf 286725) (lf 3244331) (lf 108861046964236) (lf 286725)) (node (lf 123705863938193) (lf 1026937269984591883) (lf 123705863938193) (lf 123705863938193)) (node (lf 127008023044291) (lf 8265096202707324796972) (lf 127008023044291) (lf 127008023044291)) (node (lf 6913040483) (lf 9371972927815693402198) (lf 6913040483) (lf 6913040483))) (node (node (lf 1138699) (lf 3457381) (lf 122055857782806) (lf 1138699)) (node (lf 11745468587) (lf 8264916049926136627228) (lf 11745468587) (lf 11745468587)) (node (lf 5436465223) (lf 963886874261880884) (lf 5436465223) (lf 5436465223)) (node (lf 15906726117) (lf 1103503963624030216) (lf 15906726117) (lf 15906726117))) (node (node (lf 14027071633) (lf 1080949679992307723) (lf 891813893100847152) (lf 14027071633)) (node (lf 131953275027628) (lf 8486511165991677591580) (lf 131953275027628) (lf 131953275027628)) (node (lf 1744981) (lf 8486466144289054965814) (lf 1744981) (lf 1744981)) (node (lf 679987) (lf 16443015204) (lf 679987) (lf 679987))) (node (node (lf 101165808386184) (lf 125353654517812) (lf 101165808386184) (lf 101165808386184)) (node (lf 11732417495893667069982) (lf 963886874261880872) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 120410684874907) (lf 1144040757645852736) (lf 120410684874907) (lf 120410684874907)) (node (lf 1148553160883421374) (lf 7674566185375712411656) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1597575) (lf 3162431) (lf 828750302298767380) (lf 1597575)) (node (lf 11476983971) (lf 1117010364392734806) (lf 11476983971) (lf 11476983971)) (node (lf 48933166948361) (lf 9371927868729675431980) (lf 48933166948361) (lf 48933166948361)) (node (lf 1876069) (lf 9150621008329054142554) (lf 1876069) (lf 1876069))) (node (node (lf 95118293082253) (lf 3375473) (lf 101165807894560) (lf 95118293082253)) (node (lf 26941055082509) (lf 1080949679992504348) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972615) (lf 1144031961552699444) (lf 14966972615) (lf 14966972615)) (node (lf 62129856897071) (lf 1103512759985618956) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14161240211) (lf 123154362794024) (lf 936857586492899398) (lf 14161240211)) (node (lf 3557072917) (lf 9372026939125384740892) (lf 3557072917) (lf 3557072917)) (node (lf 48934106587207) (lf 9150666024534118629430) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023543) (lf 134701986283568) (lf 2023543) (lf 2023543))) (node (node (lf 1946378261) (lf 100059853537291) (lf 1946378261) (lf 1946378261)) (node (lf 4765294659) (lf 1117018059967332392) (lf 4765294659) (lf 4765294659)) (node (lf 53332690034775) (lf 9150548940839411433544) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211529) (lf 12349145096) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483200005) (lf 3162443) (lf 7674737328758622568468) (lf 2483200005)) (node (lf 125905692565637) (lf 1080989262411497483) (lf 125905692565637) (lf 125905692565637)) (node (lf 12175256455500754599946) (lf 900819985864507444) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13208400242012121219110) (lf 9372063005305799114848) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1302673) (lf 3539321) (lf 747687704002871332) (lf 1302673)) (node (lf 3154468903) (lf 1080949679992602652) (lf 3154468903) (lf 3154468903)) (node (lf 16174948559) (lf 1080989262411497524) (lf 16174948559) (lf 16174948559)) (node (lf 140203773485287) (lf 1103512760522489876) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 117108525670533) (lf 963864884028997643) (lf 12751405118) (lf 117108525670533)) (node (lf 105015642841239) (lf 100059182432296) (lf 105015642841239) (lf 105015642841239)) (node (lf 1108007568553951430) (lf 1053958868151468096) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17114783959) (lf 1103503967784779846) (lf 17114783959) (lf 17114783959))) (node (node (lf 6375612447) (lf 117656804573248) (lf 6375612447) (lf 6375612447)) (node (lf 55531042021443) (lf 1026915279751774252) (lf 55531042021443) (lf 55531042021443)) (node (lf 140202833862815) (lf 8855401042256591503444) (lf 140202833862815) (lf 140202833862815)) (node (lf 3326223) (lf 122054918258696) (lf 3326223) (lf 3326223)))) (node (node (node (lf 319495) (lf 3359067) (lf 6494001593950499291158) (lf 319495)) (node (lf 819750800901554310) (lf 85766202261532) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13624713357) (lf 125351036977204) (lf 13624713357) (lf 13624713357)) (node (lf 61030076604459) (lf 9372063010803357253738) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 3288473613) (lf 85770967089180) (lf 12349390886) (lf 3288473613)) (node (lf 1450033) (lf 8855392004271011168284) (lf 1450033) (lf 1450033)) (node (lf 5839167571) (lf 981884780365217846) (lf 5839167571) (lf 5839167571)) (node (lf 202317723713584) (lf 1103473178908606496) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 7896026205551422750854) (lf 4295393291) (lf 122059079008326) (lf 7896026205551422750854)) (node (lf 12013887643) (lf 1008906378532012072) (lf 12013887643) (lf 12013887643)) (node (lf 12691792317210438565960) (lf 1080983764853276736) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1941725) (lf 76974940848136) (lf 1941725) (lf 1941725))) (node (node (lf 14966841503) (lf 128652189450304) (lf 14966841503) (lf 14966841503)) (node (lf 117111478853765) (lf 981879282807078956) (lf 117111478853765) (lf 117111478853765)) (node (lf 53332690018337) (lf 9150666041026793046100) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211553) (lf 828750301761896460) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 286739) (lf 3244337) (lf 9395961868) (lf 286739)) (node (lf 2617548835) (lf 1144030862645379156) (lf 2617548835) (lf 2617548835)) (node (lf 8486466154191170060422) (lf 9150539918246993887276) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6913024035) (lf 9150639020528540401750) (lf 6913024035) (lf 6913024035))) (node (node (lf 614411) (lf 3408231) (lf 7305631313796454940698) (lf 614411)) (node (lf 15772000427) (lf 9150359765465805717532) (lf 15772000427) (lf 15772000427)) (node (lf 6375989323) (lf 1035944469373550644) (lf 6375989323) (lf 6375989323)) (node (lf 1974509) (lf 1103464381473275916) (lf 1974509) (lf 1974509))) (node (node (lf 1812111379) (lf 1144000075715018763) (lf 7305793455477668479024) (lf 1812111379)) (node (lf 131953275011216) (lf 9371954881531346681884) (lf 131953275011216) (lf 131953275011216)) (node (lf 1531272257522516036) (lf 8486484158687564480566) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2007251) (lf 1103489671985922086) (lf 2007251) (lf 2007251))) (node (node (lf 120407194837147) (lf 128651921014836) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819292319) (lf 1080980466318344232) (lf 12819292319) (lf 12819292319)) (node (lf 990912328639266970) (lf 1144046255204073536) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3227907) (lf 6272631650169745866760) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335443) (lf 3522881) (lf 7674566191972782178324) (lf 1335443)) (node (lf 15235113123) (lf 1053962166686400523) (lf 15235113123) (lf 15235113123)) (node (lf 110514274869385) (lf 9371954890327439704108) (lf 110514274869385) (lf 110514274869385)) (node (lf 1603336999258325028) (lf 9372063002007264231514) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 10537246853) (lf 3482023) (lf 104464342564896) (lf 10537246853)) (node (lf 97318390243469) (lf 7896026204447548293148) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712209) (lf 1053962166686400564) (lf 1712209) (lf 1712209)) (node (lf 69826438291535) (lf 1103472078591655956) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 46732801122323) (lf 94561490010119) (lf 13557497930) (lf 46732801122323)) (node (lf 34638307581975) (lf 94562295316520) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106488855) (lf 1008916274136809536) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147447) (lf 134703731900490) (lf 8121147447) (lf 8121147447))) (node (node (lf 88521223397517) (lf 981884783653765174) (lf 88521223397517) (lf 88521223397517)) (node (lf 13624713411) (lf 1144040757645852712) (lf 13624713411) (lf 13624713411)) (node (lf 69825364451415) (lf 8412724213885960978504) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326217) (lf 104462731952136) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10000343173) (lf 3244369) (lf 936830092259754004) (lf 10000343173)) (node (lf 1026915284114751620) (lf 1117019160485757030) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15772278987) (lf 1008906378532012084) (lf 15772278987) (lf 15772278987)) (node (lf 135805726941351) (lf 8855491123045232099428) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1433739) (lf 3359103) (lf 96768029491236) (lf 1433739)) (node (lf 7449468967) (lf 7896107269240841109532) (lf 7449468967) (lf 7449468967)) (node (lf 15101206729) (lf 1080990361923141684) (lf 15101206729) (lf 15101206729)) (node (lf 140203773485231) (lf 134702523662358) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10256777031044682629126) (lf 1008900880973791243) (lf 8191291225207982391364) (lf 10256777031044682629126)) (node (lf 135801968320663) (lf 117653515960360) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108007568553853078) (lf 981902372551442496) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577650871) (lf 1103503968455868496) (lf 16577650871) (lf 16577650871))) (node (node (lf 4228112407) (lf 119852807749643) (lf 4228112407) (lf 4228112407)) (node (lf 11953868501719538221060) (lf 1116987273641361452) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 140202699612367) (lf 9150566961834990714964) (lf 140202699612367) (lf 140202699612367)) (node (lf 3277077) (lf 666609716570521612) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1368199) (lf 3490139) (lf 91269531746326) (lf 1368199)) (node (lf 8486322024707295297670) (lf 1008892084880736284) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15906513093) (lf 136347495432244) (lf 15906513093) (lf 15906513093)) (node (lf 1630361895557480490) (lf 1103464381204840456) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 5435957257) (lf 85766202163207) (lf 108862791794726) (lf 5435957257)) (node (lf 35737416605737) (lf 8265105201110486532124) (lf 35737416605737) (lf 35737416605737)) (node (lf 6107619411) (lf 1053942375476887606) (lf 6107619411) (lf 6107619411)) (node (lf 132507191877809) (lf 1103486373048336416) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10805764233) (lf 116553870114827) (lf 122059750096976) (lf 10805764233)) (node (lf 11946770586) (lf 109955995140136) (lf 11946770586) (lf 11946770586)) (node (lf 52232909840411) (lf 1035951066443415616) (lf 52232909840411) (lf 52232909840411)) (node (lf 1720444884563640414) (lf 7305577260705321746440) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 53330676293661) (lf 136347495432203) (lf 53330676293661) (lf 53330676293661)) (node (lf 15369543813) (lf 1053936877918748716) (lf 15369543813) (lf 15369543813)) (node (lf 1585320401457315872) (lf 8412697199984778100822) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3359011) (lf 87970325725196) (lf 3359011) (lf 3359011))))) (node (node (node (node (lf 1106053) (lf 3375413) (lf 7010438369321756573716) (lf 1106053)) (node (lf 3422871587) (lf 1008923973335646294) (lf 3422871587) (lf 3422871587)) (node (lf 44535120453701) (lf 8855401020266358947884) (lf 44535120453701) (lf 44535120453701)) (node (lf 15369789635) (lf 8412724223781565628506) (lf 15369789635) (lf 15369789635))) (node (node (lf 1663115) (lf 3359083) (lf 114359544709146) (lf 1663115)) (node (lf 8633859947400709554314) (lf 900805692213329948) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449862223) (lf 1144030862041055284) (lf 7449862223) (lf 7449862223)) (node (lf 1941677) (lf 1103478675124649996) (lf 1941677) (lf 1941677))) (node (node (lf 3422773267) (lf 3489988615) (lf 936845485422542896) (lf 3422773267)) (node (lf 3691405331) (lf 9371972895929856196636) (lf 3691405331) (lf 3691405331)) (node (lf 1531272257522401300) (lf 9150593966940080570422) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2023603) (lf 16443031590) (lf 2023603) (lf 2023603))) (node (node (lf 14698143899) (lf 131948911951883) (lf 14698143899) (lf 14698143899)) (node (lf 140200551833775) (lf 1080981565829988392) (lf 140200551833775) (lf 140200551833775)) (node (lf 14832853149) (lf 8265096218100487585864) (lf 14832853149) (lf 14832853149)) (node (lf 3326211) (lf 7231871349203642138632) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1089541) (lf 3342661) (lf 738671708655091732) (lf 1089541)) (node (lf 55528357404707) (lf 1144034161180262490) (lf 55528357404707) (lf 55528357404707)) (node (lf 936859236700815496) (lf 8855473077860397006892) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1099008066820260036) (lf 9371972933313251541088) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 139275) (lf 3506547) (lf 107762877497376) (lf 139275)) (node (lf 1062946280693907596) (lf 900805692213428252) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 62128917192721) (lf 1026943867054456884) (lf 62128917192721) (lf 62128917192721)) (node (lf 140203907735787) (lf 134702523645972) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10182981046450943836164) (lf 819749699241558060) (lf 1507416) (lf 10182981046450943836164)) (node (lf 11437512780695877238806) (lf 981879282806915112) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 103367511432038939215151174) (lf 1080973869248479296) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986798679) (lf 2007224) (lf 7986798679) (lf 7986798679))) (node (node (lf 990879889489084564) (lf 1144014369366392843) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 14161600707) (lf 1144050653250650152) (lf 14161600707) (lf 14161600707)) (node (lf 123710025195735) (lf 9371954905720602493000) (lf 123710025195735) (lf 123710025195735)) (node (lf 3260685) (lf 8191246156226359771144) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11074117765) (lf 3424597) (lf 9932832788) (lf 11074117765)) (node (lf 56628540153895) (lf 1117021358502264843) (lf 56628540153895) (lf 56628540153895)) (node (lf 129207314768067) (lf 1080963973643681844) (lf 129207314768067) (lf 129207314768067)) (node (lf 1108016365720846502) (lf 8855491124144743727206) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1695879) (lf 3473791) (lf 108862657576996) (lf 1695879)) (node (lf 12819243183) (lf 9150485866255372320796) (lf 12819243183) (lf 12819243183)) (node (lf 15101206673) (lf 1117021358502264884) (lf 15101206673) (lf 15101206673)) (node (lf 9372026984762366017710) (lf 1103503964563554326) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10671546515) (lf 1053936880133685292) (lf 1071964470836396100) (lf 10671546515)) (node (lf 9076626847213796245654) (lf 126450682724392) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426882133) (lf 1053959967663112256) (lf 66526426882133) (lf 66526426882133)) (node (lf 206716307161176) (lf 16443490398) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10805829783) (lf 125351036977159) (lf 10805829783) (lf 10805829783)) (node (lf 125907571876035) (lf 7822239236948668891180) (lf 125907571876035) (lf 125907571876035)) (node (lf 9371954918371161194702) (lf 9371954912317672259668) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3277079) (lf 6493947545257412608012) (lf 3277079) (lf 3277079)))) (node (node (node (lf 9740205138888510980100) (lf 3375457) (lf 12349259798) (lf 9740205138888510980100)) (node (lf 26940786647049) (lf 1116978477548240924) (lf 26940786647049) (lf 26940786647049)) (node (lf 1062970472298791108) (lf 981894675969933364) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 131407411962027) (lf 1103478674856214536) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 9731940489) (lf 954848891969896476) (lf 999890383050309670) (lf 9731940489)) (node (lf 62126769446953) (lf 8265123215508996046876) (lf 62126769446953) (lf 62126769446953)) (node (lf 14295916739) (lf 8486403093894271664182) (lf 14295916739) (lf 14295916739)) (node (lf 1085498367919390896) (lf 1103503965234642976) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 12416458901) (lf 117657073008692) (lf 12416458901) (lf 12416458901)) (node (lf 532509) (lf 123151745286184) (lf 532509) (lf 532509)) (node (lf 1558295504352788506) (lf 1035953265466703936) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 140204310388959) (lf 828744803935240200) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10625756967207516225564) (lf 1008916276754251848) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 56630687899719) (lf 7822320301741961707564) (lf 56630687899719) (lf 56630687899719)) (node (lf 123710025113761) (lf 9150566962934502342742) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227943) (lf 828759097855049740) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1597573) (lf 3408183) (lf 828747003763834900) (lf 1597573)) (node (lf 11208532131) (lf 1053959967663112203) (lf 11208532131) (lf 11208532131)) (node (lf 44535120453641) (lf 8412697176895033917484) (lf 44535120453641) (lf 44535120453641)) (node (lf 15504007331) (lf 8486529214475047567450) (lf 15504007331) (lf 15504007331))) (node (node (lf 9887652997286160605194) (lf 3506539) (lf 90170691190816) (lf 9887652997286160605194)) (node (lf 26941055131661) (lf 1008892084880834588) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040730831) (lf 1035945568885194804) (lf 16040730831) (lf 16040730831)) (node (lf 62129856929871) (lf 1103496267310956556) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14161191059) (lf 9328656424) (lf 8781650074967428808752) (lf 14161191059)) (node (lf 12282388627) (lf 8855491083462813499420) (lf 12282388627) (lf 12282388627)) (node (lf 1098995421161226388) (lf 9371972910223507357750) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1108019663920054450) (lf 16443064362) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 18143888236565) (lf 136348770959412) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356162593) (lf 1117012562409111592) (lf 35738356162593) (lf 35738356162593)) (node (lf 1810645) (lf 9371900862525073948744) (lf 1810645) (lf 1810645)) (node (lf 3514795) (lf 96766150443016) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630585349) (lf 3260743) (lf 999900282278887444) (lf 4630585349)) (node (lf 55528894341157) (lf 1053965465221333003) (lf 55528894341157) (lf 55528894341157)) (node (lf 114362699776136) (lf 9371999926323713490988) (lf 114362699776136) (lf 114362699776136)) (node (lf 1099008066820014244) (lf 8855491120846208843872) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 385055) (lf 3424633) (lf 999887084515426336) (lf 385055)) (node (lf 3288719403) (lf 1008892084880932892) (lf 3288719403) (lf 3288719403)) (node (lf 101553901350691461298454544) (lf 1117015860944044084) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507192058063) (lf 1103496267847827476) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 117108525670547) (lf 94567328645164) (lf 7305793463174249873470) (lf 117108525670547)) (node (lf 105015777091735) (lf 1053936877918584872) (lf 105015777091735) (lf 105015777091735)) (node (lf 122609976631495) (lf 981901273039798336) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712130791) (lf 134703328460868) (lf 16712130791) (lf 16712130791))) (node (node (lf 1302559) (lf 116553870213127) (lf 1302559) (lf 1302559)) (node (lf 8338874188302428700867) (lf 954857684640104492) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025162959) (lf 9372062992111659581512) (lf 123710025162959) (lf 123710025162959)) (node (lf 3211535) (lf 114358336749576) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13221798021) (lf 3424599) (lf 7231844335302459260950) (lf 13221798021)) (node (lf 88859811120685952352403462) (lf 1144050653854679160) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15906513099) (lf 116553870213172) (lf 15906513099) (lf 15906513099)) (node (lf 9076870067985174806694) (lf 9372026979807314968678) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7600842271574581133446) (lf 85764591550471) (lf 7305703377987562766374) (lf 7600842271574581133446)) (node (lf 16040452267) (lf 8265096193911231774748) (lf 16040452267) (lf 16040452267)) (node (lf 132505178546321) (lf 1144050653250650164) (lf 132505178546321) (lf 132505178546321)) (node (lf 9372022478413690945710) (lf 134702523695130) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14429708439) (lf 100064618266676) (lf 114362497499206) (lf 14429708439)) (node (lf 16644513974) (lf 139646432870440) (lf 16644513974) (lf 16644513974)) (node (lf 53332287332425) (lf 1008926169741606976) (lf 53332287332425) (lf 53332287332425)) (node (lf 136905708437688) (lf 5682227753418909384712) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 12819095707) (lf 126452897726528) (lf 12819095707) (lf 12819095707)) (node (lf 14295834821) (lf 8633895976193365557292) (lf 14295834821) (lf 14295834821)) (node (lf 9371954918370892693662) (lf 8855473099850629562452) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3244315) (lf 7674539165976971395084) (lf 3244315) (lf 3244315)))) (node (node (node (lf 9731907717) (lf 3514795) (lf 936831191771381782) (lf 9731907717)) (node (lf 1333091880732491784) (lf 7379472334386467536924) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1062970471896088716) (lf 1053952271081603124) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1071986469458493610) (lf 1103490769484300296) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 10805715081) (lf 1008892087498440732) (lf 96768432144426) (lf 10805715081)) (node (lf 91882494649641645491159056) (lf 8855419025868775440412) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14430134419) (lf 8043735279319965663286) (lf 14430134419) (lf 14430134419)) (node (lf 974931) (lf 1103490771363348516) (lf 974931) (lf 974931))) (node (node (lf 87970997764232) (lf 123151745187851) (lf 87970997764232) (lf 87970997764232)) (node (lf 1564735) (lf 136347495432232) (lf 1564735) (lf 1564735)) (node (lf 121510733373595) (lf 1144039658134208576) (lf 121510733373595) (lf 121510733373595)) (node (lf 140204243271902) (lf 82472499068936) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 123705863954589) (lf 963886877550231636) (lf 123705863954589) (lf 123705863954589)) (node (lf 98531217821735768226848774) (lf 9150485875051465343020) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1013431976714698912) (lf 8855446079352376918102) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3424553) (lf 7231979437793722482700) (lf 3424553) (lf 3424553)))))) (node (node (node (node (node (lf 548869) (lf 3309867) (lf 909804096448970764) (lf 548869)) (node (lf 15100813457) (lf 1053958868151468043) (lf 15100813457) (lf 15100813457)) (node (lf 127008023109831) (lf 8486457131592242069548) (lf 127008023109831) (lf 127008023109831)) (node (lf 7181475939) (lf 8855473100950141190230) (lf 7181475939) (lf 7181475939))) (node (node (lf 106507) (lf 3506533) (lf 130851950936086) (lf 106507)) (node (lf 129204361732267) (lf 8412490002516081475612) (lf 129204361732267) (lf 129204361732267)) (node (lf 6376005711) (lf 981901273039798324) (lf 6376005711) (lf 6376005711)) (node (lf 1941739) (lf 16442785800) (lf 1941739) (lf 1941739))) (node (node (lf 14027202705) (lf 1116978478555529244) (lf 936849889374634032) (lf 14027202705)) (node (lf 1080961229026328720) (lf 8634085118581622439964) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 48933972369429) (lf 8855401025763917086774) (lf 48933972369429) (lf 48933972369429)) (node (lf 1666396739890462770) (lf 1103478676869480486) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1269787) (lf 126452897726516) (lf 1269787) (lf 1269787)) (node (lf 11732696719620923834398) (lf 1008922871206674472) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 999920078253867210) (lf 1080992560946430016) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3162371) (lf 720650713075810312) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1204363) (lf 3277119) (lf 7010483405318030360596) (lf 1204363)) (node (lf 12013854883) (lf 1144031962157006934) (lf 12013854883) (lf 12013854883)) (node (lf 48933703852041) (lf 8412724198492798189612) (lf 48933703852041) (lf 48933703852041)) (node (lf 55531981545509) (lf 9371981937213971415130) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 10537279629) (lf 3408241) (lf 999900283084193824) (lf 10537279629)) (node (lf 97318390292645) (lf 1116978477548339228) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714439) (lf 1008926169741606964) (lf 16040714439) (lf 16040714439)) (node (lf 69826572574799) (lf 1103464382010146836) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7748434236364146507923) (lf 136348502523944) (lf 108863999901766) (lf 7748434236364146507923)) (node (lf 1387137825643986964) (lf 9372062967922403770396) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 48934106587159) (lf 954873077803057216) (lf 48934106587159) (lf 48934106587159)) (node (lf 8523817079) (lf 16443113520) (lf 8523817079) (lf 8523817079))) (node (node (lf 18143888187405) (lf 100064886784054) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033730115) (lf 1144039658134208552) (lf 5033730115) (lf 5033730115)) (node (lf 69825498701915) (lf 9371909869724328706120) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227913) (lf 7231979435594699227144) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630683653) (lf 3195211) (lf 891794095985967124) (lf 4630683653)) (node (lf 94569074278532) (lf 1117018060974129252) (lf 94569074278532) (lf 94569074278532)) (node (lf 12175328513094792527882) (lf 954863182198259764) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13208400238163494748198) (lf 8634112179761805312100) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1433745) (lf 3187075) (lf 91270471270436) (lf 1433745)) (node (lf 4228243499) (lf 1116978477548437532) (lf 4228243499) (lf 4228243499)) (node (lf 123709085573321) (lf 1117018059967332404) (lf 123709085573321) (lf 123709085573321)) (node (lf 131407411994831) (lf 1103469879702585366) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 954848892909928580) (lf 981879282806915079) (lf 1071961172301512766) (lf 954848892909928580)) (node (lf 100617327796375) (lf 4295393320) (lf 100617327796375) (lf 100617327796375)) (node (lf 999917328870719638) (lf 1080980466318344256) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17114783927) (lf 16443293766) (lf 17114783927) (lf 17114783927))) (node (node (lf 2080595991) (lf 117653516058635) (lf 2080595991) (lf 2080595991)) (node (lf 55531042054213) (lf 1035922479140732972) (lf 55531042054213) (lf 55531042054213)) (node (lf 122610245099727) (lf 9150548947436481200212) (lf 122610245099727) (lf 122610245099727)) (node (lf 3178773) (lf 130851011411976) (lf 3178773) (lf 3178773)))) (node (node (node (lf 581639) (lf 3391835) (lf 828753600967917590) (lf 581639)) (node (lf 1035923583015338118) (lf 954848888546983964) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14832722061) (lf 126450682822708) (lf 14832722061) (lf 14832722061)) (node (lf 1630363545429098570) (lf 9372063014101892137072) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 5435957261) (lf 85765396856843) (lf 104464745218086) (lf 5435957261)) (node (lf 35737416622121) (lf 9150539909450900865052) (lf 35737416622121) (lf 35737416622121)) (node (lf 6107603027) (lf 1008906378532094006) (lf 6107603027) (lf 6107603027)) (node (lf 1657386792661942320) (lf 1103475377931894816) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10805764245) (lf 9328656436) (lf 130855172161606) (lf 10805764245)) (node (lf 12752142506) (lf 1026920777309929512) (lf 12752142506) (lf 12752142506)) (node (lf 12691900403601495457864) (lf 1117012562409111616) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 16376496348) (lf 5682263782215928414216) (lf 16376496348) (lf 16376496348))) (node (node (lf 8191210140627843104918) (lf 131950455947328) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125907571875973) (lf 1008900880973955116) (lf 125907571875973) (lf 125907571875973)) (node (lf 53332689952801) (lf 9372026969911710318676) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244321) (lf 7231844329804901122060) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 548883) (lf 3309873) (lf 122055186694156) (lf 548883)) (node (lf 2885984291) (lf 1144030862041055243) (lf 2885984291) (lf 2885984291)) (node (lf 8486466157489772093574) (lf 9371900847131911159852) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7181459491) (lf 9150666042126304673878) (lf 7181459491) (lf 7181459491))) (node (node (lf 1155211) (lf 3424615) (lf 720660608680460314) (lf 1155211)) (node (lf 11745452195) (lf 9371720694350722990108) (lf 11745452195) (lf 11745452195)) (node (lf 7449731147) (lf 1053958868151468084) (lf 7449731147) (lf 7449731147)) (node (lf 16175177901) (lf 1103469879031496716) (lf 16175177901) (lf 16175177901))) (node (node (lf 3422724115) (lf 94567060045864) (lf 882802289893998640) (lf 3422724115)) (node (lf 1466419) (lf 8486529180390187106332) (lf 1466419) (lf 1466419)) (node (lf 1531272257522515988) (lf 8634058111277509328950) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2007219) (lf 1103490771497566246) (lf 2007219) (lf 2007219))) (node (node (lf 10537361555) (lf 128649974415371) (lf 10537361555) (lf 10537361555)) (node (lf 17114325175) (lf 1117009263874179112) (lf 17114325175) (lf 17114325175)) (node (lf 15101305051) (lf 1144050653250650176) (lf 15101305051) (lf 15101305051)) (node (lf 3260675) (lf 7305649318299359805448) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597587) (lf 3547567) (lf 720657310145576980) (lf 1597587)) (node (lf 8338730055520019054755) (lf 1080983764853276683) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912455614601) (lf 9150611975841031946284) (lf 114912455614601) (lf 114912455614601)) (node (lf 1603336999258325028) (lf 8486529217773582450784) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 11610988677) (lf 3359091) (lf 7674728328156437577760) (lf 11610988677)) (node (lf 130303739076749) (lf 8043600157037493141532) (lf 130303739076749) (lf 130303739076749)) (node (lf 62127843434569) (lf 1080983764853276724) (lf 62127843434569) (lf 62127843434569)) (node (lf 110620845065368920025317422) (lf 1103473178103300116) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 46731190509573) (lf 94567060111404) (lf 114361558040656) (lf 46731190509573)) (node (lf 11437260579116744491030) (lf 900814488306286632) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 52232641470487) (lf 1026930672914726976) (lf 52232641470487) (lf 52232641470487)) (node (lf 8523800679) (lf 134704134553680) (lf 8523800679) (lf 8523800679))) (node (node (lf 86322065875085) (lf 1116992772206690358) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161584323) (lf 1080992560946429992) (lf 14161584323) (lf 14161584323)) (node (lf 105784551419033653416149022) (lf 8634085142770878251080) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178765) (lf 107761266884616) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11074084997) (lf 3342673) (lf 8191291198819703324692) (lf 11074084997)) (node (lf 125355869642884) (lf 1144040758250029158) (lf 125355869642884) (lf 125355869642884)) (node (lf 14698504387) (lf 1026920777309929524) (lf 14698504387) (lf 14698504387)) (node (lf 131407143297191) (lf 9150639028225121796196) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1695883) (lf 3383707) (lf 12349374500) (lf 1695883)) (node (lf 7449600047) (lf 8043681221830785957916) (lf 7449600047) (lf 7449600047)) (node (lf 16174948553) (lf 1117019159478976564) (lf 16174948553) (lf 16174948553)) (node (lf 140203773452495) (lf 1103490770423824406) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10256777044238822162438) (lf 1026915279751708683) (lf 114362363281476) (lf 10256777044238822162438)) (node (lf 7010591510958326464662) (lf 119852807651368) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798001593970114710) (lf 1008923970718318656) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2039929) (lf 16443375696) (lf 2039929) (lf 2039929))) (node (node (lf 6375596055) (lf 119856096297024) (lf 6375596055) (lf 6375596055)) (node (lf 11953940559313576148996) (lf 1144008871808237612) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 140202699612319) (lf 8412724220483030745172) (lf 140202699612319) (lf 140202699612319)) (node (lf 3162391) (lf 81373255860236) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1630343) (lf 3277151) (lf 7305703369191469744150) (lf 1630343)) (node (lf 26940786663461) (lf 1026906483658653724) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027366541) (lf 139646432968756) (lf 14027366541) (lf 14027366541)) (node (lf 13355938164155175485482) (lf 1103469878763061256) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 3288604689) (lf 85770967187484) (lf 111061815083046) (lf 3288604689)) (node (lf 62125695672361) (lf 8412679153700431380508) (lf 62125695672361) (lf 62125695672361)) (node (lf 6107586579) (lf 1080963973643763766) (lf 6107586579) (lf 6107586579)) (node (lf 132507057660081) (lf 1103490771094913056) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12416458903) (lf 116557561364532) (lf 14898937944) (lf 12416458903)) (node (lf 104465551409306) (lf 116553870213160) (lf 104465551409306) (lf 104465551409306)) (node (lf 1558297154224275530) (lf 1053965465221333056) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 1720444884563640382) (lf 7674512142180183867400) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 53330676293649) (lf 139647037456448) (lf 53330676293649) (lf 53330676293649)) (node (lf 125908377182341) (lf 1080958476085624876) (lf 125908377182341) (lf 125908377182341)) (node (lf 1585320401457250336) (lf 8486484176279750525014) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3195173) (lf 90169349013516) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138821) (lf 3391797) (lf 675621313871790100) (lf 1138821)) (node (lf 6644097059) (lf 1026938371845161046) (lf 6644097059) (lf 6644097059)) (node (lf 48933166964805) (lf 9150548925446248644652) (lf 48933166964805) (lf 48933166964805)) (node (lf 15369789603) (lf 8486511200076538052698) (lf 15369789603) (lf 15369789603))) (node (node (lf 80999653353768227677749252) (lf 3391851) (lf 999883785980543002) (lf 80999653353768227677749252)) (node (lf 1417261) (lf 954848888547082268) (lf 1417261) (lf 1417261)) (node (lf 14027448523) (lf 981902372551442484) (lf 14027448523) (lf 14027448523)) (node (lf 1957999) (lf 134702523580428) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 9060122664) (lf 999895880608448560) (lf 10134659219)) (node (lf 11289650596080848748562) (lf 8634112140179386712092) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 121510330671253) (lf 8634103147273783115830) (lf 121510330671253) (lf 121510330671253)) (node (lf 1859795) (lf 1103478677137915946) (lf 1859795) (lf 1859795))) (node (node (lf 14698111123) (lf 131950724382772) (lf 14698111123) (lf 14698111123)) (node (lf 140200551833759) (lf 1117010363385823272) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101305045) (lf 8412670170690432434248) (lf 15101305045) (lf 15101305045)) (node (lf 3350935) (lf 7305658325498614562824) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 3162439) (lf 90169885884436) (lf 872488965)) (node (lf 29140078370853) (lf 1144034160575987723) (lf 29140078370853) (lf 29140078370853)) (node (lf 936859236700815496) (lf 9371981911925203976236) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1099008066820260004) (lf 8855473106447699329120) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 253969) (lf 3252619) (lf 108862389141536) (lf 253969)) (node (lf 1062944631225090188) (lf 954848888547180572) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12396644407632502259728) (lf 1035951066443415604) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 132507192090831) (lf 1103486372243030036) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10182981059645083369476) (lf 819749693805658123) (lf 130854232637528) (lf 10182981059645083369476)) (node (lf 11437512784544503480342) (lf 1008900880973791272) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 103367511432038939215151126) (lf 1117002666804314176) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986798647) (lf 134702925807678) (lf 7986798647) (lf 7986798647))) (node (node (lf 990879889489084556) (lf 109955995140103) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15235342531) (lf 819749693805723692) (lf 15235342531) (lf 15235342531)) (node (lf 123710025195727) (lf 9150611991234194735176) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293453) (lf 108860778528776) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221601413) (lf 3490133) (lf 122055723565076) (lf 13221601413)) (node (lf 88858040197222780681601030) (lf 1117021359777448042) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8634058124478159274122) (lf 1116992771199516724) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1071983720075411622) (lf 9150639029324633423974) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1433759) (lf 3506559) (lf 999889283538681892) (lf 1433759)) (node (lf 16040468655) (lf 9371846795140289593372) (lf 16040468655) (lf 16040468655)) (node (lf 16174948497) (lf 1144042956669141044) (lf 16174948497) (lf 16174948497)) (node (lf 8855513644349823500462) (lf 16442900502) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12282159251) (lf 1116987274916986924) (lf 122058944790596) (lf 12282159251)) (node (lf 9076653869361651826838) (lf 128649974415400) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348809) (lf 1080981565829988416) (lf 53332287348809) (lf 53332287348809)) (node (lf 25233924184) (lf 1103512765488545886) (lf 25233924184) (lf 25233924184))) (node (node (lf 12819112095) (lf 125353386082368) (lf 12819112095) (lf 12819112095)) (node (lf 14295802051) (lf 7896026213243641315372) (lf 14295802051) (lf 14295802051)) (node (lf 8265145767599913156766) (lf 8486529211176512684116) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3293463) (lf 828747003226963980) (lf 3293463) (lf 3293463)))) (node (node (node (lf 79791760605864921497911300) (lf 3408225) (lf 8191237156723686408214) (lf 79791760605864921497911300)) (node (lf 1333091880732508196) (lf 1144000075715117084) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 990906280788394124) (lf 1008916274136809524) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 131407411765419) (lf 134702523547656) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 10805715085) (lf 963856091224653852) (lf 11140792358) (lf 10805715085)) (node (lf 62125695639569) (lf 8412697168098940895260) (lf 62125695639569) (lf 62125695639569)) (node (lf 14295916691) (lf 8633977046484216512566) (lf 14295916691) (lf 14295916691)) (node (lf 132507124760752) (lf 16442982432) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 12416360585) (lf 119855827861556) (lf 12416360585) (lf 12416360585)) (node (lf 434221) (lf 125351036977192) (lf 434221) (lf 434221)) (node (lf 12765570287405265141786) (lf 1053967664244621376) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 140204310388927) (lf 7305586267904576503816) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10625756967207516225552) (lf 1117002667811340360) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 98530627489893313900199942) (lf 7896107278036934131756) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123709890896033) (lf 8412724221582542372950) (lf 123709890896033) (lf 123709890896033)) (node (lf 3260711) (lf 96766418878476) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1138823) (lf 3424567) (lf 7231817312605183361044) (lf 1138823)) (node (lf 11476967587) (lf 1080981567373705302) (lf 11476967587) (lf 11476967587)) (node (lf 48933166964745) (lf 8486484153190006341676) (lf 48933166964745) (lf 48933166964745)) (node (lf 15772442819) (lf 8855464095949909688410) (lf 15772442819) (lf 15772442819))) (node (node (lf 9887652997285959254020) (lf 3162479) (lf 91270202834976) (lf 9887652997285959254020)) (node (lf 3020251173) (lf 1026906483658752028) (lf 3020251173) (lf 3020251173)) (node (lf 13893198023) (lf 1053959967663112244) (lf 13893198023) (lf 13893198023)) (node (lf 62129856929839) (lf 134699570364428) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10403111059) (lf 116553870016519) (lf 130853695766576) (lf 10403111059)) (node (lf 1466531) (lf 9150638988642703196188) (lf 1466531) (lf 1466531)) (node (lf 9003002017000365523092) (lf 9150620988537844842550) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2040053) (lf 1103489672657010736) (lf 2040053) (lf 2040053))) (node (node (lf 18143888236557) (lf 139647037456436) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362477601) (lf 1026943867054456872) (lf 4362477601) (lf 4362477601)) (node (lf 14832803997) (lf 8043744296414825070664) (lf 14832803997) (lf 14832803997)) (node (lf 3547567) (lf 891813890416492552) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409392645) (lf 3293511) (lf 12349243412) (lf 1409392645)) (node (lf 55528357404677) (lf 1117015861950873696) (lf 55528357404677) (lf 55528357404677)) (node (lf 1663051) (lf 9150666019036560490540) (lf 1663051) (lf 1663051)) (node (lf 1892455) (lf 9150639026026098540640) (lf 1892455) (lf 1892455))) (node (node (lf 81605370723245044590002182) (lf 3449251) (lf 10738139168) (lf 81605370723245044590002182)) (node (lf 3288719399) (lf 1026906483658850332) (lf 3288719399) (lf 3288719399)) (node (lf 12396716473473078722576) (lf 1144037459110920244) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 132507192058031) (lf 134700107235348) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10537312389) (lf 900814488306286603) (lf 882809986475393086) (lf 10537312389)) (node (lf 135802505339063) (lf 1080958476085461032) (lf 135802505339063) (lf 135802505339063)) (node (lf 122609976631447) (lf 1008922871206674496) (lf 122609976631447) (lf 122609976631447)) (node (lf 16712130775) (lf 16443277380) (lf 16712130775) (lf 16712130775))) (node (node (lf 2214846491) (lf 116557292929088) (lf 2214846491) (lf 2214846491)) (node (lf 1613893) (lf 963864884029063212) (lf 1613893) (lf 1613893)) (node (lf 140202833862871) (lf 8265105231896812109908) (lf 140202833862871) (lf 140202833862871)) (node (lf 3244303) (lf 999873890375893000) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1105927) (lf 3490135) (lf 720658409657204758) (lf 1105927)) (node (lf 100617059360931) (lf 1144050653250650123) (lf 100617059360931) (lf 100617059360931)) (node (lf 14027415693) (lf 117653516058676) (lf 14027415693) (lf 14027415693)) (node (lf 1925227) (lf 9372063008604333998182) (lf 1925227) (lf 1925227))) (node (node (lf 1187857) (lf 85770966990876) (lf 96768163708966) (lf 1187857)) (node (lf 12819226791) (lf 8412670146501176623132) (lf 12819226791) (lf 12819226791)) (node (lf 132506252353681) (lf 900819985864589366) (lf 132506252353681) (lf 132506252353681)) (node (lf 1974385) (lf 134700509888538) (lf 1974385) (lf 1974385))) (node (node (lf 14429905047) (lf 100059182432267) (lf 999907975236354118) (lf 14429905047)) (node (lf 12819259563) (lf 100059853537320) (lf 12819259563) (lf 12819259563)) (node (lf 66526963769429) (lf 1026940568519524416) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712106168) (lf 5903588682303826657288) (lf 16712106168) (lf 16712106168))) (node (node (lf 14966579355) (lf 126450682822667) (lf 14966579355) (lf 14966579355)) (node (lf 15369576645) (lf 900814488306450476) (lf 15369576645) (lf 15369576645)) (node (lf 9371950412022486253726) (lf 9371981933915436531796) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3277083) (lf 693631314334793740) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13490004101) (lf 3375461) (lf 114359276273686) (lf 13490004101)) (node (lf 1400875) (lf 7822194192156302082076) (lf 1400875) (lf 1400875)) (node (lf 1062970472298741900) (lf 1080973869248479284) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 1062978719843958954) (lf 1103492968507588616) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 11879456905) (lf 1008892084880637963) (lf 12349423658) (lf 11879456905)) (node (lf 132503030849709) (lf 9150566931048665137180) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698569923) (lf 9150539923744552026166) (lf 14698569923) (lf 14698569923)) (node (lf 974899) (lf 1103496268921569316) (lf 974899) (lf 974899))) (node (node (lf 101165808402580) (lf 123154631229492) (lf 101165808402580) (lf 101165808402580)) (node (lf 69823350956087) (lf 139646432968744) (lf 69823350956087) (lf 69823350956087)) (node (lf 122610245066955) (lf 1053968763756265536) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204243271870) (lf 5903651732698609958920) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 15100813471) (lf 981901273039798283) (lf 15100813471) (lf 15100813471)) (node (lf 118210990497987) (lf 9371846803936382615596) (lf 118210990497987) (lf 118210990497987)) (node (lf 123709957996704) (lf 9150593984532266614870) (lf 123709957996704) (lf 123709957996704)) (node (lf 3457321) (lf 8191237151226128269324) (lf 3457321) (lf 3457321)))))))
set_option maxRecDepth 524288 in
private def p39657 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x211a971c09305a2037293cc30101b92ebe05f92790299115e04a845697572eac5d786ab17654b8603682d301b94b7e120837105f14b7624d85de801b0cb400652db81920c2a969d2d308ad4b6601b809aa5af1e9c40252d5890601841d4841d07f11efe3df80be9093212425c52d3804a0372968c2dd0cb21b723dfc7bf0f4e01da3e2c7c5017d0e263b5838891971e9c42647bb8f7602fa127c24f04b122c646588b10e0d4a0e0308271007601ca930c7a710191fe60748273057e003217ec39d05f90036030928310e21fe412b800d000a4982941c0610f561f5c94148279142209a3eec7d30fb949ae00980bf24d61e2a403c871100d4b3e16b86dca59b087c15a48419056210293bd277017d4b2e02a82ab2593087c12347bd8f7a02fa963c2d70de14b1607c8302a5874a640f852c1843a49c295fc06101c2025c03a92bd8f4e1eca95dc11102954ae627685a50ae14ade2d28e34a49301b492452b589ce1432140c08b05014ace13b87ff11814ac6427882b0f711ede40388710f6d4abe07c82ad06054a3604780f9055a4a32956c2d304c91ffe45687fe8f3b1e7442b524985a64922955d1e70bd94aa63938752a54f2344433c8cb10cd4a962f691e70ea922f645f88bc8f871f0c05f48539196214a951c4d30de94a8639885a90ee149d607b9274919b233c46692308f931f2446487a4a53f127406e529d8952176a41fc0f5107d492e06280cb24954a6e1b88bf28feb22dc3fa52998fce1e9e45b87a6a52701941399292a52f018c05f927902a54a561d6847ea52700e403947b191921ec2948d18910fd4a3e31592578e0e495c43f528d80aa02ca945c7f32513232440152778f76231c3d74c3581ca0a9417d483f811e012c05947f18d362c6a3cbc69b18691e4e42080bf0f2e1f123c4c7f10ff21e243c987a3107e49da943c7bf017d49de93b8076a50b02fc1fc87bf107722dc41d528380e6000c0a552818f62202e464880aa4ff025493ec49701b949ee93c80be8f231e4405f47d3916e1f4a93cc7d3116e1efa3c8c7910f81203e3c9880ea4ef001c1fc5275811e06c492547cf918e1f3a939c073249b02fc92687a2a4e30b7c036833b04c91f7e45087dea3af08ec6fb47d5a3ae0be23c8c7910faa052a92ed25d0fe149be0e3814aa4db231c3f847db91921f6a41bc8c7106d49ae46487bca4d31f8c0f9526781de49960f880bf249a1f8a931c0c506051fde3ea88a10fed49860a5807324bf1f3c92ec8c70f45496e3f2925991921f2292bc8cf115d49560778808a39302548e452538f261fe2928c8d1112f232c44b424f8ff202fc3c987c28493092400d824ea49f084c12b480985f202fc404924d918e1eea925c0530165492610e826491572354372879b8f3622aa923c7270f421dba922c01d0062091a8d1c0512345490e2568474a31b1c9c8c652418d761dfa91fc563096647aa411c72307ba167428c479f8f3e208a91ec22704521c72835c25520d548ee287923990ae1d543cec79d11851e863d088cca46f057c1aa5235814e11fa919c7290ea148c63938770a45f22ec40bc8cb102d1e863d088b90ea948b639a83f50a6948ae3938754a4530bd43725227844600ca912c5ed09ca21e4911c8550a1d488639987709037233c40d521f83d205040da521d89da15c290dc72309e2167c0a0851aa4332fa490bc3711789485625686f0a427139c28752118b261d9a907c73f0eb148361888255066122ce459870690ab22fc42a520b8e761dfa904c85110cb233c432520790ca233c45c520582060c0a3acc71f0eb11e663cc881f0665480e3838869117e22ca900c53510a221664678858a3ff0da41b5831f052947f638e91fb805a00bc31151f98b42029c10281b6a3ef08b416e8294a3eb0b6414a51f38b3a1a441f48474a3e31c443858758a3df1a1c2c9845308e947b63b686e3119a233c45251eb8ea247a62f591e7917a22fc43c51e58e4218d43b28518a3c71ccc1bf8330a3c3154c8efc4e50a194776110821f06d9476e1b4836d0126087c16d8294a3b3025424f83b308ad475e3f888c7101120964638824a3ab106c7db51d380de102c3a484088003001c0018001090a106c29683f7029a474641e91cf91421f528e6c0cf01aa00ca111c22104461c722a3c7490a8e01bc24f840aa39701bc24f8408a393128422b51c780de1d6439e873f0821471637886f905ae470e25480dca383047428151bf8b3211ea8dec7110e2e1522824d053203214b4824475d8e7a1d728ddc483097546e62d385eea36f166423f51b58186034410451b38d2a1d9a3afc71f0ebd46c62fa91af893613828d6c30b2357035c10451a980d203fc04151a785ae1b6a2a6c54d0e26151a8d2c5f30ecd176624c806f08560eac20545d58bb203642ea51a380d204042188082a34307642fa849b0bb5467e0348499085e102a8cec499085e10228cdc695233514fe29f817ea3371c348ccc5a10ecd465e3a9862b232b22ec440c8cb1101464e38691918d2a463e2cc876689b7131c26d80dca31b1d4c3b7918b9172462646788cca30f04940cc4dfda30e37442aa8dfca30f15642af8dc4a30b158c3ab51838e5a1d528c0cd4706e6302a8bfc4f509ee00ca8bec2f10dd145ee11282d904d945e62d284ed0add45de8bb85590ab634b28bbcd290ac6353a8bac25504ed) (ReplayFast.packedGroup 6 0x147a9fdc6170c2a00ca9fcc4ad0bd54fde2af850f0a1a04a41df93f5837611fc9f9c1e9095a17c29f8c4f30b0d4fbe046808b0cd549e617f9278a7db1df49f5c7090ecd4fa636186c101ba4f9426f85fca7cf1b0c06e53e5840a07f406e53e3917a460a9f0c1410a354f7e17186d6a7bb1c348ea53db851a19ea9ecc6130c6d277e1468366931326241b889dea7af023404593c4a7ab19b49e9c75127a322f444c53cf8ef20da29e6d2b9279721a49e4c8bd0ea94f1e24d84df01b94f16303866ca787139c2ba53c18e8a1e129dfc08d091e1eea9dec08f01ee03729ddc019048d4ee62c9858ca5cf4b9c32253b788ae0eb48db53b580b2092a9aec10526b94ece1fc93b1a5d201da9d7c1d9020a4bd29d6c03f00c6038c9d4889f27571f3c3d753a9834e025a9d3c72104954e9630c8678870b20a41c2510f8b3606ea886d10f22221094886510f8832107c88753a38b8e13e42c353a18d2a11f29cfc581230d4e763a2877ea737025c99c81f2a7330e740e192c2a72f0734196814aa72b13e42c785b50b0d4e4e1d5854326751ede16282130f6d4d063429340a7231e8c03b538f807601da98ec62126394e36311871ca71716749c4c7230ecd4e1e04781b8a70b09c492753838b3e1d9a1dbc3b7076a1c729c0c32d25761fdc12b537f8932102a9bec6c10ef94dee16a9204a6f3139c2b75283841a4a0c9bbd25d04ad4dd603581e101b94dce3a285bf0f014dc601b842326df01d495e8098a6db1a1c33f536b8d6e19f29b4c6130c694d9e34193658d6a19f29b1c5e10bad4d863778766a6bf0b24943535d8bea08229adc68d0ecd4d661cc935786320db29aac68f056d4d4e16a81e525ed4d460f291c2a69f1b6c36c934d8c3219fa9a5c4f110454d261d283f6a68f1adc06e5345822e05929a1c1f301324ce63d887e4869712a499c434586960d1438e51c385c6470a9a0c6130cfd4cfe3e587b2a67b1a0c33f533b894a102299cc77b2651233e15088cea66f167428d5335806e01ca999c49908114cc62f481f2a65f1fdc12e532da39e1e3a995c71f0ecd49a63dd926890931eec424532985c61b6a993c50b02694c968ee82468f9b1f343c753058756104297cc4a70756102a96cc3a507f14b5e24c8410a57f1d143be5277899e1be28eac6870ecd471e3bd82e3073122ce04b88b30f6546b61d583f0919f010410787b7812e1edc14143b1876200ca464d2d700ed231e2cc8208917f0ec41d7871c916f497c93748b58e8a16fc3be48b38f4e01ca1abc87b0bd50d3e1a7871506ad22be0439276849f0194127478980ce1e222a3c5470a910bf616082fc915b021c95f48a38e3e471a450c1032359227e0e09304913701bc97c47f983821fe244ac08725b1224621391d480ef018403b407380c201ca03cc06100f101d6030807480f7018403d41898112062212bc06504ad026e043809a813f021c04f428381160a0a1fdc06707f50fe603383f8812f021c04b4447811a111a1fbc06707ed0ff603383fc84bb019412e425980ca096212dc06504b5054e0318152829b018c0a6414f80c6053a0a8c06302a1052e031814a888b02342224099810e026204ec0870139223e45f88b2910722fc447485d917e217240fc8bf103d1ff645f87fc90fb22fc441478d916e1e323e5c8b70f951eee46387ba8f0f231c3c34845918e227a417c8c7108920b6417882c900320bc400487b90fa21ea436c87d10d9217e43e885e90af21f442b488b915a226a442c8ad1121210e456884290e722b444247ed919e1fb210dc8cf043521c6467889490df233c445482b9056228a431c82b10e5213e4158862906b20ac4274833905620d23cac8710f290c5e45083169027228443747e991421fa23c5c8c90f15204646488328fdf23243f74707916a1c1a3f6c8af0e0d0c5e40883168f2b204c18b421b8fda086a009c79500251e3e3c780128f1b1e34009478b8f16004a3c3c78700254b0e07480612585493e032924ea4df0444031926ea63f06fc98f52ad80da4ab28fbc09323ed47d604991f48ebb1c7c3ae519d80de46728d8c105236118de390863684cb01b4132426d80da09b2134c06d04d1099e036826684d701b4135429581260a5228dc7230a35102e037840a82cb01ac0b240b3811e02ca31ac7210c6918f6390863c8c731c8431c463b8e4218ea290c7230a411476391851c8a331c8c28c451f8e46147a041c06901051d6e38f875aa30f02448c3419981220662206c06f0819103e037840e881301bc20453238e7a1d628e5c3b323954c8602791a8a2f701b48bd52c3a58601ca98fc089021a06740c4531d8c3e00ca949c0eb25254c6e3488766a6331a54159480b858203bc1ce82f89007202c40153178d2a11d295dc1c900ca0cb495d441180de104298ac1d90bbd4c4e2ed85dd262313e42c6530f8d120ad2986c6b50f0520a64388828a61716a46085309899e11d2983c08701ca0a940208096a60b042c0a54431805e006421883f0a60708ec8cb5301843a092a97fc4030a954bf616e86dc8f8301a4027808283e31f8c0f840bf8f8202fa97dc17106b14be6083849901b94bde08392f58936037293bd27701354bce09987cd91421f32978c39d03e14bbe26c86f8a5db03ec0dd52eb81ba03e408181baa5d320dc3d152e791622232927c2c5249d4b9641c88479192)) (q (ReplayFast.packedGroup 6 0x95449155a389f2152aad0c73b0bb9567e06a80c30d1a1382aced0f922ca19048b9559b93de0dc44cf49d193a20dc44bd5487a90e21d2accc35711ad565e1378f9cab2b005401186910d2a0932ac9c595032206d2ac8c06f00da1aec32d558f88d61d9aac6c9192b170dc448b55898b2a1d9aac3c06d00d60e3cac2c31906b1560e349863cab0327741b88986aaff01bc036957d8c221962882c06f00d23e7c1399104aa87550ca0952118d2a4842abdc01b04c955e63a683b6849f0afc12747898f120962abbc31906d155d61d2841707ed55ce10682cd04b155c6253840a8d031864340556f8e8e1dfaab6d23d04c955ae8cc80b287130744167838882a7071c0888152aad303dc0d680b2aacf0eec38e5565818603041d6805b0065558e162825ca747164c22593a2aa4b03d40414a1f943e1cb49b9838f19de443e1b88c549be717e419b84da9a0f5434a7c81672a49287e395872d0e4a341c50f8df30b720e3c3c04a1f8e561cb4683838f143d381e26a8a23a7ca48ba50fc72b0e4a1cb43948e071a0e1e043bf85c50b861b4436283190ad6288c50f8367221e0da2ab0c88b10d5443e06e84d5221e0a5405486952abd443e06e802d04c206641ac835127ca029c0b5910eaabf4edc8df555d80da099c01480dcaab722ec4408628aab31aecaabc7430ef9555627895538e9a1c7296bc43925ae10f2aa8c7410eb1553e3818326aa9b0f1caa5c6070c5155263a68548a45f166c2fe46ff8dfe21cc31586fb0e061d4c91783268dff206446083270dfe1d4aaa3c1d7294d0c362d3830d0e021bf43339545a4a21db2186c5a7061a54eaaa1c55d2a830f1ca25553f88a611f2a9ec6110c69517634d860728ba199aa9dc5a70add54e634c86090ccd54de34a80b1056954d61ea83e700654d3604a8093269954ce118862aaa6321f4454552f84aa4392a96d0ff1ff60a74885552b90b214da920c743248154a612a92e6aa4f0efca1855098b325422a92c4f10b7e1d142a45523899a1802a90d1890edd4d963419364aa3f1c1ca8ec8570a19546e2d0847aaa331d142eb501d8d2e1dba7e4d025203a067c7e455058b1e5412a84c68d2a1121e643c85ecaa2f1a5c3bf5515811e005c049802904960adaa89c08f01260ad4158869329f954464398818aa1f1d9415a52ff8e924bfaa86c5972859542e11e9196aa13025404784d308f5541e303862aaa0b025404885b90b15540e04a80910b2213cc2c65501802e00a412354ff856e53f600b802904954d9604a809326c953ee39694fa8f331e6446954fb86661d543cf88c4a9f316fc2fd54f78b4e15c2988c09501224c42a7ac03700ea4af444a54f3811e02442cd94f1840606daa77c79d0a1d53b644788d2a9d71ad437a54e98e7e1d6a7f5c1a31fd5539e16c822504cd539616994daa9c708ac116871ca9c31c74116836ca9bf45e42ac85a510ce21dc2f654dd81160af43e154db843a099aa6cc065041a1e1aa6bc64107f953560888baea9a7023424687baa16342c42f185e9216542c68a885e721615346397876ea99f040ca66c1d701b9118e2cc84630ecd532e08194c983b20372a63c4a7081d53167fd803f207d233646688b8a98743dc3209160a983181c8cb54bf89ce15c2a5ec631297746543a9433780d60cda9ffc4f927fd18be303862ea973529c06e809106d952de9e88668a96b1b94a59c79b1181345e30286091a2d52c69538570a95f213c3d6433780de1532197c32f0dfe0cdaa56c1c702220622a55c2d5060552a6070803726ba066c04c5327808e4c9aa53c09305b60372a52d1d929471a1c33d54a185be09923e4c4250a1601d43e48134975f018c5d747dd838e06243ee814ca93f0174019549d8c36526e3a5871c900702a415a42f9857a0be44018280a9330af410782990505525e0ed811f02c95256252840ea8c7127ca31527b838249ec0a854938cd252461be948f84fe0d9a186c86d11ae21ac445869b0cce1bec3b64305861a031c182548d86320d9aa45c5a1016206eaa44c4a9234d521e8c4876ca44b1544912548583d217b2a41c6050c55520627285510a1d51fe437887ea8ef1394a3b528f8c0a4a3aa3ec55128f716a495085ed28f321ec46b54778aa24a84287885511a551d62cd85faa8e7165c3b354718b2e1462a37c69b0edd51b631a83bf0a1951ae2798822a8d30b6c1cc546789e61462a32c6830ecd518e1d9840aa8c31c4c3ac545f8d261d9aa2ec62928b721f444c54598d161be2a2bc6890ecd51563cd86e8a8a7169c2f654518b2213cc28d544f88a64e52a26c8bb2455512e42988810c521c0428645778b5a15daa24c4e510a61432a23c4f30a3d51163908766a7eb02c49fa54438b2602c40c881b8a883057ca1fc74d0a9d50f63a68352a8770f8ca1cc4f10a3950de1f18520a86b040c2fc81d9238950ce26c8600a8632154286542f911619b2a16c4f10a3550ae1f4863aa8531d340af8352a84f0a341b654258aaa48eaa11c69b0cd550863098678a83f0da4a0ec70f0ecd506e1be8368a833164c2298586a82f157c915541590a616a4a09c8770bd550463a6815f0a91503e1f191e4a81b185c019540b8b4e15caa04c8c30ea9501e044808d2786139c911d22310d150162c994038e424c6aa00c59527ff06442c4487990ee21e442988bd0a1e1bf43aa53fd828a) (q (ReplayFast.packedGroup 6 0x41e63a68358a0e328042b18a0aa0df00fc0d18134a0d316649ad504b834e4d0a823c06900d605f2822c7170a3d400e034806f1f6d3ece037806d0e9219627d8c32d0ff13e5e152809a9f0b23043ab4f83841a095a7bbc6a10c853dae3ce87569ec301bc03587170e22153a492c6a106fe5342039c0e900e516c63ec88630b61094e38a854e802300442cc8252907b1cac3aa45f38f3a1432129c01100d601a42d08253236a05f2129d5d3002101ce0888252802300442d18f6100e63e5c41e89251ed63ddc2fc81750be53dde7b585a3066e01a420d85290bf228540ba8f849ed701bc03485a3066e01ac7d88fb31eee178c29585f914292496492806f0cb524962d1833700da01ac20f841d21e241f4838911480e701ac7b58073083e420c0088f611ed601cc20f89250b460cdc8389118924b01b487b407380de01b4876806f00d641ec7b08f6b00de01cc8868f212b8901ce7b5827300223d8482280730b460cdc7c1806f1eda411a039c5a3066e2494036806b00e6446487b9071210501ce2d18337124a01bc036806b00be444483c90eb1f3603ac0e78273057e116423791592006534c01b87a300e52496037841f124a28542f2904b02ea42da492c41f00de01b4035852b0aae41bc4929068a08b3dac0378f610022168c19b806d00d64114893907321c64424838c53304e6248a822c06f0022168c19b806d00d6107c83890e1220a3e0e29589229ed701a47d28f6b0022168c19b904529aa05d4892806f00d601a47c1504d9d061d9a822c0111ed6168c7b6c1750bf53dae03780691eda39ac7b884172b8a3daa41ec06f107a413482384272089413620f841d209920f60378069107a3db27c2c5e51f093e0e7bb8f830a56179450a512580d214a450a85e51f113e5e0378f97224a107c20e912ea24b449c2139124abbb01a428b94d508363ef2ac7c37911ed3e6e8a5842522c13d86209806f1f3657647b08fbb9f423d0c2128f3a9f43106420f91529f371d9c487c68d2b1d145e20f85168be7168c19b806b00d23e1c7dd8f790bce14cc50a4517883a45aa008c5170b32243c2f980110a2e104c20c841f1f6a3e847cd4fb5abb23cf27d0c41f08321d9c23691529f37107c20e8f9b225d17ce0088517121e01bc2f98fb5084e3e848924fb580de3e8489345f380de458448784250a2e3ed42f9806f22963d1cae2c46d0ecd5656166928384e24a0a487c5170022243c7d08f969f4723349544fa18b323e6e0ba86009f2f01bc0348f9f1f46106c7d04f8fabbe3eda7c6c68f0ecd243e28b95c52bba243c7b0c06f00d23a0c73e84171cf5243e0348fc12b2a134caf091a500d201bc7c7806d1f2e034c06180230d2a1a1c2398307052a3d847cd8f8d04de243aaf0c0692bbf105c7d7424f84de093aacac015004656549d391a4abbb145cae2841308da57648d255db838207da7c6c29d054a3e32aecc025002a1c8c39083f0ab8b01a47e2558f81a6030c1855587832255da4bdc7472b0d145e4bd8517210a28fc0348a010ac23f0428b9085147e28042b095c50826009400a841d2bb20fc439086912b1e45aaaecc41922a5571628b9085147e25ec50085612b8925ee28b8011028223f647e837912f5196e8ae842722c1004632d8011083e4152492c2731249094e0cf8252842f17d40be4215842e08543f650518ea23dbe3f688b8907b3dc420d8f6e8a2f178428b90510021002641e883b239e4a1c004814ca0a3178482855d784aa249a828d08520a2575a40cc8190ffe09e2aebc51729a957563088636aba7008400a859d0b42051aae7c7170e22152aacbd5971f31573648381ed13d50036165800ca11b49b412c50518ac6157450581411332410e1bc89068a2f410c846905108264214037915d1e8e567cae285630aba1094505914b0a2e1d9a828c419083e454c20f8413211a45ac235959f1ea61d9a821d08d0826196c20c95cf20a25734821465b80de412a32bc65b0e22195aae8c59d2859573e01280150e461c841f88eb8ab9b567cac755c3a26a107c89553b380d601a40c1508d80de4eccae1912a84a7021c01b80990f661ebc3d387d30f7601cc129814a9ee7069c7b94fe9ab9a42340d18fe8ab9b069c0ce8fdaab971d24abf55c98e4e1db2ae3c4530cf1570eae18427276657160379160ab874ecc842806f00d2570c2b1855d0bd2155c5128a0b1f0616740ba942cab874ecc034806f1f65564634a80b108fd53560348fc0a76701a420e841b1f813dfe3a195909ed34aac3ab4f67875211127afc1c729a93d762c887669eb73d747b48f5b033e3d9a7aecf5d1ebe068c7bf4f5d834e06747ae533f847a18c27b9c099267e04d2008c0691ee5001600880052765570603580691ef956fe39d875aab7b07a40bd55bb8d1618d2adcc6050c5156de20e8fc4ab6b0d6c3ad55ad862256b27c5c23b1f1556ce4b1823b13ad421684295a10eb156c61b8896a93eb27d42a8855d13e527d64fa85531429264e1b88992ab5f155c2ae89232b522482930c37113450bee93082faab470354068806f00d61774ad185daab5b1814a41873724ad56a6037806b09e2152aad0c0d501a21cfcad05085a2de56a40359084ab5356a42968fb4ab571cec3ac4fb580de45927bdc06f00d601a47df8f7b0a5a3ed2ad4c06b00de1534ad3c9c506e225c2ad2ca1b1352) (ReplayFast.packedGroup 6 0x157c2a88da491eb087c1254357a16216142c9844b089e09fc04a8297032e0d941b182890ece1c243c083572c1e00cc06f803511ea041c082810109ae58568a68ef71e723d547518f271d0e3d640e282c100c2584e24a88ae91eb11fc02e82b9020623d2a18ce9d1d42179c74748f59dee3d542f38f4e86af1c84384871f087e0054035806d00de051c1ac854f286212b422c83572c260de447a561380de01b4034805f2c26585c09880112c29585e7608eb71d723abc75d8e6b03a2010c165849101c222bab09c06d00d63a647458e8d1d2604c419688ea86af25ac4c0899f2c1626344b886070cda16a41ab889ca86301bc036806b00d211fc1df95d9082650c4b0983792c2b01b40358069115a23ac73c8e73065a39b2b09ce991cd23a2c74d8e9d1d423a3474981d101da1244085853305962ebaa18c7210e3e25ac4c0960b131a25c4303866d09ca50c444c50b18b26112c227809508ca117c05780a9216223f4b07561186f22c1ab07c285032a0372858d0b12c1d5816b0285e30bd23bd2b07c095032e0a2401988f506f225aa858c197028e42c2477c37906e223ba858d0b10ecd2b0e1b883791585453616e86d8a1630654104902d2c0a3d2a857caa528462aa2816d02d0bc617a4858850b206140b6816914d0bca42bab06c7270e5a3162b05c55f0aa2328ab04c1d30411581e915918318b1581677985e71ea1580e1ae8f30ac0315742af8c80a09f31b46348c6518de48ac30393d10cd940b6285904f0bca40b2affc8e506ea258a9cdc0e3273504de02381368f2712443c9492181c624827bbc72f1eed57f627c9410abf703a40f9538185964e0288ac1030411423e395908ea0df023c88a4f9d8d123e727d0c10d20dd3e5e0208f969f373e847cd430d8d360c32a9fc5932a7d55563919554a8eb080ca3a54d78926535aafcc0e70131533e16a94ce8fbb04443ee53a9807e4ea22bbc4ed0aed49de3469276a6e3039c9b855f7858e0a0217ec0ef05f922b601b88acabe31654af851118b224442826c1df2099245e0ef8916a0fb00fc83e55918b425642afac37f2441471e0f291c6a7ff16549ff535d83b24d729ecc68b27b1227e031889e912b038444a54218d0a5082a92c04b2a494e7e0ef939ea3ef19d48fb55f38c1219b2af8c1910b1557be0c895ed8b121c6c1b655eb89520b7406e55c38282147a488c9112b8557a61b883771275579e38a8366929f579c4a7868512a5579e34986891485579644c95e3917a1d4a888c1912221578610e826492231a44488869506ee253a488c3770d2a1a1c4a993d70c0e226443e95dd1221577e18c8350abbb08ec31555d390fa18aaae2d3cb22f1570eae186951261570e1b98964ab8308e4a4155af85a609aaad2c8810ff504de2858136ab3f00b400c824aaac7087413454dd8c261a1431b54d58dd252cc3ab400581d60012a69c3a507f54d169a281848f13128c16e86770dad00160028788a95312a40f2877b0bb550261099562a6871d1427c85c90a894a4e02c8146a3eb44b489d866521fd423e2aa84e50a713fae1bc837b179917de2fb8feb211d470e2cb851aa2b71d2c448c6110ca5196e07f830a8a2f145c7de88911f81145e28b865a916700dc45951598c624496a9886e4a22b01a407a91c2a22313cc2c4510d8e3a22fc871c61d006527d639389f4a1c30eac9995071844a47d2459c0e11165413625085830bb5412e343861f08a219e2823d047209629e411d8a86a09708dc11c8a9ea08f2984537823d14c53ee62cd8f8c869b195c329834d0e9205927dac1e107311b5610e826c8da71b4c06d86d49f3b0a3415947038d421dbc469881f11060cc438186449edf022408881c724d51e4e04480670a52072c3c99574942b1ca4302955b0ea5280650a8a010ab227f250ac55f0aaa2852487cf6f0ea50046035890f0022570420f90829f1716840dd4f818e1a1c242a74f638d22285e390918e93eb1e843b64921807e412a127c20d049d245e2c1819891bf091c31d48c781de3e72403c281100e5372431c92111be04c448b45af8a061c72008c90f2bba0044094806b00d216bc0be45f7834e06747ef45af8bee16bc7d0890e8bef218c2fb8413121e16bc20f84191f6a5712431c90f0b5e0044094806b00d205f4aee8413083e10647da959f222916be48795dd002216bc487852d21c204a482388630bea080c19b89c506ea23da431c41300da01a400a802310c627d450a89fd0ac6167428d8a250a421c4c1ad932307d225c412595af2b4a3e2c50b486380de01ac2a695d10b464214838855d0ac228fa2d7c011025201ac034817d121e5774034890f002216bc20988c72b3e41322d7c10b01a201a401085e10bea0cdc7df81cf092214cc80187d90406218c47b85af0ad606647c081a30ada3d8c22f8fb8a1c301a47d2806f2b8540160358180a007073c299814c921f4384037890f222644348708011200640140379110a00b438c07580d100de01b402f865b200a1164876915b057e4a4c3d187a50f6252a48b281cf29a54436801806f1f35243e487910d22290c263468695061144564638766801b073400648c781a2030c2d088c6a223196c2378f9aa21b01bc7a345f389ca1cac2f98750a20b164c23d50f18e5614d442f9408a1c701ac037907aa1c30044823c129208d41f60d380e30131)))) (q (q (ReplayFast.packedGroup 6 0x512c45d504f8e4e4f2a812c357012a10fc22b802507760eb48ab902505520c0415392792d2e18eca0f876308b64b44827969907260e34b4a5699887e0da4abb87150f025a5656183712d65413e22b802f003a051c1d6802504fe10fc8278393071a551cb4c504f88ae00bc00e8147075a0ee401291d904fe025421f83692aee0c3c38a87812d2a07a4129904ead2b079c0a49694ad0f0dc4b52967b0c0e19b41bc889d15762ae44369178acf70de455f52d188ae0ee41dd961f23b24b441af96a70e394b46144828506d255dc38a826525a21bc2a94cb53195233246608c4f09ce182439786ab2a51587e39d9684a83f115c1d683bb054e18ec1549697004a025493c830107720a148ec827f087e11fc995936129be133c387836926ea587c1b8941eac3f5894b0f967aa04b0d5c22b83ad077618d4144835708ae00741259024ad0b1c741af878084a70a1406e954703aa094c1b4541fa162507c1be837915762b1cb588ac8a9bf0e4c47e50a794da429c6308c6d29be317a812c43f06ae476422b802507720eec1d6802f003a051c8ab96870572117c2338095050a02a406e968520495aceb5983112d6f0de455556b584fe5a66b1096992d5e0dd454d8aa715522a4454b902da05a139c8c192072a755ace858962506f22aec5638ac9157e139c3938607240654eab4ccc611526318c63796990b4e06840d29030a15732b45518c691972314c8558cd6ad0b17f43b395472d09409615c80a904fe40940f4954703aa0da447e87150a9e413cb56d0b106e20de455d8ac729be2ae2827ca6d2c4a582c82790a786ea2a6c55394df1531409613f93e303ce0df41af8393071a0d7481290a6909303cc42450a7ac4a09fcb5696b32d6a1c7439296af205a429c303866d06ea22649e48aa6a14f32a466490a7153d5ad693b961ead6732b465c8cd519ae5ac62d38fa2a7c709fc0a481e106d255dc47e830f06ba5a54812d0252c49429e0f685a7214d40965618371216240b481286070cda0de444c8ac727c62aaa812cabf02624092b4ad6252d5a5a5481696af86ea2a72b4ad64f06ea2a9cb4a8a90ad5b318c816904ead2b0dfca7d5687ad0e4caa8abc35708ae00bc1d683bb077209fc0c3836506c606640e9969505520a9cb4b863b2d5242d4b55845b099e23f4858837122ae5892b55c63b08fe1d8c38e8ac30e4a0dc41bc8ac7157e2994b50c607260542d6017801d028e0eb41dd83b9087e5aac22d84cf11fa5a8464790b519715aae23f87630e3a1c94b56969906ea2a6c54b8a9d2d562a9ab56cc8f195a32e466a96aba78640b49e556a988ae0eec1dc871f2c324cac38e845b2d4f1cf497e86f0ad4b0de455e569586ae115c1d683bb05125a5415c86352d4550962729424a2af0de455d8ac9156a2afc2d383c722ad5a8eb4d8456ad435a641ba8a9b153a2a7c5548a950b4e455c1e38a96a157169c0f6837f2155587e384854f06ea2a7454f8a95152e587c1e38f3cad3f0d740bd569d83da537ab4dc01d04955a66b458c5cad2f134c9db569586ae115c017819903a60d8c0c383ad077609fc21f82ab08be119c31c968911fa17f4b49cac32d230de41b890b115762b2455f942f28155a3e9e1968da40e1d4ab44c27f2c425894b45837515365a2454f568b98c23194b44d3c3285f181ca17886aad0f116c37c56858e1e0da2b41c4a30de90d5e8cd83569c0f0b6c70394a6a687100c9a14515a4721452b40c55f0a2959fe11d86fea68b4d140c1567d8be2479e8f38756acf7318cb00904eacf3516c336519b8b2606448cd8588acef1a646ef48cd919a1d52b3ac3f50c8559ce30486ab0cdd59c634d89f4acdf48ac3a8872b194959b61e391e086af0d5cb34566b899a17e2a12c131284959a62c996678b1259963868766acc71a6c92354258e565092b30c05d08fd597e1f0847eacbb1e84950565b954a0dd463556599116595e46a876eacab31946368c5f0c0e1cac9ea5653a316460ab28cc631526317ca3b81a928f9593e554837518dd59361f6964b848a18ea1abd63d06ad592645e92a8ac8f2c8c0988de4ac7b112c227809511de0a240cb85932c7959164478898ac871a84a68564183a60372b1ed60f0066135405485fd08fe040cb1e563f89ae0c0423f963d80ba0ae2b0aca6d21630de41b88abc94db2a741ba8c6291fb4fac3c043578b260d8c3b387090f020a241b1819706ae42c4225844f012a0a5c53688fd2c1e00cc06f8107020a040426b80352c2929b63908289032e0d5c85885930896113c13f8095087e11fc1df88fd2c1e00cc02e82b9060258f4b088379160629b411d9634a4f7018c93d563d996a32e465f945d197558ee1bc8af092d300444b45639a7a248cab1bc37915c558d6303866d2ba7574c44c56338aba157c56a4db78aba157c6db563186f20dc45628ac9157e0f1ca2e562f878e52f2b16c727232d42d65518c69198631f40f683c7216940f6168830aa077214c44b850d0e0219b2812d03b204a179c81e5623ac465884303962b98ca58a61ba8a9eac4f092c15c5625ac4a0de41b88ab6ac4b2a5c1ba8c5cac4758843368899112e21f4453962306ea2a7caa68a94ac47316c63584b30dd1588655195ff86ea31a2477c8ef2bfd587e2ae855118e5587616e86f2ac371e0c3c087430f11586639d8780ac2f04640a34da58aba) (q (ReplayFast.packedGroup 6 0x53ee2af837d071e2aac188872d29f61d5445d8867278645e43ee568b89461e2422b86112cf30eb431a52078e0a143a857d62115fe5894390918f05120a148ec827f087e596cb3c8a9b153a157c85787450e8e2a645489179240e460a857d1d904fe10fcb458785071e2a448c188bb112e54e433690af15415a2e390827f087e1a5c25187890cd6115c3088899077222f438e918306322a42b3cc37518c631842af93d32a7219ac3368c670d2e42be30190aea7a7139c44c889d10aa21b4b8250af8e8619743c2838f04c92b362889025050a0d5c8ec843f2c6a5b2c5664b27ac422ba45938f572e125b327abc37906e22b1a593d6252c9e508c34d88991116225c46a88a715fe1c9c3b7837d164e0e6c3724b2798ca3184b45860709ce061cb7f4aff954e0dd46364ae9adaa596a566c27f162216648c987670e1e1c248578ac32daa2b341bc8ae72e122ba2566c70915fe0de456693d30b322c54b359678959b16642aa85610bf215142668acc95ff1c241bc8aff164e1a6c7ab85ad0a8a2bc2b65c4a30db12c8e1bc8b22a15f2c448c996cb215e32546489709192542be8c996d12dbe2a9c5549701215d5b7e8c996f12df65b7ca11869b0e4e2274445886d11aa4f0cb18876eadbf1664b3596deadf732a4b8385550a8a325ab78ccb119ba139ca11889d10da15bc2d6854519455b466578cdb198a139c303866d113a21b42b785ad0a8a3282b65ccd719aa32b45518c8f0e4e139cb0896c18ea222ec42988672e0958462aa8545193d2c46b65961116220de4572cae515b92c465888379161a2c2cb848b0896232c441bc96370abe5b0418696f116295b0658093d3a8461c9c9e9563795fe0c345934b1186f22c94b608b10ac2358dcb08837915f62c84b468b1e9cc7398c71496d11cc2488eb5f84e70abe488ab65d6fb2d96321cb74d6e919295b2eb658cbf197a32ecb84d4232e031c9caf256cbae025c0c2af97092e0e5b2c554570999520c3466457078c0e19b444c889d117a2154436922b0ea232cc37e9705a7860694287570399620c3466e5701995e336c662942fa85e5afab7dccd719aa32b465c968d191d58d6b1a85990ece586c38483930efa128c22b96e1075a135405491b6ade3181c3368899117a1d5ab42c8bb0ead59562af9182ac6b5894b2a96212c360e3c21f96350efa1c943a2837906e22aac55c8abb157e0c4427286070e0e21b48bc90b0ac6b5954b10961b072609fc21f84a30eee115cb7083b907760eb405496850ec611fc08382b904620de41b89635157d5956b10827f087e29b4b1296f12aae1df43a2960b2caa0dd45528aa7154258e6b1c9538ade3586c1c9827f087e1a5c25187770cd6115cb70965b112e0ee41dd83ad0152229cb42876308fe5bae25686e2adc3115c01294a6adb30efc28956c9ad9a593ab18c37d2c4f061c1b456238c225a9aaa2c30b2c4d1446b11849706ae587c38f902523b209fc21f87670b321184aa2953d086658c428896252a7a5b24b664511ade21444b75563195865bbaaa2d6212db210ccb184dcb86e2351256dcdcb061a0de456d4dcbad8e37746e5872f2ce6169caa256c9adc25b24b7d942311322274445837910da23545828af527865344304872f09ce061c1be96ff911e5bf61878368adf75b2470c8e37161236c427386090e5e59cc098889910aa220c289850f082e190ab70d6e128460c3434d889706f2229cb7a8aceadc30de458c96e115f95be61bc8b0cadef225cb79c8a70dc51446b6296f318ee32dc65d8a9d194e1824b3984e71132227444b8855110621b44538f770aea1b8c20d81a5082a1442b79d6c52de6508c186889718ea229cb7ac4b30dc55bce65796e119995bc666d8cb3155232fc64a8cd109ce1a64a9c8899113a225c42a886d114e15d42b786e3034a178c28756ef9972334c66b8c8f195a332c2d396bf254e5bb639786a10ed95bae64396e999220c346445679acf25b9e1bc8ad6adcb181caee56e38476520ab70d6bf2ac259cab60c6070cda0de444e96c115f95b7e6648c952cf2320a6f0d4830dca09bc3224ddb9bb63782b6ec73f0a895b6e083830aadb329b4b27965b2d960c34b6bc37518c15b0e1c68352aa53099432e96d714da5894a9496c32c9e596c1868c60ac470d5c812871f0ece1664233845b2c455a9e39e8652ad0f361c3508d7eac630de41b896252c622ad2b11c457003a0eb41dd961f05120a148ec827f087e18d412582b905ca0c2c06280ff2d4e10dcb10968714da588cb12562195865882b6bd0b12d9a5b5418696cf86f25b3ab6ac37906e22b12b69c71f0e3a0da43a083989bb71a846ed56d1963a04c46f056cf86e22aeab66c37906e22b22b65ca9b061a2a92572cadb15d20c3457256c98d361aac71b56c78d361aac6ee56c58d361aac666561f8e3e1cec3be84a308ae0ee41dd961ea04b5a748124d918ab2158c6c856c38c0e19b4b278375113a2a6cb60c86d2d7f139ca9d56bd98c231746318c6d18de5a36273953b0e4e5a32b5dc50d0a6a10542f556b980660c84b59c4fd0e395a9e39f875b0a9a151438d918706d20cf41cc569d89465a6626286f0acf3181cb3c954cad2b4624950504fa09e4f0a904ccad1972335466b84e70abe54ec904850ca7d74fac9be4df98b5a37e2a1fccb315523294b4e8cdca5a313f40b0943ea2af) (ReplayFast.packedGroup 6 0x2b5e0db8ad70bfd48260129208add3139c70656e18f121684995968eadab0dc46b74d8b86e2362ab60c4fb00655a3e1b88d889a470d5c0e58789050a02c42d091d904fe10fc58d941728da348c6d78ae51cc6595c0b3940b86e235020b3c0b10b4209fc303866d06e22274445886d11aa059ca178d3e82cf169ca9d940b22f2572427181871a761aac0dc81b71a861d240b3854eacaf1c9ca3680b123b210fc58f9657160e4f141a6c5a127a60d349eac4d30bf10d361a68e2ea7a7139c9e9434d8aaa37dc3a485450a9a1c5c27e815d0699398e73183711a95398e21f8b1f1c830dc433686071af92b962d0932b1c7e2b941b88d4895cb10fc58f93c50b424cac8ec843f1c822b947194e419af6139c2d396bf10d221b4433885511ae21dcafa8d1b2cf21544b788e029c7f0dc46c74daf850a51b458d8daf1bf638fc1b88d3c9c7f1c9ca17827f087e0dc46ae8d5f0abe181c9ea4dfb86e235a26d7c5a12656359e1b88d669a470d5c0e582850b4202c4a0b82890f122be46e58a3ba8da4764a1784e70b4202c421f8d231c7e1c9c58393d3147602546d78555099e37ecac8854d075a0f847314e3f81623904706c55f1c7a1d5a691c4e70b424cac21f8e3f1cca169ca9d886910da219c6c4885511ae21dcafa8d231c1a59e62f6850f2c2307a4094948a9c1b1544b788e0c95f31e24571c3711ac52b5e24b84d515ad1e2658d828504fe10fc57c878915c659e4b478897163e229c6458c912c223252b47c66d0c0e3324a118cc4acf332a46578cb32c73508cb08887111492c7e27380b10b42025421f8899113a215443693c3030e06e40948513077e564424b8457004a2c7ab08c69b28ba1b8caf2c3bf095a56429fbc73306fe1dba571c0b10b4210fc6568c8f19ae4cac66a8ae30e4e53c40c3968e8f132be48ec827f087e587c3c493c90c1e579456693f71916324ca7d8c46a7ef02c4b0884e727ee313c8128cb4a7ef1684303866d1132227445e885510f64fdc62696378e5a1d4ab08c4e70162168466386070cda226444e885510da4f0c0c381b9036e04a40b3850f0a260efc1e3854d2b223204b0584cd197957966548cb1189653ee303872d2bca19b29e4c2850162168404a84a308ae00941d69591163e0d8cb0d4b1f836e0414569c1fb01b91e2657c961f016232b46478cd509ce1e243078c530e5a1d4c71e8ad28f1332b42738cd3016216848ec843f0d2e128c3c484570e860ee41d696112b2212b437193c9114d2be614280b10b42476413f843f2656505c57c946d163e322c6438c951926181c3368c5d113a222c43688d529f650bc64454fb8b4e502c91895f5030e0df4abb8c46963f2c7ca17c4d30de12c7e2d0932b016210fca7d84e7285e2c7c3938b07196a181c3368899113a223c436830f278615bc0c385ad036e0da464c81d72de20e6258fc5a1199232fc303866d1132227442a8b1ea85f331c66e942f197953ee2d0932b087e32a46588ca71966181c2af872727a951b605885a1012a128c22b8025075a564426b80dd0ece062c38781b703ae0da257cccad15f2323aa0bc8fd27d6537c1b196e127eb08040db53d38eaa22ec9e4c85310ce143c9e18129030e06e2904c0d508ad40ee1dd845695c732b45718c8ea04b157c71e91828c1f0e3c3074e3d8b4222ec4618853163f21ec9fb4b1b8b425112584c105036d2c1e27385a12d7e21a4433885510ee4fda57ec86d11ae1db257dc3bf2b212be62d0843f26562b8c572c4d3040617f2571ccd519ae168465c92090abe5afc91183bf10ce04a443b93f495af062c06e4ad399722b368c787090ef9243e93c86f49213166499548918c121ca4487460f8e8e1e12288c7430cb90f2622b83c1877659e20f8c2dd0f05072e1ab91d904fe10fc14290250a222b3439090af2d96072c8c781f106f22b9457141f1990e5ba464741cb8e422b4c57e8b0915f6463c1bc81cb28461a6c3938899111622f446a876d03e20c34b2b8b0527925bbc2b08ad083e32bd42af85a924662bac57c87491121072e1b8837916022424b7c8b0d09ce58e458d96ef15ae12cc3ab88bb1182230c4298867112e40ec3cd887b0a1e4f0c2b7866d07920f0437485f1025a072c307878701de07c257dc37916422becb46918f160d2c263908afd1612463c58f4b2595420dd46334b23adae2a6a58fcb1f2846226445e885516461844b778b25061a139c63b856128d92c96a0b8ca69647508c44c88bd16460c34b2b8cb69647329c655855f24652c7e6598aa9197e139c2af93d30cda1becb604b098e42463ca7d4afd95fa0de458f9637231e2c2a57eccd52e06463c65e4ad38e422c8cb6a83791c7a2c9457e87272cae2c64b778ad30ac24f2443496bf231e2c22b6ad18f2da92c8e5918cd8adff5bb4b24d64911a55bee27e8032adf3157cb7c56f182be15326d7c55f0ac236ba731c159006536c62af85611b6138f6731918f1c7959ce38b87110a89595e39786ab2ce6589c445837d2cad589e27386090e5e59cc44c889d111e21b4187962727855bbe1ef953cadbf0efc31a56d599b632ecb468caeada322f491541db83b6047c0cc568b86fe314aa7dd6ef24120efca9e53c1a47e31f2857c721087e463cb1090af06f20dc48589625158e2aec273968b29f61e149e087250e8e1d0c55c8aab158245e418886092405))) (q (ReplayFast.packedGroup 6 0x567c18688fd121a03640ee845723ba5a6a486c19926b123f61b3836b063e4f4c125430d91f20e4c186819926fa1c541b648f9abce1e02288c0bb03ce482404a851109a617f43b3890d0e1e0d9c52c830c8a23589447c81e729be4cac21f88fd0a2124360e981d706d5240e27384e51bd923f61b888fd216123fe2aa8aec90070c641c683668a23079c47c80d908ae00bc00e8147075a0ee4a6f932b0176476421f88ff06fa075c0ee81e1071a0db438787150a22153c5368803287e2bfc5918375205a2a4247fd4df01b2115c1d6932b087e0d9c1b5830f0e1e0c64a7d8511215629b447f860715fe2c8cb27872709ce480cb5f48ff9952331c664902d189d23e605d88f9283a0db247cd32b0176079c8ec8187033200bc190845706ce036c9f5837d07324b44b12843f11f242c421f88f906e223f61bc96cd158e5a3455d48f994da582c401943f15fe413c5914803aca231ba3c4c36703ba0662288c45f26c20ad2186d279061a059a0f3c0950176113c22585932bda06540cb88ef24f2059c0f382b3056a088422f8367061b0b8c37a41e7a4f200cc0e5c0af0569059e93c880301b902ee05d8b1b02ce079c05d827f087e1e2456b8511163e38c20b3c1e723b202ec05885a1039609fc21f828505121e24a0b946d061a36bc5728e632cae059c502430d945a28ec50341e7a33602ee13f843f0176166499581e711f20c342699635164d23e650b80ba861b02ec2cc85f883cf58f4b3440bb83ce1c8405d825388b61d9a05dc1e70e423a3c8ec828503960224043843f061a094c47f897d121a5b2c7f188f912061d9c05d869b141e297cb7c88fc91f3021c0448fe31fb6588c47c490d83ce1c84233876691ff079c747961f215d23e6044808711f2262247eca37121a04c4a0348f9a9ce19047e9430d83ce3a3c8ec8289050a072c21f836327a63a64b0b8253132a119c230961b2d9625f4a7d88fd120623fc186836306ca1c8413f88f913121844b77863b0f821c743a4874b292e5a7a47fc3b9024a473422b48fd84fe588c4c48ac3147a23e604388fd0d320de480888ff11f2169c4864995a88a079a186ca09140627fc1868a0e92fb25e44c7897d132a0c344d04a3d94062b6c50748fd94b6589c517425394b2094c2308e8f03ce12e622b83bb0c69094e0f38e8f2d3a115c1dd83ad2c71079e74781e708b6094c25c849708be116ca0f8a3c84a73a3c0f3845b04a612e69958b1084a7125c22b802f0332117c22d81cb010e2954751936083cf3a3c8ec8289050a09fc21f88fd03ce2c44b0f96cb04a60314064845707720eecb69830f0e2a0c64a94962084a7079c1428e8f1622587cb65871f11fa47640e58089010e1d9c23380bb1fba3f8c370830b1fa9079e47e8e8f23b2072c36f80bb2d3a079c22b80a9252902ee05a800b01760224043846708c23f6c7ee8fe11fb2105425c884d10760fdc2948fde83cf23f47479209050a072c044827f012a10fcb4e932b08ae0374017801d075a537c0a381e703ae0e34b4996b483cf115c017801d028e482404a828501ba0eb4995843f04a64f8c0f3425388ae0ee490491d9012a10fc0f482532d5a429a47ece8f05120a141b193d31d3223f475284672a892c46747827f087e58d45884ea584fe10fc3b3961b0e3e2c4247ece8f11fa00bc22b8a5989461bc247ec8fd08ce3a3ca7d93d306c60d9490482890396022404a81990066036452a82a72d520eec1dc846108ce09fcb5590b494ab036451ec2892d460ae247ece8f06c6072c044827f087e4cac47e96892d22240e51e8a2d14b2240c5038a550262488a74cc0c528253a3eb348363032e164c225844f0512072c04380952862117c3b387091d423a643c088ef0066583cb1f8105020e45347478e951d4a0e743b589f0a86359a40cb85930896113c14481cb012a23bc019960f015e11fc02e82b902061d9c04394312c295c3e3a2871cae1b032422b570783da42f27abcf5715fd5c0e22b849708fd5c0606c8398ac7318ec155847ea9f7074c1049413833203240178456a7fb16a46f653d3803200740cc80d908ad4f262ce83eb27f9409625985f093ef00444fb49b9802226e2720c8672825348e0808082959b139c1abc0b11c19072e0e5835704fe10fc3c48d2315ae39042888b1f159a0dc4b848d4a9c632b341b88d412c72352a58fc5111c822b5c3c4827f087e4f243078b1b06e23504a7d8ce0959b0dc46a345119c822b5c3c4828504fe144458d80b1241210fc5668b1f278a38c4a1197069c6310fc9e2970304065c02566d70506e235a4b1c8d5e8a23390456b878905120a1405885a123b209fc21f93c90c1e2b3458d970d09ce2c7c9e28e312a7219b430186fb27a6157c71782650a2138c671890251a315c36b868899117a0dc46ae855f0ead5c369e2970b86e2357ab82c3711ac95c0e7188b071ca539063c485a11c820dc49958d489c832c6c56b8789050a09fc21f97032e0a2c7c720942306e24f146bc570786e235f2b82c3711aca357c6b486072846226443e95dd16e55c0e142827f087e587c6b38b1f0cda181c6bdc3711af55b86188832695af1e2456b8dca95f30f7cac84ad78f125b8414280b10b42482404a843f15f25c0cb8296d504062b5ab82cb071b155c0e57c84e70f125b8405893c9159a3834b6a44d189a20372b80c5a1012a) (q (ReplayFast.packedGroup 6 0x25421f963908ae00c41d696690d2e1b0c33382951c62226447c88bd0726037426b923515fe2a742af9678a46b168491a567995fe48cc5925669861a115c01881e727d63a663469209012a1e0c3be839107261c5438480dd052a466474c836cac73079c9f58e8f8d1a3a3a9f5c68d061a482404a96390c5e537c9f59278aca3297caac843f196a331c6548cc1189e157c30487292b8a326c3a2877d0d2e460c45d88970ccd079e34681e695c70dc45f24a8998ce0d361b98bc683cf0d34571871f03ce59448cc8a88aca32b8c38f9650a9f753ec5e44ae3869a2b8c26996672c41362e6108377195930f666b837718792b8e186834d087e362cb348ae32daa362cb34968d2d1d59a66568cd52d1a32e26c5cd8b19ad0d361a6830d2cd2116c99556698e3e476437892c709461b7422b873d00620ee41dd89ff04ca1962b28c7672c7316840b3434d861a0d3426996510b322962ab5c3712c712b1e1b98ac694b317f452c8e07a412025422b93b7003a03dcab5956901661c3c1b6836903fa381ab33c203245d595e02e83f0aca30d3418684d30c5e059ca36c2ff28da1bc21a6c30d069a5944b074a8386ee2a0aa46c37d29195306a608c62acab1aac397876caca30d3458dcb1b02cd58fe1889050ac7b139c30387272d7e169c434886b10da223c44588d7061e4f14a489230ac3f08e48cb434d869a0c34b0f563986ee2fc2b0fc43f15ca587cb1a837106ee2f9cb468bf0ac6b0dc4b13c37717c9587e9f696bd29825a34b0dc373179953061b98bc2a7db318471fc37317812b965728b0786e20ddc5f94ae5979e0dcc637462f82ce02eca9b434d95ca38fc1a693ed061a10fc0b380bb01620adc1188d7b1ace5afc434887d0c5e0dc41df83c72b22133c69b434d960e1c9c18691d9087e059c05d80b12a6e0adc17f823128da53043938e15069a139c355918d11220df41878366960f1c9c186843f02ce02ec05882b7160e08c41b894c11abd4fb61b88d709fd70dc46ae4e3f95ca0c3421f8167017638fc0588cc7196232f415b84e72d7e169c118886910ce21f442a88770c5e59e41df96011fc7133cac84e3f8e4e0c3421f8167017602c415b82311c7e2c1ca608cb49c7f53046544ae595ca38fc1868167016233741b896e91ad133761b88d7295cb079c1868aa9196633745668cbe83cf079c0cd962083cf0de40cd830d087e2b940b381e70c0e0dec7f58bcf08b64fb47f156158e121c2c32941e795ca066c0b3837b1fd62f1422d84610de254f496381e695cb066c186843f02ce5854303837b179e4fb43338697280e2eec1e3856115c94fb61bd889d10da4fb49eac59927a9585e187836cac2b066c186816706f62f14b07c72111be1d9c22b845b14b14fb65e096bf178524360cc890d06d50c36346830ca55b08ec5a1519b80364ab2731c5a90ed92a9e1bd8a9e861b164ca22830c94f321bc45c430d8b262a9c25c830d1cc658842c993ed0d2e12e48cd9559087e2a7c53c8aa10c0e199c44c887d2b82298aaf7c6052bdb1ca48cb4fe186221cdc3f64fdb8abe32da553cfdb154e164c18684b91fc1503631e863707da50327edc379061a2a9c7ed52c7a58e1be2967d2cf0df1217e43d885f10ae1cc427285a92d752a9e2c99445154d504e2c2871c954f504c731830d0b2612e455355e797e2559e1bb8c6c954f164c553837726562a32553d32b154d30ee61d837719a954a61b88a9ea82754a4a098e630b260c3425c93d2aa8b0ddc5f4552986e2504e7318593282612e455154fb86e631a2a09ce632826164c25c8a92a827398c225830d012a10fca7d95292826134caa2954d06e6164c26985fd125e29e45dd90b527ca0b4493b541386e62f3c53c8bb728262f0c9ff837f11725a545df552986e62f12a7dd4fb06e654a2aa2c60710fe21c47f1cfe30ccd54a618c892f179e29e40c893ff216a0da45df827f05b60df41c693c52972222c8fc88d525422f0aa7dc3190b262a7c4c08191216a0da416d838d287f52e49fac0a727e950c683895dea83f0b741b354178e92100c2a25413976e59545e14b27964e31baa03c4cf0de14f8e39d877ca7a70ddc53d52d194f20dcc5494e63861a398a94ac7290ea53f867f08a96a44730241bb8c8ea4070ddc546519b86ee0dc453d50b58b2a57ba857c3b92acd42aeaea86570dee456c92450a78aaa157c6fb48df8062007446f4e8f81b60324747504f8c121aac3334feba6563faa816c1070605404626c86f09fc71a5c3784e3186ea38c27f0c37714fd3f7e1b88fdd86ee2f827edc37b17792a26551837715112a1e1bb8a869fab128c06e4fd386f62f22752c37717d93a3e1818ac29cc70dd41bc8e3186f62ee246fc3bb075a237a6f6c4970bf136beb6888d2964f1aac6334b2386e22a7258fc37918c52c463958d5a95cb512ca264adb86f22b9a56bc37115812b0e24b968294bf0e3c52ac7470f0128f611d8a64947738cc2a88e02946f1c543ac4a038e92194a4ffc31929392656b458cd692fb1c6c1b448fd8866014421d45118b2a12e60c89666861b164c05d95ef02cd079e25186dc82cf079c186851108c2059c06c84b882cf02ec0f3830d0a22116c23088fd2412059c37848fd86ce1c6431a4511a88a0c320b3c09509460b8c0b3446781b60e62186c0bb03ce482404a851108ce116c15a82b705fe) (ReplayFast.packedGroup 6 0x1b92be5c4fb0e395f2634d9728af8f0efc23a57c5912e4624b9a57c38b5a21942b854158aba50548f057c19a9a0dcc60857bf86e62eea42ac86910aa4ad2bdec5a92dd95eee17a8b34af73015c0dc57b7aa6a18d2bdac69b27ed5ece19d8366a8d30db4a348368af630e3cb5557af90de2292a49c8a7114a225c8c4876d0ee61beca4957ad8d361ccc3b655e38e4e5cecaf188d2af570e648ff57a98b2a5c7abd3c27f0cd15e9646088850c895e8e25685a30bd5280e3088a02adf3061cb7c57a1862a0c4c3e6c7cd02655e7e36084c90de15e4e3a49792af3b0b84132579b880610eabccc15f24b50a0640282809063087cba043cf8f0e20c41e746398c2218e2501c4031405585e13f9616af2f1a2caea57958d1618f2bc9c4030cb148e63969239256941e60af9078af231a6c371549b8e421844a4d54f789ce53dabc7c5c927fd5e361ec863aa96f52dc3a9578baad65a8abc4cfdf2ef15e1e2d08691003a02b41f697029b3b37542b18d9caf0b0bbcb945783863e0d9a381c7330e055e0634d918caee75dcc69f577f8e3a568cba5577d86d20dac00f831f2eb55dee3948cd0aef32ef4bbbc37318b95806b008c81197a15746495601aeee58042b18c70aeef31dc2b08c88aee7158c6934db381965c726d2c4a10bb9366ebb98968803f024400f97569b2336cc6d28d911b355dd68b590bf0bce45bab9cc02d0a065ce26e9d74b06cd36ce6e997751b655d6ebad97509ba736fc6e9855b1b295dd62aa85611b415dce1b889b8aee30244014968aaedf24bcbb6c37312c548d608292349b6736cc2a98dfe817702ec9844d9b9b8e155c6cd4d218e4e1cb43948d20aed715646394e41a572169472057698942128c9f1576786e62edabb2c6090d3219a2bb1c72d0e563122bb0cbbf2ebf0dcc62f575daeba32cc2d28ca4aebb16a42d38c9696532d1c1b98b28aeb7034c14a575997960dcc635430785a203e4183575786d20dac049974aaeab0244049836aaea713c4b875751ae9600ccba7c18f2d155d3606485d6a8630e3c3a3925b06ce05bca18574b863e0c84019538781224e1aba4c201037603d40be57478c2e08ba671c72d0e56338aba2c4b322f95c0eb81847cae87125c22b574185a20a52b9fc2dd0efd496e18c838f0e8e5a441ac51f786ce47dc38e4135826a496c0f9573d8d2218d2b9dc69b2b915ce6390831f0c2e1c72b9bd21b18315cd630486ab29265342b99c5a90ab25664ae457318b3e5af2b97c5a91a995cb61bb8be6ae57138c28c5729a96a4aa2b93c4f10a315c9635086e2ae47196432a9721894e1022b8fc68b28895c7606b81e523fd5bbe34896eeae371a441f48634ae330dc45f7571786ee0dc45f35715830e15d2b55c74106320d9c83896aaae2708ec59e53f5a7ea0372b88c1292df307a40da56e986320e3c1b456d584fe5b4e18c838f06cd506ea0d92a0ada31c843489198a21b1d0c88656cd8d224e2ab65c3711a653a961b88ea4ad7b050429056bbab225882b5ac68d26555ab61bc8b0ea7fb169c9fe56ab86b6577ab54c37f25412cde11e823b166d5a8eb0d8c6cad3b1d2c30e871cad2b08f411d8b40ad2716b42d38dfeab87167cae15691a0e20d9ab47c59d015a0fac23f568b86da0da416d8294ad130ddc5ef568386ee2faab3cc0bb2cd31a349c5565186325552b1cc5ad1bed58c6acf890cac1f1c641b355c584722d72a8ed1950ea1542e345953ca8db1d2438e53eb846e2e7a95fc23916a1372e18c8b1b87160d9a127c0ef049d237eb18923083cf1a2c46f40bb83ce02ec57fcdcb191d02ee34680bb0e3e46640f3962494b31a2c378462f8e3e0c643a0871c861b0ddc606425389da300205dc1e7061a02ec12992bf1a922bfc0f38a5f19c255646a186090e5a35049f5950b17c1094e0f3830d087e18bc2fe92bf1a7a352c69f85a704a62c6c52c8d4284a71a2c390825296371a2c8ec8611215618d425183d908ad18be58d830d09a6079c05d92bf0d1a58941bb8be128da18baa5dc3090ded4afe1b880ba9637079c05d830d16360dc469e8d4b1a9234fc39385a7257e12b42678d270ac647a68f4922aa57f079cb12837717c25644928c3bf1c0d413e18c836e9c0f52ecaa54b1b83ce502c05d4a178ab2571205dc1e718ba02ec0f393eb02cd02ee58d81e70176322c2fec68b142d02ee0f38c93192a1c9c1868b1b09a6181c34685990bfa413c05d8e06a09f1a3439380db01922b0c05d83029637079c649830d190e10fc6448b1b2ab2323430492951176219c44b91790cce321434b92be96370c340f38c871912476421f8c950b4e413c3458b1b11be115c26284a321562964646504f83ce3254649872718ba322c30380bb02cf0dcc5de40bb8d1e059c05d80b1056e08c48cb4a59a09e4944b2a41e783ce4fac52c94fb1d4a079c52c93eb1d330dc4a7d4affa7d63a6252cc30d15fe134c0f3868d0b324fac52c52d1a5a2552aa6fc3c72a9a4b46a8e8886a41313946fa4e998d16583a57fcaff061a1a2c58d960e95ff079c34693eb15fe1c7c8cc8e31a7a638c2747c23d04762cb2718ce3125a12bfe57f830d03ce4fac747920908ae00c41d68e990d860a54a6f93d386e20de49e94a8786f22a1aa6fc68d2332168447c870f29be52e426b92349d33115c0188e9895ff0c340f396510c0e4fac34695592412))))) (q (q (q (ReplayFast.packedGroup 6 0x22c4ae98e40a32b0dcc1bb978921960e3c621872d18d2157cc1b8239168d43461b99820a1972f74865837317ba559a865d56b1799431635d95590de64d4c378486590ca52fa7c2c8731f09426e9e594be85370a6c4538881112e541c14f9822a06b0dccbf34f9186ee31727b7d1950ead390643388970ae2608c403c5a30d2e1e1215ec2bd100d285e396963e888709fc34b8668846b530411a83712f1208d42218a170abe3904b7481870eae22ec433976125724fb2720d763142e157c1b98bc1176e2efc8c185a52f8222ec461812910ce21ec95c85ed0b425be250bc3710abe53ec0c896e92ec6181c1b98bb7177e460c272983e888708d45ee956b2c3508d6c2097892bce157c5ee96d1046a60f4c21855f17725d8c62f8c61142e10fc2d098350d1a1c3c220818723b60d745a382391df111062d28e4124865ff211ac55f033608d418c838f0e8e496ca189691068205ac0b88249060a08fc74790c51f22426c81a90d1219600e41399398847f2ee46348c5f168e1cac11c9836846b157c11a837717c62fb439597c1064a60da11ac55f177225846348c6b2ec6317c63084e50b4a285cc1b87510882110c14f823f046a0a8c45d88c11172219c44b879b10b215c4c1186e90a6e1a7c25a8f6eb0835e24af381912dd2157cc20984386ee2f8c5f68bd10e561394303963eb0830644b748c692ec6317c30384e50ea260fe45d88b1061e4fd2af3cbdd2bcd60f61c787472dd2297c3bf818b30771b042eb58398e56465a9fac19127e960de3a89195a32a541ac1ac68d23315f062af87551176214ca40850f09ce5f028bac889100245d2c19cc2706ee32d2c18d52111494afe11e92bead230c64b4895dea24b0bd48929506b05b1cc427685ad29621dc2ba7c02d2e9d5c5e0568f8aa9835c5ca6052d3812a4b4ac0dc5950322113cc0d4bdd97ba5c5cc16582f86e234fac16cbdd298160ae1888739111d550e2ae9542b04b08e4a83953105355dfe34d876d2522541ab97d2ad06ee5712956d2ad179d5bf62d096b4adeb51f4b889476ac8b5914c1155d3830e5bf25eed6d1242e1684b5a8bdd301e1684b5a9826a92731041b98d8c97bb574c5ee8ea517912f76ae998252e5e169c842949317ba181c34d837112665bd4273982910ce225ca7b8669030e09fcbbf836d176e0c3c39988b0b053229c46886e507361dcab7ac69b0b420dc45de934b2e4e50b40a296f52fe55dfe39f831906b648dc838836cae5f524cbbf97f52ba70dcca49d82517ba1cfcbbf921b2c4e524c5f68bb917c2139c3ad860706b63a3c5e895070e660c4492b5493aba6169c34d837705362294a49918906325eb462156f587ae5bd4ba59492aba70ddc634429b8c0e1b9414d82a32ba6608a88ec37718dd2f7688e81870b425ad4bbf98252e5e2f74c13c3712eb14c2e1b98c2297bb0dcc98597f517ba0dc45df572fae5e603ec078c6aae5f5cbcc148be317ca609c5f65829ae5e60841bb976129f6609e39892b90d362bf2c10c37718c1585e5838c6e97bb1cc495c886d11ae57d4950876d06fa1a6cb558bdca90f521c2f6511da23a5feaa76cd7d06e2332288ed5ab2efe175438f9825223a53b418c874123b65f94c039820a9db56acbbf85d5304a44742d096b52c2e0df41b4830f06e25cbc1bb8bd117c62fbc5f28bed0e6653b2b0bd5ab2efe1754c12911d0b425ad41b89616a617169c9855617b01e3a94b9786070d361dcc46888d3112e608c13f836d061e0ddc5e88be317ca1ccc276888ea23b5544bae85a12d6a609c1be836906d60c3c18f829505a20b74c1489952c2e0dfc88e5829b05231846348c4318d6317ca76c6072f5a13b4a765827aeba1684b5a94fb304e0dccb0b58298e621ccc62456178c0e2f045db8bcb177e1cccb0b95f4b04f181c6308c4318d6317c39992212c2f1a6c27688d1112e22c4b0b9822ae5f169cb97511d98aa1a6c178911cb04b56ac5725659acb2608ac10c37706e26082c11c6070cd160865f18e8f17be2f942ab85ad21ad607e6be837318611e5e3558796b03b5b1434c8cd0b037606cba554e1a9c25a2abbfd5512efd606e09f80ad03715dfead585950e3e5dfc9955817979e51dc5df577f8b2a0644b8e871b0e2a1c649dc9401012a113c234977f027e06e2b8ec59503225dc4a3481fb2e3a605ac0cc191277250042258db30bb9605e2c58469036d60561b88d78b0271574c08c3c72569603e1bb8beeab4b569413e580daa621ba2aa1c4b32a85602e30487370d32602612a8644b00f0f74b9853f58b42601cbb8968b06da0da401182db07264fd2c03c5cd0896162ac02c5d1300710042a658018942175a268c4c109a155869e195610ccd5ffe0188502affb2154a5f57fbada2485aaa2c3712a8934be63c83711a5d5fe6bf997f6a42f485caa28c64afef5a2462d57f586e22f02b13d62718c15fce1b897beafe33a9463457efac6a4fb20b3cfdf02cd5fb675294faafd70dc49f657e986e63082bf3cfdd18b9485e1b99216afcb5a2c1b6802d0062140ca7157e3983a0dcc6af57e198060dcc69e57df8a92152c25285daae7300c4b9c57dd85c255b2bedc6352fb3017412357d781921772a6ac4b329a94f3639593cca4870efc92157d585ea5352be9c2f105de2dbabe8c2f105de2dcabe7cc2306e63592be2c6e5114e5f1445257cd85de) (q (ReplayFast.packedGroup 6 0x9438e860303162f741c8837704a65c641dd8fdf0c465c4410590ca84a7139c12950cb86e22f445f58be306221ce4c15869925ce226445486e330461b9412a924298431e549fa96348f2b1e54384873b0e8660d466a8bcd199e223c66c479598425a8c9fa80bb2e9e5dc42cd871f2d6a5f940c3818b004a2f7438e83910c06432c5e48bbd125e2f2c27383bb1fbe2f1c34c92d10f2a5582865c0bb0e3e5dc4ba793f52fca00945ee83910e3a166cb5a976d21965d623cac3bf087e1e52865c18b01761c7c9fa977107763f7c1b9903b98d2223c6334fdf8176062c26a861d2ea202b47ef85c327ca40ec7c5805b0f293f7e3be922f0d9e4f92752c4e709da371a1ddc8bf07761e52610d3f527d92f768fb877e911f1a6414d402583161c4c2818025117e0ee43ca87a187225cfc1b347958b36135423b81ad014e48bc2e180dc89ab135426180dc847f1c9c2d39776846b15646e040bbaff6530405d8ea5017653ea08ac72726062cc205dc23f2436045411f87a121960c6411a80bb0f2a58d494d85a7111e157c7ef488f86e2496cae2479586ee02ee08a823f0f42432c18c819b0176476c5de40bb822a08fc3d0823521960c3c86887950c0e2b9439385a72ce20dcc6358c5d09ce223ca8f8869077e0f1c05d8c5a8f43486cab3423fb02e432c3038115063208fcb1a83772cba1564b1e423f847e605c865811506321e845e08bbf0ab2487a3d0c23f302e432c08a83190f42434211fc23f302e432c3038115063258d41bb97fd2cb908fe11a98172196181c08a8319061e2f740cd8c212eba5de457296712eb2476c2d0976321a20dcc2738c5f111e1c1ca8f886910be08fac0bc1152ace1c6c0c885950b1a05042cf851f08ca06e2871c7490e3a186e30d90e2a6131a341ee9308af83100c2d196f0ae57155470052ad83220da205dc5a1017530262d688de966b0efcb954115a982432c08a8b350ab2157c95683771826486c6045799a436304a956d0cb166a157c08a8607255a1c9c98183772f32486c59857998ac61564bfe980717ed4ab68658b350ab204549568377243658f2b88c37117d92cd659a8ea502292cd608a90cb2e222cd2bbbc8df0ea95c46303872726065a461b8837716592cd6956921b022a2cd4865860706ee597457296e9030e4f34b1e565dac7a13b450b837117a158f61b88be2ac3f327c90d8c8ea95b1a6c14d544d89ce237e45d88b910ce462446f8570a13709fc44b9822919b181cb0f4115a19604542ac855f119a2efc90d8bbc919b432c08a88cd24361564bb048cda19604543cac55f2eed0456a7d811524362cd486592ad0e4e169c3ca8373177a1f841be8369030e426a3f0c72711991e562d3967118d61684a26844198ba139c440885310ce5534286823faf32316a08acb352196110408a96e9047e061c9e68bbe822b0ca4303856b2eba2b9439397612c7a13b40cd982d2542061c46888d32d1622c442e820b022a14dc3ca87e1295908fe1b9823e88832cd486584410f42487ab1ec37d06d2506e0c393cca43f167c5df8bb70b4a460c9e688c3030e21ec90f85ec8f431c8cbb1837318be1694c1a8c6b247e601c62d4441966a15ac865819b046a4ab4bbc975d2c7a59c4bac85a10d1a476c21f976306e6317c22087a1030e506a7c2cf850c5551ee16080f3101150fe6018bd91822139450b4daf9b5e4a82610c5592c16321259acb3530325fbc0c893ff0b2a0da4b4585cb0b8e0e2c011943e966b432ca3d97c10e4e5974b4897111842181c59a565daf8251ecb1a90cb03220da41be83772cba5ff62ac855f1801597639383712cba2f8abe0d83f28f52cd69818b34ae230ddca3dd7c128f55bd6a4e969d2ea154aea9588b8a8f75ff49f68769219606442ca836906fa5bd45df8bbd0ab251ecb889816adeb06441b4837d0b2a0dccbb096f518b96066c128769307a6064bd59634b03360f4c128769303258d2c1ed8250ed260f49f697ab83225eac9ff583db04a1da49f6981983221654c0c836928d21c346d981d70b1606dc2348766b04b4ab4c1e9841304a58d2c20d83d307f4ab4b489634b07b4ab4bfe93ed304b44440c8978f2f555ff695697c1ad224fb26b3cd6719615a460c89690af57172ca34569186d21c8c279911130321de4a7053cd8ab24f32b29c72b0e5a3402ae2cbe117aa594cafa52ada19608d4b488c3d0abe57149568f6eab8b157c1bb95c51edd5e661df80baad2308d4b0d40bb8d1a133c05d84750b4658fe21f856eac37352c1b98c0eabcf0c44399888eaba7100c21955678b2a064411a871b06326064a00858d2622172c9e5d7ab01a6606a9ccc4cf254f1a3423f52198d366092720c5a729ee4a9c9104235846a5b4490c96d1046a0dcc720519586e2313a720c37718c908d6a6082352f1e066cbc490cb232a4e64720524381e60be2720c7451c820dc42af979924b539062af8bc11792139c7209243176d3906303872d230622ec458830f06d20d9c0c3827f1c814e662af838f23b60dc492dcbed17ca2f4430384e7142d476e2af8bc1179224c44968bb709ce181c39691831176214c45892b50a1e0c4c18a83c507961f328cad789219608d48ca837306ee5e3c2af982109ce1d1463491db24875ba4b69818704fe3904b4251db98d25e3c2af982109ce1d14621872d0c0e1d44c1b88bb053e) (ReplayFast.packedGroup 6 0xdc45ef462386e25a2208ac115004a24d405d859b0c4614841df875711762204aa58631267e5c4a311c141004906ae311818b0356538c58d8bdc92731c9c3958e10926b04540128939126a5fb405d859b0c0e0504a168521077e556cb37493592f624d249cd7ed022a009405d859b12723dbc4b489352c0e22ec440954b077e5af249ad7710176476c4a4839112693dbe2cd83dd099a208c29084f50b3618042fc81b1239211da61ec27f18793a660c8858c822b0454bc549398176064488883692d160db48fc89470b6e11ce01194a6822b009405d859b1282554405d859b265624e4012872308e60454a8697270356130e2368600822b02ec012859b26561c8c49c8473022a06440c585df098618040d58db3a8c2470a61ec43f0cd930e606380c507313086bb896f488e702ec2cd94691b6607f42394a178e4660d249cc0bb0b36009439187671272252438d851b0a324f241eb846d2efa06ac30049498176166cbb891db06ce043c14782dd0efe1c4c28c93c907ae5d6a087c10f126904562cd8115035617ea49cc0bb0b36009449c89418e364f8249cc393072202ec2cd9771126a008cb4589410356470c290871307ba24e24a0c5fb0c021de426689398eb227da49ac59b125b13542ddc5f90c02170c9f24441875610320f8c6070ccd0456290846d0bf1043e0118294804b5fb4bc4810f06320c3c01281f108820dc4303837317822edc27381148883043c38d8441017507c6bc4810f06320c3c38d8025017607c4220cc390b7507c64a0982109ce0ddc3038c43022b1cb4828410fafda07c40878025022a110449680bb09725fd42cd84d315ca1c9c3aa868d09ce22ec46f88530b464ad4b3c97c6925b0dcc220c10f022a12e405d859b08822f9427382032a46537c5ef4441804a043c0f884b9304202ec2cd8ae50e4e1d541bb84411175045630381f1004a5f9c1b98c0f022a2ef23e6c2d5073107c60878025125a07c4bf6421186e2314a0f8c7cd23b64fd4bb880bb0c0e24e44a484e706e6084450b965d126a07c2108c2110175252630380bb06e62f044a481f1287d24e63e693f51272250692d8bb89273476c9fa977101760ddc108d76f042124b691193f5021e00948ed97710176181c81a8c0312822ef40f889388f9b476c05d97710b361d1c4bd8a5f1fbe080c8684211b06a1a343848fdf219507c62df87450775043e8c09147021e00940f88e9906e60dc4108429ba922608a108cbcf2cc60e6c51b41f1a1365f9c27397f102ce2ee45f98727245660dc19294ee82cf52b488e410fa302451c012829b02ce3a64bb880bb06e2066c1b98607125a24c45e084e725a230f41e583c503e22efc3958751306e22ec42988b10a1e084408787cc927325048ed8253142e30845ea429b804a451c7b797f123b60a6c5dc89391842496a14dc0bb2ee2166c14d83770d2e318481d896309ce1d0caab94df0efe170c62d839127ca548a7b7cc5d1a8a2f8411e8f6ea28f00940c893f506d20df48a39181b04e603a8a3d181228e3a628c0d7f1228f598c572509b9ad2358c6b2869b248e48ac1be88bb21360d9a71fc4e709ca353251bc69b296a48aa239c473036d00960128a372f1511ce2cd876708e648ba6e1c20329f116ee18c871b0176166c0c894010b1a16ec04a93ca987b537c5dd4c398b725002612c8d327ed304e34c967488d31c6c0c8858d08d253c25f6cd4b17af0dc464a41f18b3616fc8ed81f11be50096012920f2f15086644096f2804b009410c978a928f062c6d944b98d1a02ec0c884b900465a2a25cc59b032212e41b4836d23f216dc2dd94a6911f166ca3a85df0f2f130c300446786ee31ca10cc21908ce02ec2cd96b524461d64392873d0e822f5c61e879718722fb45fd8c1318660f1c2d686a1289660a23cbc4e70f2e223c1e381870a1a0da41b9885106fa5a1ca90488f89ce1e5c1e3850d06e62144be18d548f2f0dcc69944678176166cb5a8219128e119c3ac87250e7a1d04a498bd7111e30543cb8e3e911f139ca6f888e97af139c2b5859b099a59aca9185a303b251a42ef8187035a12842b884772a4e21a2447c3731a69119e4a384e70ad602ec2cd96b529be1d64392873d0e821b4c612869b1c7e223c5f18bf717ae59aca91837f03b2451c23385de911f223c1b98d52984b166c6128bff0406548a612c88f06e636124a3c0bb0b365ad48c089470e4a1cf4612869b1c7e30044478dc29c7f16b418b876d030e234484d836c984b303c4478dde928f15ac38f97e5030e586c34d83170536300218bc7310b5a13b4a58876c843302ec2cd96b523ee38fc19496ab06fa0e2c1c6921f24325fa43038373128e252c6128c1118461a6c39884e50ede2344429889711621434287982306e20f2c1e2810f04320c5c3c74e3f8176166cb5a932b2e3a48641b880bb0b365ad471f92199ad235946b18be524322dca8fbc0bb0b364cac8fb96ab07160e34bf0921faee202ec0c8968b23f2008c06e844b0b6e57c28fbd71d2fc1476e1c9818b06d143469e38600a197134c1dd85c301ba029caaf4fdf87221b0c3bf4c2181765dc42cd96d3071e50c4ab782dd17bb13543004795840618021ddc59b27d21df2012c795004a1cecab541f1872207c41b340258f2a3084ab58377004a0dc449c40258176166cb5a871f2f625dc4ba793f52fca))) (q (ReplayFast.packedGroup 6 0xf8c50a8980aeb3157c95257518b4e5132ba7c74500de01ac2a7c4f90b92153ab9fc6e5296752cc3a954d98b22161a9c8c03b29b24e42b9bc31913bd5c76440889729065c66c1182312e2709fc15957118d6a5082b7ad22b289222ea6f0c60511a2234c46a888111061e6c6f05539a7b60a34b0742bd8d421ca4a9c86090cd25c94b94848d0c8a084c15e53db8d124f6a15ec0f305795bce34596bf87c654f251fc5231402282c2a88a3ead2f1a34b4b564d8c9e4472a93c6832a4d2fee0588bfa9d33165474c53e18b3e4f82984c59d261154fe34a964ca8571a44a15506f83ca41ba7cbc0e51f2d519e343953ea753038c9d44e1b8d26386a7b9c59128cd341e2cb8d0680e7018c039479180c61e42004c063001111e601f8f7288ef11e43b28476ad7b07049e556b3884600f403a4f5f81123d7ab55c04f244d5a8e08a80baad2722043184ced8e861b443bf4211842233b2b45c68b218a4902b44c105253d4f9e36093e6ad0f0b5ca65567583da17b2967d2cf0de159c62d39220acdf031c06486d8acbb035c06c86d8ac93023c04a847cac7b024404a858cac6b3e6c7e0561b82c2152c92d8548ac0f05841aa52239856488a9acc33f0e39007e0488093019603349ac801eabf318541ed86348c9b193438e55c58e96196270dc617048618da6fad6931bea386aadbc5a12e3d312e1b88c4aab6b00cc0c797569edf0c647b755898e9a5f2aab5c1d728d1215642a96beaacf1ae4a4986f4aac31ae433d488f911e15542b08d28a1ff433c7fd82a121fd557e041817caab70504a28555387b613d428f55278d6619eaa90c7492d6553ee048809306d945568aa913ea7d302549f454f18bb64134a77c1e506d1538661594aca96b126c2ee54b1818203341815155a2a21dac8aa54ad89f2554a989d3130b1550fe06d943ea9270b4416b867aa9230dc4bb351498c2618dc9fa9148a4c7035c931543f81920c0aa1ec0432bf1088638c82212fb54eee01693baa8633efc87a8273222d4fd602e8634a7d30eb401953cb821605329e4cd37276f0dc4640533fab460cda973c15f1ede50f4969c2df04cd4b466d2858ca5370b8c36e525b894a102a904c35906b93a9685f8fc12232420c3fc90f69b9b3a949048dcc831b06342c452438e9630ac38e4b6d96da0dc45a45237990634e61b88d38a45f0a5c5725165a2ca56dc8b652238e9a5aca90fcbf90abe2fd28a4c6130cfe4b2431b4c2b863645225fecbfd18561574606521986ba47e60ab817ca3ef031c06486dca3c745c48a2876b22dd452618e8032a28f3df42998fb6a2530dc4652511d85c2099a6fac5a91be937ae67686ab19d52c9e5938c689483143495a84e51bd528d65208a350b4a289a88dca0d0aa2289a888c35d226943467d2910b04e64392865c74d09fa0c7438e509ba23645241ce90c09c23167c8bf8033027a146a6dec5a3126936766de8e111b3941466f4903b86e2580281ac15b02f93dbe3a692369c7302c4a8d4de99bd234dc6a4855d1ae137a6bb985610abe34b26decdbd1bd215747224e118ac2157c6da4dc385ea2d426b4c81f11a530862cd932a9833046c08e871c980307642ee4ad384022b4a5fdc5a127412fde12a91e297bb0fd48944bd59742095471c4b8d8e4204525bdc56119292d7e3a992a92ef52c6e1b88b5e92930dc45bd493986e234aa49ad6492b9123361b88d3a8f2b1ddc38e44b99ad20dc465944698e421a248cc41ab8e4256220b3c689022b166c3b3410f8176166c08784d30f29043ebf68025022a059c0d580bb1636043c2cd846909722f743938bd483571c8c18c97710176166ca8684f10e9a55540a2851929c256a461083d7035512e625c83771942156c63f44b986ee52b449a429b853651ba0b3d7ed022a043c30384b902ce23345e58c410e4e4c0c59f48cd821e181c49c88cd15c924e65f98bb90e4e4c0c59648cd8d365ca4261c39b2319059e087816706e60ddc635416786e6059a25cc11509725e2c3a695b489735fb40128115021e02ec23484b9128e133410185ff0b46130c2aa8c192bc63052261cc0b2bc6303a25cc4b90aaa0ddc65294ad194112e625c8939119a2e3225cc607295a32546e4823d307111cebfa8be488d35e2caa8811483fb11cc8df410f86325dc405d96d3071e55bc8ed82dd021d045605d859b022a1a3426998350c0217e438781fd097211a4a3481ad08f611ce9db8449239111a605d98350e1e12e40fe82050e12134c3468fdf0b864b4c23981ad237d045601280bb08d2130c08a8b1b12922f745fb8bfb0ab65e625fbc7270b362f525eecbff0ab65cda5eac14124a2148249acc830ab6486c652411588d2009426180bb12925fb4101811515ca2f54b8c85612bc6168c2ff84cd12692f565dc8bcb176e0dfcbc04115981e04545f08bdd17a92526234802512925fb25eec37f231925262618ae5295a0ddcbac44c38176166c4a487230ece166c0a08203098614824a4c0bb0b36370c2cd82032a46119e4a389490ac21554233494986e6223a4a3c9470ac215545fb49479802156c5fa488f9a4e156c69d446988d25e2a22ec45d0ecd11a64a4920f017611a4a3a8203128e223a234c0bb0b364cac234971c963751ac7b74949ab565e2a239c3692d1611cc1b649418e92195208acc0f0d36302a012c0250176166c4a08114926b) (q (ReplayFast.packedGroup 6 0x114c9dc50618b1e16e42c44ded85c209aa2dbc5b71bda161a821c15f03050bee07582fb00ed402e2d285ec9ef709841234daf8ab236ba561c331066a07340a64a5d8d360864a834a4f95861adc33c4a47890e0744a3d4a3f910a235251ac4fd0a9528ceb2192912905222e3278438857b1a6c39386092552463449a9785117623040e88897110a1e6c3218067057920260798487101121ce303887311165c643154667adee199a513c05d27d128362aa96f4941701acbab811f00652806320912a800b0afc00245139102214c31883250a251e663998799244127e69d784990a8927de1488285017527ce0e98091020a49f2009c84100251efe03087be9227024c04782b1122526ce0e7852b279526be2489574933f040403481e525e925f604982d901b925de24583a907ed25a6212936e92c717940e295fa92bb047c48b47c980721f22493d07d2756227a485c6772299241e309867a91d71ad437948e58d6a19ea46dc0eb00ed21d613893908fb749844ae45ef8c324f6a10ac7db01aa03442ee89d100de01b403588e50bde1c9c43a922b11724624ad385a92542457c87a908120925dcc16585312eda042c0e6814b042a4cba43ac5ef13a21564ad345ef93a223943ed80d501a21774035806910ea236c2d48551210a282c4fb817d28a207a451988eb06fa241c2f7887710ce4ae40c383dd12fa1472483c9990aa2282c037806b00d2005401184ad086a0f8c5238927049608ec869852d20c123ae03780692542235c43d91b9095a10ea46dc92b11b521d647287db01aa03442ee892b10ea236e3ac8a2490eb2744037806d00d601a402f85a90e6242147bd915f21ea420482488db007214c4085817d03d223ac5059451146617b443b887510ce462410a917925724a841d4932d257523ae29887310b5217b443b887510a6462410a91df25420e94996939691cb1f6c495806b00d205f40f488e50eb22972472c01113f2289c4e8806f00d2156441e88bb1186214c43d85ed146a5144a0d8a0c8fb71f6c4cf890b0fb6289c09489d100d601a40108015223628340a3948110ae214c461887711ca060c0f489b30bd9239651380d501a21774069883d14ba42141ad8a3507325004413c19112f91f6e09480d501a217744e8806d00d6008400a80230fb6051c0cd95a70b523dec8428a3f21ea42048998175002242f407488272ee60b2c7d89283222e435c1238297055a22b480548278b521f84a3b8a0a8fb71f6c41389708fb723ac51a80d501a2177447287db210a410a3edc8e506f21cc44e8855900da43d4035908100de457c298952b01a200840a08199212e071c088926f0fa21f6c0c448e5a10a27444cc8559120e0504472490793a2066c48348eb93a2035406885dd09e625dc842896911d626642ac93e111ca241e8da970712c523ae84284f312562744475837927c2241a475c73100de01b4035855922be43d484085312a560de403684f300d64f8447583192ee20d624b4c4f312d125de27980d501a217744e885a912d3563c4b8492b92561cfc39d9085146a1c4cad0940100d601a48da817d13a224ac39d873f210a1c4c0108015028e004441189f2925723bc4e8892b12ee157c389896b12d2486c4df496ba7c228024b4c9d1125625dc2af874906e2261c4b589692e6125de50d897706ea241a4bbc92b0e2a1c4c06a80d1149e25dc4d78a250bb61d34bd54a4f92561c4c3a28a2512ef4f8451f492b92ee286c4959085149b0dc44cc49818e2a1c4c0c893cf280124ae4bb8a1b13a2034c06885a3125626bc39d87410e7e0e644c08a2706fe45124d7c337144924ae495897713a2148cbad87470e862934389835d135e27442d28a330b4601bc52794012b9a46d48514a4f80da01ac29995d720cd26ce037806b224e14cc839492b93a216a439d87410e7a26cc2d48a4f00da01ac875892a943727444f590850e761cfc4f785a9138925de4bb8a1b0b461c4cb2a85a313a201bc03589cb0b4a5a7e2a689c492ef0dc44bb541ba3be41ac2f849779436168c4e887132836267c3a289710b4a25dcb2ad40111dd506e2d189d100de01ac2d4854d12e1286e4e887250e2203540688755117622e443391891436148cb4f874b0e8e1774a0d89dd13de5954b7689f513c2279c34b86830cf210fc8bc84531395506e3a383710e4a1d54461887b2cea1c54389899f11ca1f841be940106d2506c4bb577b83d205f2b4fc9d10e4a1d54461887b2ef659d450d88bb10a61c4cbbe88e52d3e4f844b5569f8e9e01ac03494812d3e17b2bbec3712ef7286c4e887250e265dec4df93e111dd5dee3a787551176214c035806929025d64b4fc1292d3d286e38a80d501a201bc0358a1b2b4e1d142a685db2f5623bab4fc1e92d3d286e06a80d10e9a1d1cbbd85dd14355dee3a68747144d5de621f8678943701bc03690f522be5db450d874b13525dcc3f0490b8282242abbbc6970cad5dce036806b21ea0cb4840577186fa1f82089c1130216143a485c3791215563ea00958e904f0504ac74387904e0e1abb7c4e50a695db632089f4aa571f84196952b107941ae1df84ad086928d64e88a350b52169c508492ba0d624aa875c06f00da16a4299852b149e24ac12a90ea93e727cc2d489f8a0870504821576787c656eabadca5d0b5228924c0c9a90b5226ca4b4c3bf12d2) (ReplayFast.packedGroup 6 0x80cb5e42918e3e0a444bec35d1e690a4656880450406609410381ff0e121c34c1e85490b7e16d4384870d0a92168c387871f0e460a4462e8c6d18de3184283983e85231c7c7ab87090e1a15242d1854b094a1c3c39182910a1632547d1837d06b225f41b342918e121c342a485a30a961294390870f0e4628544b78c8b192a03743938fa31c0e0df4647829106cd2856384870d0a92168c2a587210a0e1584c20840306ea2c9450a8a9eb0831c3c6418c75307f237c954583d808a080c9f5cc5f06ea2a62568c04513fb05bc79a404582521c7c022818502fa27f42858ad127d60d743b186010e421c2c38f815f0682326c651856118e65f2c50a95c519394fae56889fd025201140be871f27d6057cc13d60b19315df65a88cb504722f0a9f5c129008a0614613c71f06b92b460948045030a1c7c568835c966f2cdc9f58c2695a304a4022817d02be2b44b5ec3712ef92b46094804502fa057c4fe871f15a2475e2af83711ab12b46094804502fa057c4fe850b15a137068eb8b9295a31d8c0dd98270c0211bc79f49fd825201140be81850e3e27f4568835d0e46057c4664ad18e4632140af8c4693fb04a402281850e3e0fee194835c826f03a403a40458ec61c2438680450a163bdc79a8f3f02e2468c76b86011e9e5af40e085e90fa61f9c88d819b026e27f4216854a826f1c7c3919601026258cc585856115a1011677b8045026e0fec23cc1711e690fee6f985e907f61c24386854b1b8254947518ed701c6042c23c4dc1885e3d3a1fdc7210e462e146e0823b190904de77b8f050e121c3443084131e6a05c476b810b2d7a1f443ec881124b2210442785650bd23d3c8d1842f1e7e3d1c2a583a5026e0fea430c721009e092c10f82490ec2549499082b4826b20dc43040458ec6178430080451dee0404c1e87c12a4a020c77c8e91006a05c407181a7026a3b22022c5e1008a3bdcc1e95251e6a3a8c0b880e3034e04d476b583d8826159479a886102e21f3cb5e8ed6afcb08e45de4df38e421c8c6e78b8704763222102d7e503aa08146f95257a4ae18a26f9c7631be60372c1ccf3f00ba5fc2c16c20d1b2b0afc12c4ad19b2a04c4568582b81520ae27a6d6051de217942f48f4caf9710ac79f4b138e421c7cbe58b12b0533264c13c3711a9d5ace07696b2b04b5f0c47b45c18ec607fc2e085fab0431d8c2de84cb0bf1558638587612ac160660f285fab02f17449be49f983aa5f0c384870d13f20372c07c4df2f09603638f87232c021c845fe823d1b6f37646db8e32aff71584bfd4d979b5a36dc6cb53118ec61c8438587230ec2024c00b802b011e0254988867f07e25c0ac04c7610de24b1cbe187090e1a471406e97fd894e1512bfdc5631b9d5fd602891acafe31c8439191acafd303643b0849b23890756384870d03b207542a44df38b7a37cabf2d7c30ec617ec30085c109b55f8621786f0afb71c24386815d0a9207640be479986220dfc3cc57cb8e421c8c56f855f16055f1e38794faaf871c24386806b00de152aa1ac7630ec250d2bd8d5cd0de150d626c92ef286a50cab44c42f2a494bae3b192ea9b8f0b541b343d18d7e5a2209bc71f0e46142c02383a507a204dc6e38b852f3318143949302af0b081c3004dbfac7a175a4fec72315da32640988dbe91ef1c8c4fe88f7026225c2bbec7231a76317c0988ab89e8b14b42958f44aee71d2c1ac57718c3219eabb6c7373011506e3458a5928361bcabadcded2b5e1bcab8cd0e520ea0cb489054b78c121a64a5b57078c321b1433d56f7814a0ae29c1c2e510e515fe391938287730ee42bf8456adeb306401943438e3a197491e8342ad0f1b14329434385be0d0c13256558d2618daaebc59d07d21462911d223006557362549686ab431b149f15597b01a18c2ac7c4532be155d63a285d30f0153be0ef94eeaa571d0c3628654aa4f549cacb8f92aa4f549c13982712199549e863827521bd2cc659882f51815543610e93b4a96713c4a3dc74d02be152a7aec7231eb9506e9f193532415504e2d395c8a79f1cac2d291ea826b042c0e08134a79713c4a0852398abe48e29cbd54d0ac254729c8d50d0b2e4cb602d8518a403477c2729200a5bf504c1b652b98d120a341b583670e32048c48b867ea11312a495c4fd78c32549a406d32d21123f5a3f9c7f30fea1fbc40692dea6df1a4431e53398b3e147a998c6a10e5e47b2997c6b327494cb60d38fd6a117038403b47c5838603c43e2502f8da61b5c25487809fcf12642074fe58b3a14827eccfd9034606747f34fd99fb2069c8454fcb9fca3f2a811c01d01053f367e69023033e40ba810d01f033e40a27f2d02b033e40827ebcfe5033a3f5a97ac4170a162b2a844c1a321112d065d28b5b047a2d025edc2370472331a524d4b30dd126764ce8c4f046e2f6a4cec23b04722eda4abca4912ae08f44ce507d81c6069c83e933903f14aee01d8074a5730b8c36c4097806e025a088c111029949f62cb93888f770b2c3dd5261885643821fcc3a909160fe28dcc03700e920ce41987b8a36b013c125824722671a4c31a511b81e24cc216cc22505b2099288bc0ff05a60c2a875c49f07661042869c107085e020a85ec6a12c86428e17a88aaa12f0b5c96d91a6a10b125424485ea920f1a14483508180c6019419a5073866a2b0c031932ca0cf)))) (q (q (ReplayFast.packedGroup 6 0x3a8c14b88b781c253d243ac053028d1eb6154870f035a0db225fc05b028d0ff61568f0487533a9c9d48e8c82ab1c84180868f24f24b8c04794fe829f1c84acf8f0502aa0ea40ba83fd005e0064390872310ea0fc4267814f01da03a4778414f8e461c8443a8019005e0fc4267876302aa1c7c1d481752866104c1ae8329022e0ff408486df116e4aec6e087a30f5a1f3c41a814f1d8e3b442f484be90eb0ff41d4815502ea21d479f871f07520d7419481550232045c1fe88cb116f1c7c1d4835d0652055408c811707fa3b7caec8ed3116e4aea465c42525761e8c3e78ed724de3b821d4c155022e0ff418087212b3e3be401d88cb0042009c93c83a900e2060a1d4c4810dbe04e41048f310bc2132c1d48f2e919703640aa811702323b74390959f1df20ff40388021004e00b417f88cb299e060a465cecd0e121c3c1a98f2904ca3c24138820d270122b6aec807490eb03a477b415582aa3d4a05ec329017a02dc0e692831e6e0cec78841578e3e580a0aac3fd00e2008401387090e1a0554bed8159119a49e20aac3fd00e20084013830105fe1b7c0ab843101ba1c3c3868155024e074c0be44318e3e1c8c26484cb1b21055e390959f0042009c3b182970862178430085f929961294250848102ae05bc43a8ead1d7a00ec1d44875807201141d48f410a5a3b421d4c0ed084e12f4465807482af01c4390959f021200b40c08157023e099476e8f2f1df23cac7968f09011203b421383a910e910c6038871f0e46364420984310e42567c387870d115a049c0b78ef924323ad2456d609033606b44568e8b1d2248666e0804488631c84acf871f0862370490c8ef89e8b10c46e08df39d9214b477e4dc18e3e1c8c6e08df30aa215646494df39b821c7cc388df29b831c8438f8dc11be61554719823b17413706390871f0e4615442ac850688631c8402296bd1d5a3af475585e91b810ff618080191d0e020c010802705fe1a3c21886f11e8a1af406e815507f93b5629685291da90ff60de863f082604247a7897d1dae0ca40a587d9108261e43278f47090a0ff42968f52b0f31c24387870d2ee60d540ee8177024d3d1634782ff06023a1c21886f10042009c01687090e1e099c4be815706b20d5476b935102ee3d547618f531e8714ac022478f9d9e3d0c75d8f45008910c600c80830e420084013802d0e161c2439186ed085e10c4264865301ba099c0de81551e7e1c84acf81091e0a1c2c3848653009225f47ac8ed71e8e3c54194806302960e941068641239e26243c74c7986e231e2c3ac71f06ba39dac38c55519795766aec8f4f30ea3cfcc3891a330f161eea7394e5056d61e674398779e8e107c7a95871b0e261d4aec841305fe0a5c79f8f4f1d0e25f4bf8986d0dda018422c8017006a3a8c7ac8f491136038424781bd115e0e341678f38b0eb61d42128f52b0eb3a1cc3898739e8e105c7a9497d8e3e25f29d5d3ab02a161c6aec84130602020c026801d1e9e3b0c999852330d701147a955d9abb210847a955d988265764a92986b30df3cfcc36c0572fe161ae2568290abb31a3c25686f108261d8c38783011e7e61ac23d82b70cee576425192e329de59e2c35c7630e421c8c02e847b30d30eb41f84baf975e002400783f6b0cf433c87282711f4961961b681dd06cd618e0ff85fab0c308c47ce585f8bb64c4c06e585d968e3a3c5bb585b8d06524c35c86f2b0b353bc2ee585781fe61560288082b0871aecc21585389e251b2c28c59b040650caa8ac68f2a29613e06680c1011e024c18582b4b09b0254049933cb09746d421e584989ca155428758458d2261227e6c4cf308917de2fb8fccb09316741f49648ae4f0f8cb9358478b2e50da9aac08f01264d52c22c095011e0f7c23b58438e42542c34586f10de611ac9b054078d1a501a989c0cf019602540489312b0831a249a64681812a024c340583f8e2a1c64329534f89b210ea7f4d34f0cf93f2e7f48fca86130c24378583d812602441c7904ea6af024c0489356b0731c64a7d56878e861864b43540d8d22503240cc819064d41162ce83e9208a50aac14ca932bba2992a8ed51d2a95609e15482d506da077406e564b8d2a4662a2ec47f08f60efc21f945ca8bf0504a455311a5c20a246e952e18066065cbab52bd812602549a051d78d260fbcb254ad18c2e090ca154a258e42517a4b5c7630c010a4674382911e9d23de2519328912b4af444a43d1883a108c1e848cd8a9212942a543d1b0723d1a148c41d1e8d075610e964c808b07540228f3483ab0a4438f870d2f8623dc4b58a24808b4c445688291008a04a4384870d07a223340ea854b08024b82466c2910e465af446682912d7a1c7c8eb829130515af638f8723304e3212791c4010a950fee07680eb1e450f46022817907a22b4438f8e871dae3c9c01c810b01d60fea988c2910e461c7c82852e18ec64454081938724110fee03a87a30f9e0fec0a752098e121c3c38f94cf25c248221e8cad10522011438587090e3e1c8c3b0870d082600446c881d50a9615242528f3502f23a1c21384251e9e3cfc082931109c217641e886f3142b4b8432a49fd8216053a148c04513fa011410182910e465892283cdd904762e3a148ca150e121c342a485b50b4616fc14880450406141c098870f0e3e0dc47ab96c9307e2aea50ac291008a) (q (ReplayFast.packedGroup 6 0x39ce1d5840881db00f421180ec9cd70b6492482b69be748f4133425d820209726b9c4850382106c2968d7300162eba6b9c41b038214b40044b9f890a105496c4b138c2618ea4cfc6890571227e083889e9247192c328871c8c9b192432648cb8e96098432a48ad84e6236a44fc2d7253d002600483f690eb10549a4484fa4be01ea426c1df2aed212631f94e6901b01b41a3871d117e04848bf85028fef0b8425386d684bb10bc811919e82a709743fb8152900b1b8442447dd80d203fc06e425ba4ba096a12bc25724ba01ea3dbc8bf293d1e4e064808281db03b403b4569909e15a23c8d57b01051e3e8cd8082877312841dc44cb8d1a1bca25ec58323b110c606e93e726fa126c37a43fd9ad6157c6a043a9901a3f221aad2bf173d0b1e11c8bdb046e32a46648cb52d1a322a0c6d1831a39055e302864682ab352c6b9855f1b1d053e5f08be70abe2fc203cc5950319012e2d08474800301e4000804b1cde053c0ba816f1cd63a0c73680450a5a14ac73e8e8500de05520a7c0791cee012e02581570e3e012c1ae80011dd605b4766814f1d6a01a4022852d0a563cac799815583b20552025c14f00d20004384870f058e05e40b88eab1de63b1c02580450a5a14ac1ac8eef1dea07940aa42c79e62053c75a80011dd601a4022816d00023bac384870f1d9a0d4c296852b03ae3cac7998155894a0552107cf011d923bf44668eac829f00040bb81731dd50006000807f865225f2000cf35000201e4743400182ee3b0c0bb871f00020d7419d834103d20a5c0258ed30f223cdc44f82a9055a1f4478d8f012512083cafb404b82ee1c7c1ae83410ec61c2c384868f008a148c02586ed00fe194ca72987b2a4a50cc90c8df280ff467400e90d280971d8c38f87230c02364403f814b1e8a1bc4253804a82971c84980404bac9a193c0188410800301e4384870f0e3e1a3c14b80011ce63c44784835d02ee05c41ac8eaf1d9601149d6852d0a563a4c7878f132a4a41bcbf040018002012c035807930ea056c0aa848102be07a438f8723052e1b7c741814b1b2210c42098e8101e217a425e8e77109605ac3d88e6b2752486473482ad1ce1012e000816902e23ad40f4800102d2052c0b8807905fe012c798414b80d61d8c30085fb0996078c0aa404b83d21d8c172829724323be495782a703763a5c78c80e3034e4ea401f87b716261ecc3fa924f2b4a541a000c7dd0296012c0a782970dbe0d54163800107fa0ea474d8ecf275a3aea1d4c0f10f5a213442587d30f620ea40e0852d02a100063918177009a051c0cd8e971d9a3cac79781c10bd200049cd43558e121c3c0ab879102ee0d52163c7dd23461bb4384814b0e1a152c034804b0e1e0bfc218815501960b1c4be8359133e07743c78ed50f2601140718e8a8f273b540228ec51d723b0475482cd0f250b1e384870f02ee0b1a3eec14b009601e436f8e6d1cfa39a40e080e31d0614b40a887d9108220d43d68e810dda5764a6b8e888f5b12142f4841b0979052e03c8e870e1e1c2438f804b02960d741ac870b060205dc3d686ed093210bc32a8083003a102a3d6c2970f2207a43b181bb0e3e1c8c30083fd0bd21eb47468ea7034e011456e855516151eb60f487630c023b0c037872106021a3c14b9219275a0114748852b29fa3a840f291c48f233a7c76993ad1d7d0ff674e8ebd275a3b420a5c0790ec61c2438783010d1e0a5c1aa98751d2e3b349d68eb5009a020c21780bd885a11fa025c0bd0e1e1c2c15682a9045e01e4347804b0de25a24743404b8d1e01e40a786ed1d0e01bc0478763009654942168033076611d205ec2a900f2052c37683fd1d0e3c7476b8f4f1e8e05dc04582c5038203c424280bd1d850ff6384870f058f0d544be414b80f21a3c3788e87099e549205ec10b0f2101e603c80e91e6a1c7c1ae814b067a0cec19488cb05520ff40a795d925761e8c3e7926d017a09c49278f1c817b1c8c765889f24de3abc76d81af10e901e679a871f06ba052c19d80bd0652232c15483fd00763b9c7728271249e49b43d180788297232c1548f1d119601c438f8f35017a0ff4154835d0f5a0b1c0be8723029e21d40d78329052e083c0a580e90fb9052e7768ec702963b623eec7dd1e71052e0a5926e8fbb0ff4107803b052e57dc40287a711590b1e194816b06823aac7588eb71d5e03a416392828f5b02f438f8f3506ba0ca446582a907fa01c43b1812902fa40d4035834102be05543d69219086218023d6cef31e363c4407482c5250502f638f8f3506ba232c154808f07fa053c3878301052e05d40b780bd03fe080c3d687dd06d9218e2e1937c8fbb1d8c38787230e1a06641b385b7067648240378863304a09c47658f0f0a5a3c423d6c7630e1e1c3475f8eb11d4e1eb4754819906ce16dc19d92091d5e01bcbe182711d7614b449147ad841e0ca493787d10fae4a2492995f7222902f679a871f02de05d41ae832911960aa41fe8297017a3afc7588ea71b82083c3d6819b035a1f7475451159d6e0cec9c28eae8f5b44540de81d702a23adc0a5c7d1251257da05ecf350e3e05bc1ae832911960aa41fe829724323c6c769820f021602f40a587d125121eb488a81d72bee3cda9c0c1b110e901e6aec8078919757644654edf916e3a8a76ecb7706e22d4a466c52d00890ff6aec83fd1197) (ReplayFast.packedGroup 6 0x32e441e89f511861a5c43d8fd3242a17aa120c3b11972327c9078cd504821abe2af87ee8483090436f8c9f18d20ec465c8cd71316263c91589f50fc2230c167837d132a21ec2f685eb210a0c643e2907910560d9c42486ae90730c641b382a3a9ce41e2120cc9f0482330c9078cd519a6335c1d88cb9131a26441518ccb0d4227d42b1855f18fa323ca1d84f107c604ec0a193fb23c90a8e9078cd50e9220e4308957d0546194a41cccd3076232e420193c085470b847334241993e334c1208ccb16ae0a8c3f7cc8f0f4f486cb10422f84c208ba151c625076226344c882a32cba42242548e67253a453416b8e650d2a0ad415980af049600c498842a3876232e46698cd72a8631f415184b1096a12b44c5898f0fde483c66a87e113ea48ac73286a90dc222ec46088c310a6512c3ff887b077e0f141e585ed2b22070c551928703521e9c287807509d609ec13e820d24d51fbe20183b11972157c66a875d2d4e5e6c0b895ce85470ec465c82a30abe33543ae8c6906b64ec462942a3876232e48f4920f19a909061d88cb919ae5bb435093490c0a4cc494488d111a62354258888111061e6ca4186290c8a1b940248875041a20e43f782a304810ec6b1097ed0762335438f859b23654ec6afa82f528aa23529c8c2030b3618029c2c30f11614d263508de12dd94b661e98518a533076c1b443b1a5320ec466b85b9195a16fc64f84ed0e56168c2cc92d90ec21c8c3908c8f198615543aa88bb10a6219ca25966d0ade0efc63e843f099a11d296cc5990ece4b643488695021e330a733c4a90db10ec694c85a31f460df4954876918d2265473383192532168c4c689910b360da41b38191031e32b460488df193e139c1d853478d42463299fc69522fa2f22980c4030e9213c42a25299a6024a6299ed7d516ad4c06634859b1ccd4b66551837b0ece1a545e452bf8c0a5db295dc49d1d394a6694c85faa3c70df48f152b3acca161a7e9c68f1fa54a7e1ca956ea533080cb104e6786ea2a8a1d8c3b1191d39965e4837b01762a8a72dd11522f60d9a72bce571cb61aac7304e578d361a8472b4e5f9cbe399c34c8e648fe709bc10682a501ca01043f940798b9601e2948c3df2b754a2630296ed147e3dda10cc69b0432552a937c67f0cf2497e16e86daa4bb60c43715253af621be2924c59d0a310ec6391874d09e259449c8851929c60ec290cc61128d9482638a91b785b2466e13582df06cd46662d19410a22b0b7c136510d90ce21dc0d485eca1fb08c4af750d38d0e4662864c31928512c4e3428b1284f31fec13c506f8b9213e4a0c503787e6152a419c043079a20cc04c501d8c061bec80e867aa06b3aac38b9066a047156441e4ff78492092c34792cc9fe74c7499e4feba41e0d727f2d037213a3fbc49390629fc707040f946eb8dd61d9a367c7430b861b3c3be4fd587be4dba1d6c4a107590ede1db84089f9300b4018940d07e13f16bd692912a95159623f859308ae11da09ac4910bca14a41fb81350ac93f0e3a1878092c710944b19299026d014e0db805303693d1602c805503713cde9d889769e6703040658208823b0474b604f1ba5fa4a6c1b34f1982320662789c6b5273939162d394869c2f37d47224dfb8d0e571a6f8c45326cd37be3108eaa9a1b1a2414682b69a03220440b954f0c5533f634193d900ba4da2679d0fb21b609c47e34cb39f12179c7e24aaf8d6a1dfa50fc75305ea4aca0adc15b06325b0a509c6b30bdd284635c9346935b04a4bbd49ab89e250b4a598519028604ec2028c2b221907864d581e10e561cb439288b519fa1dfa0f0c1e113571c9c65987271bf51aee201957c83c334346f786bb143e07847f58ca68da31a5415c43ad875a115a0f0c6cf0da21cb45578a11135a26acb298cf30b7e4dcc201854d03c237c49ba4a119e1e1b443678aaf1c2e1cac6cf838f0e4a1e042e2872b1422166c6804a118e56284450984db0c024f946804e178e5635343968e169be3136c687c2070bfd2abe2cc8aae9a030dd45754aaf8e561cb45578df11e1e343a557c72d155e340470bcf0f19c93406557872b1a992abe36786d10d2e1cac39687250df62abc3c093730b8a34045088a13063203741038601095a1b8c4538897291e19a2557c72b0e5a2abc67ec38f1a012abe3bd872d19fa00441ba838f135a288c5574cfd8d2e1cb437d84ad0dc6229c44b866904fe0dcc34b84ad0dc6229c4408d07071e0e4c4d689ab17b233f406e889f2a9a03ec15a86931a15343639587290e5a34326f7c72b0e521cb43628d0d9a1a385c6f78f0f8b7e297a50fca1f1c313c2604a806d05c23f52749c0950942532214cce931fee3fbc14c8ff29deb13348db4eef9bde16a470b4eed83be6002773d11d0cf53b6e7df8fc30ed63eaa76cc863301e037276ac4f12bad3b4e34c86e29da30f747f24ecf87c6147438b95ba9d9b1a4c31d4c0989da3022765d82f19113b260c7836d055606ca762d0f7065a420a760c3330a56488275ec3bf087e2fea75bc3bf1fc53ac61df8a0c9b4b500474c94ef1b493abe344828d0cfd3aae229936c9d531a1c34a80ba9d4f03ec0594e398d2a38e2750c92b267d3a7617194cc9d273a4c87e82a121993a4e152829d21913a3636986db094619fa745c44d1d131a1c9d24e83854e0c12740c0c704c939de2ac855f1a75))) (q (ReplayFast.packedGroup 6 0x157c55b4b9186ba05fa5c1cb91176a15845c1505fa0be18d2862c2f514c542ae5a58c91217a3232852c02f003a051a7c3c161024d008600a802100d23e1a845d25b2b9d422636493a4a0bf4fec122863c8fb3386cbdb45698ad21f6280bc06f087626e27c3c14703013de67c3817120bd3dc67b8816b02ee3de27b8d01702e23dc2842c0e12669402e24188ae9fa7038c04d4f7786160ac27b3c2b129ce549a2e5c4f92c1208242e585889ddb16d49ea4e6786f22c72732cd7906e23312731c37103dd38b6694837118e536ae6fa8e2c9b5304ec0a180329b3f5d548ff4d73820a4aea66bc5992cd51836869860c92c700f44b14cd581e235ca3d6c0f10f59334e3988e6299971c8cc294cc38e52055a527c683149d043e312810e804b1894012498f931e490265cc48b1ecd07862f081e0860f0aa418347f78c9e1fda3c7c0ff0f1d16de2c785b6995b1864a954c9f81c246e2647c0372115242e251890a935f14a44d748e58d06239200fc02b003d31f62c893f098d31a149b44c538e8a605a5e4c683265d2e7e03496aa95f71284a784aa3812a606a039c1c100e52646bc797aa931f3dfc862401f802e007a4c6c6832acd262e2cc952290bf0c6cb4e48498d1642aa415c65f2cf1204e6cf8dab0b5236a23f7d1cb21c211ea3e2c2490496087ca87475d89e2486ca6c81988d5f160c77641c780b2489a088c1c702210a762cc8600812f0a7404b41eb83d64292352c1dd294d12c62c191c88763051409e861a84830f7c23a41ef876232e45cf8cd50482327c2ac84b10e561d44461887b201632b40f78cd32c424a942d196792be1090635281ef19a6090466b8745302e12c45cf8cd5076232e44c689910d5e323c2af87571cca230c347887b072617c493c84ad0df11abe3e296208d4b07bc669824119ae1d142588b9f19aa0ec465c92410f02332c2d187290d5e4a92120cb9f19aa0ec465c876904821fbc352875c8fdf2e7c66a83b10d5e32e23aecb9f19aa12c41d88cb9255648aa352c5a7109112c64098c7d076232e43f78c8f0d4a330c2588c6903da2a8c0f78cd3173e335421483bf099e1d72409c7ef191e1a9466184b1173e217c66a47ef98d20ec465c81ed15461f160f78cd30e46167c3f747a78bd615bc256843f00951a961d88cb918d207b455181ef2b6e334a258cc69076232e40f68aa3173e33542ac855f2c3d0e7e1cf967c83df2e7c66a83b119721e9c647855f096216cc8f381ef19962e7c66a83b119721e9c647855f0be212ccb778c7c8b672e7c66a83b119721e9c647855f0b6612b43ab88bb1cca330c5cf8cd5076232e43d38c8f0abe512c57d962089632e7c66a83b119721e9c647855f18d212c499e45b3973e33541d88cb90f4e323c2af8e66896331a41d88cb903da2a8c0f78ccb173e33543d38c8f0abe12cc63e96ef198620ac214d1570ead07be63483b1197216cc25881eb0d4a07bc21446a5876232e46348b9f19aa1e9c647855f246623043cd86a489630ec465c8c69173e33543d38c8f0abe16cc0f68aa32466230c43d88c10f36221439484b10d464cfc8be85eb1792124405886430e0238f22d9cb9f19aa0ec465c87a7191e157c91988c310f622ec2f884b318fa1f141df83df2896330a214c98b131e02fc40992870f9620ec2d984289087139471e45b3877e2e7c66a83b1197231a43d38c8f0abe48cc460879b0f8a07b45518e65073e314cac84429973e33541d88cb918d21e9c647855f2466230444288bb10a62204b4091df256a143464f8cad0e0213ac2748629198610a463e83f707be3ddc66b85b30b924542214c8c310f6230442184b3085217c401c81ed02651f161d88cb918d22e7c66a87a7191e157c91988c310f617c425683732d762f22352c2eb0d4a1b923d3c7c50f4e327a3e2cb9f19aa1cac1d88cb90ab257fc3e28aa29ccf4cf463447c5973e33543a888c310f623043cd83b1197231a43e2917d0be22f240f4945e8f8b0ec465c84ad09661f1463e4daf85ca314e25686e8973f0ec438f860d2c412d5ea3093e0932b1a3c2bf460dac9602ea1e7c73907ea181412a864686cb181430683ce83971a541b281cb2e9521d6955883c8b9b17349be485faa825a12424ccad27fe5882420c73d2c4655f4aea82e12bc120ae1d884ad077e1d723f7c3b11f1a3992120c5a319ae1c9c12047c587ba1d76ac88e648a6b04a4a2142418762090429185d519ae1fbc669882b18fa1d7466a83b11972156441e88c310f617ac1d88cb90ab220f445c885913ea1aa435086a71b5e262c4c7946b191e139450697590a6a1f144208b9e8ebb31a43f78cd30762090429185d50eba234446b885310f621223aeccd7076232e4bde92a1199626541ad875c90930ec465c8849191e1544a4085ed2cea04a40f48aa329165fb2424d55b2c4120ae3f78cd30762090429185d51972335c2598557247e3354634882b11ae21ec42f9675191e556c551482b98d2334c2918cd7076232e4bde92a119960df44ca873d06b6577c0ad82630bba2d5c064849b05ea0c2c88347ef8762090429185d51972335c4c5898f10561d6466a85591b5e20f44fa87ef117622e446182cf1546214c42c887b2ab6323c2728a0d2eb261242f590850a6e070c085804701e24bcc05f482b8762090429185d50e261c5429183b12bfe369455147ef8762) (q (ReplayFast.packedGroup 6 0x1e4c1d588a50ca2193cbf8840909e22fdc09d923d00664fa4049808f0d020ac414c91f512a92fdeae888a587e21a44aea480d80a210b404183ab085a0144bf8806901820324615840b081209843259222868f01a4027821d029622940418e810182031c06494db068e192c99483ab1856488c2044649a2a6458420a916a868f01a4027821d0296229474080830182031ca6d8bf70c92092c994874b068e455c1ec8c2b00664bcc9218125211205fa25dd083217e40349d690548137026c25d4347868e057c89b880c97ef087402788a51d02020c0638bf729b52ebe69a800b86e231fa004cbaf00160022a16cc4105da363254ec74d0a96573c38d9222914b2a7445252b1890612dc04dd2b101354fc62cb85208a3f45fc28f5223ab12488a9f1c69917614a16033849325094f66ae791b4a7a336a428e4d3d89da34f289bc71d0a03140489b532ba5fe13ecb7d513789fe00ca884d1370dc2442254eca9d043a4ca6027824b0c2246d296fc54d09f2176a77ac6951de9229610e92d329ce013c4528246a18b351c1b88c90a1134b041b44b938aaa157c5c94bf7843a456c1254a9d843a013c1ef824a914b087402780692eaa374c1b3824b005e185418c86930fb23a0240fd0c3216e190484f462f8c0207642fc457da11249ba25fc7810bf635cc2fc4443a52612fc31d4361871e5b4c221877e83b71ca4a5b40a191d238c4477828d01420d8438c87110c261864a13986503b6596c9b386b5114a1df4bb4891724f2567c7ce4361814238c414693db11ca1b1454e40a19c622a4c14696c906c22a441bf87330c5e4f6c34b876f11a6207c0509865061e15f45098aa117ee298a2bece31051a18bc9ed92df0d12596c8628e8c81432a4c718862f27b64b7cb64836115221ccc1bf86970ede234c40f89091d5e0a3447488ef073203741b3836b061e1c3c190831f03321154970857d14c602849d88bf70dd62c94862965aa5bf1b2435c8a9d83b6596a317c3611c620a3434487190c320d9cc3281db0732596c17182ff0cfa4ec422f86f486c338c4146868911d223bc18c880306ce0e2c3178f9d1a1a03e406e89090c32076cb2d8a1106c219f2484ceaf09464f6a317ce31051a0c641b3837d2d9224249ed862f0d2e2a72484ce31051a200c34488e911de1884309861903b6596c484867d0d6e49e49d891a780aa092a484c6190c2638c4146831906ce0e2ca1388030d1219cc452932b0afa58c2452caa11eae076cb2d8e31051a1a2447488ef0cfa241c9ed8a9f0e32619487e83619f3a113493c41db954238c4146868911d223bc36f81db0e32184c1b39865153e0d847ab88a50d2e1a8433e96c9072257bc1188f9d1a1a03e422680dc914b3d5c71887292e7e57bc172986086c32a4c718828d0dbe2a840ed871906ce0df4309860314c60bd41b086e51152229444191892eda534454896d32d910d86718828d30ca0d9ca13868911de1a5c350867d2d925da41c893e32972245cacf80a91a19076e5498e311d5e4f6c251869715420a34344965b11d223bc4848a9f06c21b9445388a9110222f4a4182311f3a3434a4991a701f203741c99865252a0dac7ab819503b50d867188eaf11de0b949d88f9d00aa08c4af78f5727a20d8422a974aa18b2a4c71885ef0d8a5b2434b92df06322a449fb88d50f362a4c86286e4a5bf38c42f786c52d921a5c30c828d06ce4f441be8a9da31a3d5a484ce3115260a34b2d87210c264a9434b8a6305ea1b94452890923121b14b6493f715220c64401874b284e526c96f918692132a4cb2d8e31153a298c17a92a509461a5c309809511de2a84484845506c23d5c394973e953b34342328b1292134a943098721051a0914121974b1ba600cca139329024a1e521b0ce3127a21c54187871b06ea0dc43178a9127b61a5c757828d0d12076c1b5837d238e0b8c1b095a111ca2a84b2d873714c6095417a83310dca1e6c410436186ea0dc454d8a91087e5b247da93f711a2219c4848a9d22f24f620edc37506e22a6c19087150e36061c1b0891703b65864b64831727b3152454c53d18c5e1c7c9ed8eaf051a1a24a13836730ca0b8c3b383990afa1cec8c3871c8c5f1c7c757828d0c5e1d0418c880325be461ca134dfd9bfa390c70785511bc90a0e10982c505054f063448621051619ea427c84f02994ec6146930ea6d346f44a05359812657aa99fc52b0221001620e8004a67b181411d862ca66b32fc2d68c98a66358e471a4da78b4e16946d3518ba3de5e8ca0c5183a306462c9fb5233a4664f44bb2532facf231f2845d08b23792fe62b0855f17f141f683e90bb0bc7178cbba519b844e466a740ce8101054bce034804d2de941f62f29774a0af415c8b790c1201e45b42f4907ca5cb13e42a44a01a276280487252bb994a155464a4a8186f22a02402c48910094aae61593589cbf1dfcae687809caf041c2704cb99cae397a4bbccb925ca25da82fc69320be386ca9a52a5851a241a950c0b10d2a5c0a944c7470b721e02744c4531d114a1e1ca8ceca503575c38b942aa44f524cb6d51e989e21464a5991e9279548563599406986b3e5c9408c34a3ff0f7c63451e98756496a8f3c4f1285a52cc6d483ab0a3147962af9212a3731274270517d8d8a4e928abc0fd0f814546ab7911d20f1402e073900a9d9b08c476650e1957a) (ReplayFast.packedGroup 6 0x1b5e4dc836513d60cdc4e2872b0ea622ec42980d5143627bc2dc89cb042e26fc0a088ee842f13b4395806f00d601a42aa923b23be04a41df8217086903561b283370022035406889d10bae27ac4e2872b0ab226e4035806928d626fc272923b135a5d6219bc36513d6004450d89ef137201bc03487452e9e272c19b85bf13a256a44df855f0eae22ec461885310f64ad483585ea80230044305c9eb06cb286cad589ee802300444ee8a1b13de1d0c2d1806f00da01ac03486572afa196434b89d70c063d844e2872b228e465cb9f8275123100462d1801113a2335c4dc41138b2e3db48e1401180221a644f086970b4601bc035854d138a16944e5805f9bf61c5ca0c40118b4601bc035969f0b4600442ac8112802318fc00887290ea623043cd88bb10a6168c02f8113950e274202fc6df01a6035436b85a30b4a272ca0c84f3137e477c1df96eb23dd004639487531182221445d88530b4626e400888d900de01ac02f854d138a2a1c4e885a50ab2272ca3589bf3092477c023908723be14cc08986430c160d92543c06f137201ac2a689c50e521d4c460879b1176214c03486e3095a10d42fc83bf0b2e26fc2aa91de94372a1c5538769042a1da4037806b066e573c2d195a315ea286a553ca87154e2cc44e24aa7954e2cdc037806b210614cc8b04b37954e2a1c59b89eb0e4e1d5445c918900de01b4b76876d2eee277259bc6df0ed20354069932313ba1b6c3509170954f2a1c59889c5154e23ba598c06f00d60cdcae785a315ea483c4f54af59f665bfc4ee4aa7a8ea1cc4291876901aa03442d185df154e27ac543932313ba1a842cd82030c0212b48f64aa78aaa556c4df4a8793ce1da454389c51d4229ac4dc4a8793ce1da429189b9042a29ae26c8069202d27f638d850113530a4c1b6482980b65ee2406c689283a509a3ebca87154e2f123c8c4f3230d1e3e545837917951d96395872d13511a0638c87150e361964bee983e8ca301a4802464b887e45e22ffc3df2e7915ee17a911e8a8f602cbd786e4895f1a7425786e28977167c29044078e221c4ca0743558c2e087431b4353872e55d2184c7451fbe4e7437886f30efa0e4c97b415b871e2aba093c55f1779026e04d864f0d1a049c3c786f2824f026c1848407024e0d4c0808083002e01a413180dd0ca2056a1a9c6510c9e1bdc3c7806901fe101c1698083002e056c06e43098136467420480db0192193c18486f686932cdcbbe422795ea2bb42d68b0c844b1d8437841738122590204dd117013504b6bae9335194d026e096826306525494093864f00d2026c1a4822701fa05cc0eb8083002e03742408499094a44ec8858ffb207e44d483a822522720b0c043810b039e14ac94b42c79666156c597423f8e4636447a94227825a0984093864b0ca2089c79a823e844f04b404d9525024e0d1c1a483291fca442c7fd903f20ea42a415293ac844b08947fc80f31fe9089607280e7220d026e1a382c708120324041804d006a1294240919d2a4a08943278127044e41f4867913b22163fec89880f30dc20a9404d42c7824e432409642b19ff6069c854423f809a4bcc0608082844b049c096816d0ca20c641a9412d8f1e04b4a92834705b21a04093840905320ac41128e81009a442c81f9123287244d42858b3117c10896340812d081225f4327952505b2192c328801b247a020c27c8101294a11da096c0db01921e42093c12726460d72093c225024e006c938812d0e360d9a096c35b04c60ca41128127003649c403e8035002e54940b8817902ee194432783470d02094403883550eca1dfc163857b05720b9488b86f12666226c291943909f214f40de85ff025a2e045c784bb0ac616645c3412d86b60ca40968b4916b6158425d412d86b60ca438d84e30fae2034096823f0a8e4e6c414454789762e0c285854720021dac7fe423f9f1629d45359633047e29da414c09f0f661f2c3e989fd1ef24c9c82e480d86b60ca47e7880d02a21f443d8809e8faf0d6c19481311f9e20340a887d10fae1ec44148bf718fe0e247e9902698ff3f3c7e9903097ef3f4c819480d9ee2406c80c90150ed62e0a2ffc7650de24ccca1c86390b3212ec7f2827b2c02367411d88011b6e2314954457b9f1638c2163c64f0ca21dfc3b2871b0c720a5c838830306d24e942bd843f239650e429e8f8b0b320b1a1aad52502f205dc2ff42c79fca411c163880d06aa426c0f690bf218642b43b58d9c901b617411b823918c91e4e86085e922d917fe38681bb0bfd1d767218db11ba117fe8d98e308a8f3ffc83b90b3275a4102113d09b20ad0896112865112461d6419c835c844b049c00d92710e1e0d9ca92817902ee1d8c0dd870f0ec2049c00d9271003205c4327822520e20da49d289170a8e472a112c761068e0ae40009116824f05c40bc81770ca2193c03480830182031406481010812089401684fd1d0249c42a48c2b024e248c4b5956f032e176a112c177010603242048523020203fc06280c12a4a05e41a380690066089c112892330d63b0a112c2250562089c204864b0c9e13e429e94a30bfe02ec8c3836c8d030d1c028842d07561a0404180c902ee102c5fb84088d0310b402883ab068e01a4406868122f6110492d840b28c6033c06d80d904da00b41138fc90eba0db2340c42d101a1e3c028834700d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x479a0e3c011038d397e0088e5e9b5300446d44ff58022417a7f9c01125551f6600887d8876300441d84d73802235ca352c0110d493f960089252839700440e54fd180223fca4d5c01113553a4e0088e929f9300447e4411d8022047230dc0110c353efe00890e29db3004476c4a11802228427d9c01124fd1ede00887b6944f0044513489f8022227a74ec0111d3910c600884309f3f0044c134f8b80224c427bfc01124853de600892e09eeb00449fd4f718022617a102c01104093db600896b89ec300449754eb180225fa2750c0112d153a06008941a9ba700446e94e43802250d2708c01127cd374600895b495a700445694d9b80224fa2696c01129c1343e0088e1089ab004426a4c2b802230aa551c0111545134600884d099af0044ba54c7f80225d5a609c01128192fde0089546970700449714b818022532a59bc011294d2cc600894b895eb0044a674ab5802249e2553c01127792a1e00893e494d700449e34a4d80224eba511c01126a1286e008935293e7004497b49ef8022471206ec01101b9136e00884da8067004401949eb802245fa4f3c6b527b60a3438c871126ce0db4357877c93c31a3c4c749dd8e8e0e3c52f958730761dfa4bdc01112f5275e2cd8fb928ca00924bdc5bf26e622d41c993e709be343a251c4a312f5274638f860c894756ac251492d83225ba2251c4a3137e26e4251c5a1094624b4bc78ea913a234dc6968d2b09ce316c1ab862293a34edc251892d06e23aa4bc78c7718ea2b34bf949cb8d8a183a4ccc7db27b5128e008892d26e60e4c1c885bf116a34bc4d197c709aa288c25186cb1c72043a496c9c50b422714716892d1b224f242728ea90e561d444e58c5b1a5a266431149cb86e25fcc4cc8c76925b24b44e2c9b9137f2ad41bc8c5a93730dc41ba8a94935b34dc1ba8ad4925b004469789a30e1e1c24a7d91db0f4224b22ddc0110b75268e8d990d3021d19768e5865c877700443a38781072e0eea339c6b50b721c0c339930d0e2623941b1906083730044058948b2b222fec4f981b8933302c471e499384fe0b94a9b4865847656b20d2c0b117f606e421f9714834316940d29213244a21440d08864834b069488694be930f1a1c8be497b9a4e0dc463849718d2a02c415b492f8f364e0c372490f8022218c9e3890e9257194437880110e8e55bc9a9877c923300443a195570d9e1e0434b82e32dd6288a477c02d2ffd23ae0089067032e5064229868306c63fcc33e935109ae028c88248d9851a583c7574827904e3a6243cc87906c6419a43cc68708a63aac33e8619069521d6a0c87170b26114c75583630b1519ce2c785b90e2e1c442c386730e05202638e87db80224c723cec0110b72541425f87028ecb1b142f747038b721df236bc59323a9194634188ea8c1716e42fd45f38b9215221b2c6c52aad09061eb9248842f040c81e41f98c12304a0fac8090dc5034e2ac93ce8187435c7df827121e902deb8f824880df0954381406da8ca02ea035c6890cf501a63488240808f07e405b81f480471644a234015a4da1e8c4564011ab1a004403580468023366c008985111dd004601180150022092c06980c300da01a4185952680431ca41b24011808e01bc008802106b62932037c01100de011c10b8987252a22ec45c889723120dcc49788ef08d225ec18c81ef2e6a566a035c97b00d501be023874b2afe01b403480d30186366c037830b0046005412595272b1901be03780691efe4d3c0354047808e366a1b2c6992e7d04ce2ac8874808f011c099801113260bd4ac5434f81621b4210ac693184101ae495806f00d60854ad1854c808f04cc02341ad86fe51f2023d58d008e1f6c01080d3018601bc036806b06160d7499191192b020954832852d21b9011ead3920f008d04ce010806f00d20d743ac843b09b224aa068c5550be5011e1ae8021808e034400880212b61034606880c300d601a4328818302820822023c06900d6060c10188ee80431d7c10b8999008e27442828020808f04cc02385e1035a25ec10a4047842e011c0998971035b157c037806b0a9a19442d1812910f104ce0f493b2808f157c0358069107a139445d88530a1e04a4ade84e50abe20f445d88530a1e477c0238129118621ec29185e1042e0344061806b00d20d942f8834f2d661e9492c817b0412066c9b88133021604347e881ad20b50d963b29758869f01bc03580691eea14cc7cf402180d601a40108182866f1e74c2440218406008210bc37100210356396973e8023035400880d3018601b403489190616434206ac9b901aa277410b8f7f13de182c00a802304965bccae5950b137e3ac44e24217802201b403498671231035600880d500de01b450041138c0a5e9206ac06b002201b4089837d069e03544d141138d2e044c4d1897b0c1646344f74113802201b406ad52f12310046008892b0eb2286c4f7897b06b900464dc801114d6279a008c91900221b7c06980c306160d944f58337138a035408989d10ab201b403494308227035419b89c506ca27ac06986df01860c2c008806d00d2044c4df85552861044e50d89ef01aa0d944f58337138a1cac3a988c10f36165c2fc84ad0dc61a5c3be8713022503561b289eb066e271439587531176214c50d89ef137203542dc89cb042e26fc36b93f1308e0efc4eb95b32979) (q (ReplayFast.packedGroup 6 0x5b22602ccc9189e33148c18c6497f3487c5fc8563180923fe47f855f0ab22b6237ed3970dfa537a935c6910c6d0cbe5f0837b156d0c56954909b1181093e07795072a964f5c024824f07860cc41978313062a018c9355359a17e0e748a2475d8e9e1d72598c39307222cc269ecd3d1a7545f66aa85551a892ca6b488b28951345f4b418a88a6a74654674535199360dc46a8534fa816322a83bc3bf20ed4c7e9099453263e53da99acd6b06e232d2998cd5130923502996c69b19a54cae1f9976ea3071a6c8c14a038d765e7450153298d56460a3cec7430f394c76626855f188d4c462af855519314c3634d9732916b4dcc9ef88b4964b4c346ab4ad78d36392a55fcb2506f22b5a261c4c32a522afa986c37119414c261f1979485f70afc17d52d993d6146c96c8da8a2134ff488452fb86fe2d1297bc321214d37266e4855f2e554a360ca928d0b161c6ca77528d832a1632853cab5054e61920c9c02f0032374c63f828503260372340c70f0d01159634584cf1faa0f7c9489277251a18542b24235a14e08d2921c3932ae934163948d049ddf1c5c9218f749bf33bbc2d38df8a5e7377c2af8e3a9fb73f6c6464a61965a29841bb8a628d7f1afc32b46bb8e921aea903c4cf07ba4c24a3592069a0b1cac3968d0494fb02ec53e52ed8d2a4e2a975c6112e354b8e3479388855b0ab48f352e188de4922955c5a3095a599a93cd2b5195d1e3e3c7927906f62a92828c74f20a14a661bc8a64965b0dec1ba8b2ca52f0f64b9e4b93a9ce2e4a943c0a908f5016602a8059037549fe308957d07565c8a8a8c7190c2e454258cc379163147be27e91ee872b0e54361956ea4f30ddc3c752718c065b7a929c6930229481e8ec843296b31d5445d8853102e481c193494992922d6273bc6930fb12e4e73b8266970b2e4c5c246d984c61b623aec5630eb946e6b3791b8a48704f499c523b8e42184c865523783ca176a773d4e71dcd48961f19730a4472dd41b88b509cef0b4c1594dd582ee4b5a564cac906e233426e4cdd50ab2372256ece771a9e155469f48ff91fe2b72564cac906f231ba8f7c74d2c35479e23786f6a38b0fbc7ba42218e32088431b51578302455c0bf51ab8c2e36a28d3c6152115467626b84c501b945fe06480d904112d263a38397169145f61b88a88a2eb1a5cab7516d8d0624ae35a892aa28f47ec865513789361bc2897c28d2a6d445e6b685591aa5443655a86f8a2134cc470a407989f201e2691c17f030601346915107818a03242ed50f5818a5f5a871ca7706f22d7286ec72309e61c72864c17d067a061221ec3e5219210f286bc72313d63dfa864c04d0a3942d626484dd01b9422634186b30de1417ea2488d09b9f161c3b1871c970f4bec1a84235846a373a5c2cb850ab22e1a7dfc39501b934d61c58d349d3b0e341b44d35871a0372698c7610df134ae5ae837116fd33ee50d86f099f3167467b851b0a320f5c6d44cf78b3a13d44f58da907d614821d8c59f0e2e0ec428d4cf58566469c15a453d8e2e14f43294cdf8002498a63dc68d285d3116996851a97bf3f9414e4a9d8e4e169c8f545418e2e1504ae249bfacf2161a4ddc1e501b91b3e1e9803289b71b3c94384da936f081c74e482782c22a7225fc5bf097d136e82f84db137d1e762c7879c8c4f4a641ac45bb8b3616ec2fd85c509b516ce13095c48a270dc45bb44c386ea0de46324383880652ca1c0ccdf06e231120fac4d3069e38e4ac8805d30d106e627d8fbe81ab0df480e4053a21244ba008c5a10371002e4e280111a5e2f4c261872d001634d44dd89b718b60ddc5ef805307060e0406a85131a6503561bb92a911821e6c45d88810d36578cb7281f501a9144e344857e802334bc5e984c30946144c0c8872d255222ec44b80111a6a316c1bb8bdf00a60df4413836b087e09fc14693c51a65014e95488b923124634b21946f0d2e34c42f78d32802322e48c488bb112e06442ca801f2bea168ca0090b52be21c6c13f843f255a51a49e281d700a6004473145138e5a4aa445d8867001634ac6938c5b09ce0c441bb851311622f7c1df862721121bfa005c00b255222e48c493f70d2e0dfc396892528de0dc4bdf8c7b0bde16ca5e9c4a3246d130e67c84a319f61c9c66f837317a633d4261973e99eb1a5c350869b19ea17bc67b50b38b6a4b9214ec4d30539368640985a70b5a36824dcc231137142b6a2781eea1371a6c4975089825241de2d081a48cbb19749d2506b856a088c8d350659e26279a036c9950e46167c036505f8b8a618a82ec6b50de1416e3a285c90f0140be817877e90e321fc4389822937f5e1406e49b9877e52f225fc4bf0ef9128e25189bf094626e282bc6c520961024b435041818e46aa1b0c74706c117462e880dc969317143c04b2f965e2d2281ed38701ba2a1c97685ba8947128cbfb84a32fe540ce0a0859f040606ec300846f0975128e251859f0e4646ca6d7cdaf2b212cbe11e8b2ea0635214a45498788a6261a813d76b18ed406e15982b7203303e41854a7d94fa0de41bd8bba94fb2a541bb8a7c8b77166c2dd5017817638c24fec2392b820bb48ba4011802227f228fc0110a3d4056008935882e700440b94a9d80222a72802c011226d140600885008613004418444bf802212fa800c01124453ffe00893d09ffb00449954ff98022) (ReplayFast.packedGroup 6 0x31846378c7d09e61d0c8e583430f09093e39691770ea222e440d8311210245dc3a888c310f623043cd89c506f242c455c88f124ce2b120fcc1a501a20be48bb800b06561cb43a888c310f622e440d88c10f36221445d88971102318c62f896512c2319463584b3247e07e42578a490dc617c498685ab01de1a7c05f8387049d0cae39687511172206c18890810ea2230c43d88c10f3638c41bc90b106ee130c34a8ab911e22b14a06892f096648fc257869f149217c42d5925485f345dc17c878b0e5a1d4445c88591182221445d88531056317c62d8c5d23c20cac1df950b18cd20ae39683110d161d4441588ba8f170be42ce971e85f31cb48bb8751117604ec7668d3b18b631949cb8c5c8277405c097c59d25c503460d2872d02761d4c46088850f3603440978add2dde1e2c5498c6318be31746358c6709ca0dec76992330042602c44884b506260be23c5c3112c4a2afc1bc8d4f11211a765328ac530162b02097c1a5027603443a783e31ee61a4476895d7308a167427a8cf706ba5c0c568924b24ea20fc9a240d18e5a1d4c461887b1176230448e8add1d9a405c69d8a9318c6317c4b2896118ca3174635812f01a204ac30384e50d2a0f1445881a9062624bc09985f10f161a7c34e85ab096a1ef248eced128d6208c2ce83dd202e1a54b2481a19a5233da09dc1a5034204ec3968add0ea222ec345874f123a317c62e80d116460efc718830f2a16386c72d8abf06ba54bc5a3491d95ba1cb4188882b956e2c8c9a4413b8d160f8c76796f326125d9c0a195f91baa04ecab191351eea439488b8255123906860d2872d0d1a133c9038add0ea222ec4408ecd1a762a4c6318c5f18ca3174aa583bf034206a463081330b26168c41584749a7734ecb3d4ecd90a64eb43038e0d2636318a706c31106f222c4b128d4f89ca2ae269fc8bb1a7722041929506956f0de455b4d29863e0a245acc36d30ca3c62591c85309ca477c93888b095f32d1cc058c669393553462d45158406522a0d2c1a51ec614523ecc2311b5d1c162cd8203028250dc0da84bb292e0fbcba4955e8a2b06942cd82030e5a1d4c45d888110ce145438287d9036a525c3a78b908fb31cb43a988bb112e214c440812926626124303954b2a0e4e745914705834a1cb43a988bb1102219c28a8d410e5a1d4c45d88812a0e214c9e38c5c8a2b166c10193e10282514427181bb036a12ec0c383bf2a96357c2b885a308de599a0d2d03115ba1cb43a888bb10a6219c9c185150e0a34fc6a785a109ca5c7c8ef9849077e04a405d85a129160694ac88bfb0402357422584e08e0b14549c1872d20622b743a888c310f622e440d88c10f36066c3ec85a10d225c7c05d80b11c1a1c142729081138e34a46ab84af09661b8c374869f0be203bc8f547d9833634ec4e089bd1a4e1684b8f92671a8d14569c1903115ba145469f8d4f09ca1cb43a888bb10a6477c1df8c63202e0c4434988912a7a35b228ad3830e5a40c456e8751118621ec28a901715f24fcca4545158e5a2b743a888bb10a604a409f8139202e1f64a4085151392317c1df8f751d9a2d623ecc69313863dd43ec5383a06250743968add0ea222ec44b88811ad6181caa593832a0d5076396903115ba405c3a888bb112e4e9405886951a8235442728e0ca6373174a408c5ea06340c4c039176a54316943d35031828212ec1f4872d028212ec1df951d300e35ac2cf872326364a843968751118621ec0a0941d1aa202ec6be85a920614a862cf8141285e554c1f480232542405a933c4af096648fc37186e90be216ac34f9266a85f1cb43a888c310f6167c0a084a3283a354405d89951af212cc91f85f101a6168c0f48d5f0376008c2328c7ca83b1cb42cf81411c0e0efcae1802309ea4a849b8541b9cc63552591cc5f06ee2f8a58fc37516452af658f8abca43f524490f8c42a81f5adc621540d8c0e08ec7c2540b86e2298a932c611199547ae2f891eb038a4992a00c2ed18294ff664484b318e14fee1778be2842f0d3c10b8970923316e448c51c9a39259e29f4c37514c54f9ead78ded0de904f60a2813d1ee94f9612a8c6685f709cc17d53dfab22366c71c53d186e258aa9e7c72d0ea222ec440950710a64f1a51ec37914793a3e747985d04722ee29e3c23b064a2dbcc248b709b5f36bc1a74a4786ea0dc45484a378d3628dcb31973b148e1b8a9decac506f231aa9dbc4b31da54eceb9a8d808ba3174c2e853af88323e929d6d67b18c90cae272872d06554e96c1b86072a3a4e761189389877e30f29c3c897306e181ca8e938384620efc61e8024a11f0dd41b98a7e8657182444883f50c8e0cac847534986f22ae24c9c1db132600824b4cc5f18ce07e463543b5881a0ed428c40e181c225a20c9c0270325469e30891a6909b0e34426453d8e9214f225fc745097d268e2d089a2a52f1cbc9a4409781c2025a7e4c0291f910f4620983d0982749cc60948cb8c3a232a758c0c91d6136e62518db8a4e7185494b4ec18e623b023f9c2bf0fe526ae39189aaa29301849394805858620127cfc08f1f3d25a602189689d930c847644fc980363f227bcd7551ef127e608289f894175d545054bfd8d0a45225fccbf917f93e2ebaa8f8a9d63033c7584dd3aeaa374a0fcc73503f14dc60129216a43f0ddc5e84c3d92e230f45fd5183a136))) (q (ReplayFast.packedGroup 6 0x17040009821040e1bd48e39469032606621fec0d100260e1c1fe9625070e1d3c29a8b1e87fb1cb44718660870f1cb41b881471122486c34688730587322c65a8acd195106a63a28c5324863f7c1fe41478ea622ec44b8881123104ae1df87d88027004c7188013028e034409585a1040653e43968753230225a4b0b412ba02e004e068814700263b540958f630e5a58943a988bb10a62af49de824f086247940d489c52dde0e1a0d4c55f0ea6230c43d88c10f3612cc2578a490dc617c407782c3035223c447691ea849f1c8490842338b422892095c5a1144a004e0688147049e004c2cc86950e5a1d4c46093ad1c0e0efcb2484bf23064ef2009c72d157a4eb430393bd0d2a148c3a787531c0e465c45d88c1077e01244408853112e426c49793d72d921a6455f86612c4a157c9cb83c5138a100c9a1835d305228f4218912712c22d1c8f294d3046604ac009466189e24922127c0d1028e168490d8661040653e405886950e5a1d4c460824f11e635e44b48d7c91e74e5c703800b077e3bd2127c24f1a811986068872d0ea622ec44b88810cc221cc47989198c0e381c9ce950691e71a546b58acd1abd21ce27c8e9915462642330d21b123235020a3c1471c62051c0d2c891202d051e3468147053a54242698fe527a9051e0d280d10e5a3b54adb8abd2c4a157c3a888bb1172225c8c481ff028e5b24218968d09ce504cba88661270910c663083a986f22aea0a3c74f2b6e3b543a2984318a6490c7ef8abf0c120d741fe8091002e009c04788f31e66051c1d443fd8d1a2ad4218919d0dea02a434b97a7056907fe2c9971e834b0344346872d2a2a06941fe829d09a625ec9ea81ff0b4616f455a86f50d2e4eb4b64876d10e623521fec3fd01a206943a78abd2c4a14d62af911087fb03440d2868d09e24d2c2ce8519077e49f43968abd275a27142b1951c834b1cb490d8891034a1a343a988bb07fa35ac6af8acd1a810ff644b88810e9e4e94aa58eb71bd1069603c951527462ad41a782310e5a1d4c45d8881102e214c44b950707fa31949a7853503492a563a988b923122b94bda918093931824355976c92f754544bd43878e5a1d4c4608885070d25a645c918911821e6c34d97ad123b4aac371491998ba5a845b748e3877e0dc4703962a8f1732ac5a7980b195d1c163498f5c8d3b1644b9345aba6aa2ad4b7b80dc834b1a3c4ed96e10a1e484c11884e30e02357c03c93ff1d32171c21f8ab52e2619b2097c12f0ac2156c642412f98e6155463840d18f1607d409780d1034a1a742d583752c4a155454c45ab834a1c842d5855524a65d8234ec7050d3a0dd44e2855b15311a761f1984728e23dcc38d869c834b0d5c4719027244a0692471c5630ab63262448c203053920fe2cd8a2490570e7c2598a952dde2a84c058a62904732249fe839e8f1b0de456c8ae107ea2b2a0fac74f222104be068812f03ea0dc43c68c9b0aaa322a3c6c72d0ea622ec44b86071c0e465c9eb83bf009208c441185550f1a30f4bb048238e5a181c8cb8e0700921d4c45d889727ae1e342d5cc850ab631c41ab84638406262a1abd311190a156464441f5825e03440fa8371104507d63c5812f0b560d5c396875311821e6c45d885326e2322c4c2820303ea3314602948b132604a46609213123232a20fad85109a607d4ac88e390002118a1abc12f01a20d5c3c58823ac561cb43a988bb112e181ca8e983727ae01243c6c72d0ea622ec42988b906ea5894471878d15310d5e097872d01a21d4c45d88530b560d5c3c58cc5196a326c645839f23be57949b843578b5604bc3c58c9b191632d427280bb0d1e0d5a3c6c4e5078a6124bd087ec8b571cb43a99387117504be068812f0b5640cc9e880d1025e16ac81985970e5a1d4c45d88811172381c17c83bf061e51c42908f730d3b13d43c645ab8b561cb43a988b9231205042cf8521077e381cc03869c825f208c90b8823025e03449e8851582821452411c12f0b2e1cb43a988bb110222e4a8e82f9077e0c3ca3885211ee613d40a0878d9c6204ee0a094fb1a5236a2097d017025e034409d878b196a58a4662872d300e002c259839e8f170dc4068413b8e5a54741df83710276596c1ba8b1f14c623a4bea84b300163dcc76881a110450e7e1cf8a4882771cb4c1b82310ea622eca8e83bf0c0e225c61e412f825e04ec3c2d0331c611a7634e8df70ac6368a34ec55b1b5a5aa46dc45ab86e206961ba8b1f0ab22a62068c1a51ec603421c3c69d06f22be4635432b8d260caa1a1d84515a233dcaeb432b8b2e5112189d263296250fc90287dd26890a062cc84d9131611d49ea84a12629093e6a3909b1a9507c671f8d3c834b093c06881a50e5a1d4c45d8881275a38c40f8828113923172140c88f279d07c614b872d0ea622ec44b88811172181c9eb8e072a0e0efc024832b06862a4c62f896118ba04ac2cc84cd0d2a13941e284750fda10fc18993c503e21e34164828086871cb469f87528657214c3968e0d18be612462e424f81a2069412742f98c0e18a459a87ec849f38c434a927c83f30fa401140d181a245dc0d2872d0ea222ec461885310f60be40fc832b049e2a4c6318c5f18b631746359481096606a42f8432b8e421cb48bb875111821e6c442824f18c6317c62d8c6b12d212cc91f86110dc6034c98685a30d2e) (q (ReplayFast.packedGroup 6 0x156c63b4d2983be037268fc7491ed9097ea73825f203533fea7397b299ef524c9624cf18ac24ad2671c6830d664042136c69104d92c260528b0891df23bc91e42998126023c14c4913956a1942060c093011e03040668f7685330a64a93891299c30314ba64283a49e4a2c1414c89a8c655c433e478b8f163eb232ec6190cb921c643895068d9b088c9c646cb8d9a1b2c06e45ab8d1e16aa5c7c68329d51ce639c8cfe947728ec6ec4739971e34221c3c3871a121cd468f43878e6e1ce470441f983f20e1a639c68506aa09a2602c26b2a4d2e3e2a88d1491cb154467f422984d20b6411488e4970b2e145d08b970aa22e3a585d35d1fc91596345979f0ac92b9e5858ae70aa22bc226ac4d5237d2fc68ce86f8966b42bc23e426d8b5e18ea0d2cfd920423f3a08ec26d222a069208bc033023a045c2a445af917e16ba591d19d08e92b5e56b984c88ab00cc22a8fd0961f356c2aa8d4a95f312a49374ae19d4e11d256bc7172c792b366a385551aad2a56343918e94f329e45f88a7915292b1e1b3986507312b16a3192f90cf12af625485de957716748ea4ab7a98e3f9c37849e58aa62b9a4c8caef07ea2c3a338c6210ce11d464c8875113c9264689e8fa7083e44fa3a8c425082e3ea2338c7db0ce2024c3a845b58b6a151227fc1910b2a13fc22a858c923b036cb804675923a5b1c6ed43bd8e360ef2338c6d30fb619d433880cd13212a8e6cb97fb1b6d24766f396771bc523ce48e88f2952b0dd454646498c922a548a7841b22952a56210841722b90cbe847832e94f30dec56349e59f5610648a04993a56e38824c8c61f0ea2473436d497b88a24db24b4c4a10cf9258634c8ad68b134b442c4491d9bf2389c2d28e0a91e737e471d48ed916e403a474cdf51c2e36ac2d28e1291c734843a948918d1618ea439c6870cf5145e97c8516908711449a04831880a1a0220ed0bb083a42da2f8c5f12c6920ae30c81b890473f2c7ad84191fb23f3c411819f203d06e6a9081b90065208e814841920551fc63f88823084a10847de48239f5e109c8a74817805e0fc2409c3c728291fc68a9916b08463f023ecd1451d8a3a923c5cf7d065a3e623aec59d08f919ee746867a8ea319ec33e80950fb51a7e02d83f08c37193ca63460b854e20c22f9cda11026369c6da45f19f363e3a2e0d1311f4a108c8914535a2e24464370916a877b1c641de44b590de2142257c6990fe110c66d8843088af1d340af90b288631d746cc43bb8b7e0eea1fecf75185655521e2d84507d23bba1d8ca790ea50e1e822984507d2167434895532e06015428f8ad10166032407d845723e50e0626693d50d1a2f7a19bc59916921d1ca8483951db107f61c7928883d7134c0fe93d48353527430d8f7e80470ec4b28400b8016008c10841478d362474b9d4023828e008c0058013107e487a0d2c2e10efd051e005802326a6004c90f81470e4e06941fe8cf106e231620d2cce306e25d8a011c023001606a40fa4023801606941f4859d0026405c0a08bfb2b22554c0119742834b0cdc00581a503d6158c45d83810ea6601c9a58a4719c50cde0058757117607ae44b888126a6405c303954b2a0e0efc1188c3d002506a60d2931d0abe0dc467041a599ce0dc46264013948e503a005c01300165fb2095c58f0c15034627c87450be5014ea9282b88027004c00596208027004c0058e628027002c39680131b0e014c90d8d4501a2080ca4581ef02521d4c18888bb1182205c429879b10e60c9c6b1823109ce5b646d740d18016004c6c38053243635146b7855f0e5a1d4445d88c10f361a540588e3d0e0203441198d7681a32204a25812b0c55014e005872d1aaa014c6b78203291604a40a08753066e3512029c00b0e5a15643a886950162210c6a2800b0026361c3968751118621ec0a09807291634cc0f490248027224400580132436351434789e50e5a35bc2af87511176220405895b71c7a35dc38084e71ac601e49d18ab52a660d3a009c00b1aaa2244347800b0e5a35bc2ac8751016226544218d448017004c0058e308027034402985a1040653e400581a50e5a2a540094053a02e002e02980d1001606940098f63070e1cb43a988c1110a0dd41b8965b163e157c4154053802603440058ed5034a21cc7b1872d0ea622ec1b8886710a61d3c02981a9132607ac6538cb709ce5bbcb00839fa4264ad4161c12920ed07ae396875306e206a434a88c1110a157c56681eb2dde1e2a0f5c695159a0e7c2598c7483531a5465d8acd195d014e3a78c9113263234b7796011045002e16181a90d2a069400980d100160ff43968753117246241b8965b2f6a5b22005c72d0ea622ec44088c10e9e0dd41b8965b163e2a7c473954d125e1a7c34c855f1c0e002c34b8abf073e0f1420184ad096a0d748938053250a22840f542c38352034439682c300250ff62cc8695231e5f1c25f42c386ea0dc4b128a9f24a219820d4c0d1034a004c439872d0ea60dc40a3921b0b421a5445c9189198a0b0c4c297b5097e33220d2c1a5035256dc71841a981a20694adb81a9002507fe049808f056d06a61c3872d0ea622ec1ba872120d2225c58f83710abe23a40ff8a9b24720efca858abf0c124ca40d496c8870f3b54b1241a5870e0694718438781a2004c1c3868d07fa16647c6897b053a134c77693d50e1e) (ReplayFast.packedGroup 6 0x454eab8937f0de117c63f8937f0be12ace1bc8ab2a29f509c38c8eae9f573ebc1254eef8b2a1a1c2298eef2b1e4a343868717234a3eaa8a2c70f06d9450634c892e8f2b1c8443a8613254a0a34a9f897b1ba6335c171942730ca3b4c8c387949b070a9c1244b95917622e443391891781264e884899288bb116c22e4b7181ae03141854b339aae2ccc5b882f11729355e6c193fb1aad44fe34a8304a0fb036c96d4fcbaad60da240bc019102d363e081830a9b070bd4a004d71893a1b6a69bc31d23f924064bf83791201295e04991f514ad17de69b8d491ae2360c6ac907d1b1d08be144822e834b06942fb84171f9544f6a7392d306cd38fe2d38e3e9827386c0198245182518ee3498617048618ea893c71723ae27aa88bd4b307fe36a2414c74d1051445638f964a8a43166c0a083e90a4144462cb86008f231e4478c91c29f0f0c747c34ecf8d165d9c76795f9235544363a5950b2f2e49fc02e8f7aa1fb0efc3d350f58bd651e4b7650e7a38a04f285dc6350c6e017480050b3a33a4a9a1ecc3d907da30aa728c6a11ca1366e6cd847aa11f0c148664ed98d063b62546cc0d02622a3242ad5911c720efc21f8854a11708ec11c8bbaa10b08ecbf24ebd84323af4333508192e20d3c1df82d12db656427fcc2f505da2f2a59ec1ef04762cf242fc4f110be3fe259ec1ef047a2cf2414c31d2c0d05162cf814510524ce2687c2411a1e0fac0a28520a0bf417c6694da7863241146d3473589ca1cd4a8f507d8aba1cbc1fa85a924011fbe8e587ef08f941de30f908a999f360c1b88ccea0cf32f4b058c92a08b0c641c789de95c31674570875ca07b50646fd8eab20ce43d40ef9014a0631a1ca0c845315f140ae1eb80baa0535d449f64b118e4e2c42747c6251d1d409eb6281ee9f0f13f47c3502589f600ca810c2892f05407e34a8353072a314c8ce910c9deb4d2c2ce91e887c302bc1f08ef4a01f1c3c08a4fff802e00ac1f896489fb3035c06c86dc9fa31ad45c78aaf0efa07948ce496f92fe157c4b745b78b3258f42db80dc87af1a1cb4783d71d493efe3a7835d00263cd44d143d78d0e0f5c228804a9f5f168405696609f5b1684056965e9f571a1c8df867926da029c80a4fa9831e0db257ccaf90cf13e9e2288032850f02c434385a1042e25c41a7948b036e0a1c14596db02320c2ca8d956508fd3e7e56e837106ad3e6e34385a12cca3bba7c7c4f923153dfe1df8428836b063c09c81b49eef1a1c226849d00953d764f58808838f3b340e34f5b827e5c5a777c4531d313b6650886f09d9b00c4b4d453989da14e2752cecd1ba137d68a1864121cd0ea6b8382d91959004e00580131c621d940e590fd157d072e343828d1a1a02bc054897b011e335c6e9986516621b2c226867c8027002c1d481cb0025379e1468f9d1a1a25ec04780af19ae374c48e8df483975b24396875311821e6c7188ae9051a25ec6f1918d0dca0df417289df03960daa6f1ce310d2e1a842f78abe9a430de41b88aaa9227310c1ba8a908753002c71883a926ca0a3447c93670726113448943a99c623b647778de306e238c476c8eef1a42378c858800b0e4616746f3837d2d923e8c2d383a89bcf0a344bd953913be0dac37581ca9bc758343a988b923125b240058de30142002c6308de71885378e00580a118c534867778ed91c62002c5098d210ea622ec461887b1d4a5b246908753117246241b8800b07525a942d394131bc63e8a752c86710a6593c00580a118c631746308ea515253bbe76c800b1d8a38c2776c0af07e13b660058e310b320a347c695610e1e2b1a769c28d158d3b361498dd280bf168c02f4ec58b264c4c43a4eb78d2a164c22986d70e1a1c2c2c393b91bf6077c35c8a11233a4a1a6d6c0af07c2519a5e0d4131b5a54ea43ac4531d5e236438b887495072f041bc8a8317813a9e5528caf192232ec752c55f1d1b4794a7b819d28a536f66fd94190d2e36f272dc28d0bde1b245634e3f8b522baa71dc3c719e102861ba80a09c4f1a5c2f74e2184aa330270bcb490e8e1b2c3be956f0b863efa0adc74702b5243e3a38b490d6a4d944874e138c323dfa487c395121e1df2581cb0306f232d232ec6970cb938365df837b1531178e25685e2870354241c04e09805e47ba002c273000908be30e822e9bf31c8cba94abb8e462aea4bdc61f12f5090627a8240880f101c3ac490f8d1e243a475c59b2079178e2d185e290f3009c97b487591d621e443a423f8e3e08fa002c485000937de2d1907c839702440e54df581f23e7a1b2c5bf06c923e614692b911f129de1bc8a769bd308ecb494ddb8e46376a6f3d6712826378e1be86972a71376e3449472824f0d2411c823b024d2c5658a8379199137667828f1504e23a1a6eac091012a162a6dcc1ef04762ea26dbd033202d36d690d8e309b1b361c9d98d8c9727338480a425f84be2e4a6d8c0e7256136b634b97789b571d1c18c8da7871e55bca0f902e9b4713c47ff4b21871e20e209ec717027a4ce21fec6a116410f6e1f783db07f90c6e60c8442845f0c6c1174da18bba52d425486f49b33486c6994d9784fe076a6bed0db04de43ea5c6c685171935be93c8c909aab127497e4d4f8d2657525e0cbc106f62a6a69fc6b5120d2f0e1bd8379178534ce69985632ed534f62298eae9a7722548424d339932)))) (q (q (ReplayFast.packedGroup 6 0x31ac65784e70fda0dcc1878bcb07c22bc41f983ff1986190c1288697204e41e49e0837d00663e8c27e919897531e3c6488561078e1d5c45d888110a655348568d6e8b6b100c3a4898719762ea465784f90b692ea666289871976100c7df8af18f1e3244b78947b0b4616fc38d8cdb289a4aa24c3c987199a4a54461887b1176219c429878f1922157c6358b2f15e2336c1b98bcb17520efc6b784f920621c2c36b4ba98f1e32442af85e117523e3c7534af198d61e3c6488ccd252a22ec43388530abe41bc6b783bf06e62ef45e549878f1e32442af87571176214c597861917ce0efc6b784f9130e2bc25f3cb2f0f1e32442af87571176219c429874f024e2ef65748ba9873e02c4a338cae965f1e3c648855f198a1d5c45d8897110207bc30395072a9608c41df8ae9187a4602591c4e717292bc66de8cda95c31a5c9524ad59c0e07ba4e5c37515490d8630383608f1f272c662878f0e46268a4e5c78f0d2215fa059d70301665c34570478f8b3a1c8c8d9878e93330e54ab7868d072e2c8a49ecaf107ea2b52499d43f24c62e0a1cfc4e7073d0ec639483b10c892326075949900762322406cba917551d4605582b488331d4476d91550832457c3b591628f4f5d6c86345478b2a203229ac69905ea151a093c3050492008c8c0812706ee43340a7c2f105de2d1a093c0232302485cbc58249060a2ca409390cd05ea2ee45f393d30a6a15640a7921b1aad14d6af78beb1772405c30c93d317ce1d5c7c288bb11861c04433969310f60efc7df8f9b1d522f943d38b950b46272c57241278f0a5e2c2cc921700462ca4af781270dfe0dc49e9812915125e24101959317ca139c49e8fbf126614d249ec0232f160924311856121b124ce18c893d09b62fcc9548c0911be5f046ab45358046460a093c24900462ca45dc8ff9211d008e8c08e2500460bd459440238a6a38948c092172f162ef44cc8b29047224cc59797d514921ca43968727178e2674b978e3100463c3c0934b2f895a0c14bc59181242e14d45de8b29047224cc4cc8df70692166425f972f25525ca4be486a111821a5c59e8a890ffe18644a0825104f601c4bcd9119084e2cba6fbd217165214d4182978b23022ef44cc84b3165e4d2c842855f22312ef61b88e248a6b38941b88b292f161cac1829181149212b4b9f86970a6a485c11c978b0ab215541a48785177926665a68239177d22d613587432ad920a605d8a788f27447c7e3827521b503460688fd48d7737dc3c9977481a30f7c35d80d0904f129c24e84328d7700a4c1c91b481a303440278f748ba734d483c45699402333a0acc027005a209a068c3df068e104c63490031052056400580d12b76573c8de842f0ba604242919135226241d485485e9038215a22e9c42f0d16009c7f240d1868e400c634808102b2009c27e86bb0a46419cc02874501a222d49dd8549146a47642e985d1085e0aec898912d09063d7c4cc82089ebf41d47af817ea0cf483c1a386bb200620a4634800b20cd15a62b4814c9ebf0464854909301e23d7a5d4c6a10d362ea2833ccb9231d400e0178027068e013c80184011fd61d340b08c2b06b2020469a5059a0b2421c8b990c3202645c40e789218bca2482801c02d02b24f625a7cb7306e22d3a50ac0c705ae2852419c4a90ef64a6a415c061084a03a492681368fc700641909427016512f61d9849f2396474c25e891725ca066225ec3b3093e474ca3191cb012a00b400c81250246152441584bc8f9726cc8e889ae801f50f43d987cb01ce142c993800f106516c62a191ca81df03bc9784533821614cc2d89002826f00f409b42e786ae419a0fbc7e305ce07da1fbc8370f9e0fdc007814ca3870a9469d41c7a9fa071a1aac3552f393b0e76187669d7b181c058945d095a3af28d5c5a31f4546969ee9030a20b4674882518f8da644ea406c1911019462e7cd80baa10318ac314823121014566ac883bf22b1460e124908e9c730e3ca8b4bfb86f229d24ccce39020a38e45fd83df09c1210e23488428dd7567c37593611f5e26627d6c2890526043a6c9c2850569134634a84d11f5a4f7a22ac19708a92b3e63a8379159d1fc66c98c7502622b3a28bc5170fe136c689894c5225a36c47fd42c389ce20f445d885310ce612416191dea2ef16a4acc8cd29377126c4dd41138e52044c94a510981164d7a7bacf752e79422e0cf8ffa951b2a345e64bdb84923c145a0cbdb1681091e02c824697b7422c5ed96951799422e5d28bdb185d135688284d5220d20c60158831037136663a78d992c0140be7b1838f2dd25b4c496818f162640bc149828901752c4e1f68b132f0d40be3488f752f1a3742483c2d9120d210e309953f0e4221d414693db1d5e210c6e98cd711ee509cc328e5b230e384a6b4c733066235a49104f898c221cf4b9195e101b60b84204962291f340bc23488f89f07002cb6a81da9ef741143ca4b9b8e96184493992eb2e7a0fb4b918f7b11490bb661182ed17352436146890c95cf09141218032883b10747c448ff91fe2b9a76cd40b14c93a3e8898fb704e643b2137c2bf04de3e0a3f9c20d0fe609bc6ca4e259d1e6174632823717d138162a5854d09f2441a597d08b165d34461b89176973b389468882551739264e4c991091c0913262648ed8a2d70924390868b022a02ec10f97d918d1) (q (ReplayFast.packedGroup 6 0x1bcc6aa86f88ba7247478d94fb0ba522ae1b88d6c8f2b4af423487948e072f5468a46fd84aa43da1cfcd352e6d0e6e4298867073d0e5ea608c6315c20e6c37e8ad7196a318c1cb8cb729821d940f78b1f29825b4c14496e9063225fc2d0892d1a1e476c0c78ca71d962bc42738c771b32537a37ecad7196a1bf47df8cbc8dfb53046319115163d19a645593f6873732fc631839b1976530433481ef163e08cc4e58cb48cd30e5c65b86690d2e1b241cd8cbb18c6530458f823301620a1c1468cb516a24c3c11882f52db64562334c397196e17bca60439ba9820e5c65b8a1318c607bc1cd8c770cd232f44cc8ecb2c021bf458f95b7196919a638f983514d90e6e631839b2dfa2c7a1cdc97f29820e5c65b89e1197e1c0c64c873103de0e6c65a860718c619a465e470383de0e6c65a860712fe53041cb8cb713c232fc631920f197a1c9c334d2a92c5a2b5445d8231077e225c61e96ae87370e5c65b94c112fe386c7fa839b1932280c0b084fd25fd0e6e1cb8cb729821a3cb5f8ecb2a160efc4bf89e1197e28349918cbc872f18fc6318397197e0e6c65e8b5f117246243348c4d27ee1a5ca60800b254a3efc65a4669a9821c0c65d868f0c7e0e6c1cb8cbd16be22ec44b8cbf18c619a40f78b2f231a1a5ca60897f06320a3495293db284e32d438b870b0e2257bc11882b7163e063c05588088cd318243558669231a09fca4647038c7e0e6c1cb8cbd16be22e48c488bb112e32fcb218b2f06325cd40f7439b872e32fc31f8c63161232ec38189252c863134597831903de5cd444b88a70736075a381cb6711aa1e6c1cb8b09197618fc631870303de370c0eb4703997e318c597870296cf2c2465d8397197e318ca608c4d16ce32d411996ae96cf0dfc46a879b11a22204a608a332b7208c41df8daf163d2cbea608b2b86fa5cda584d4c1072e32fc63187592aa22d4438a8711189a189c557c1ef136f616c7694397ab5632f43948753117622044db8cbb29821a3c4bf8a6d0466592c2d080b1196a000415c86051f7e08c41cb499998c653044ca8b1e872f0e543a3862d2a0e0efc0f786b5155e3f444cc8397089a2ad2570ccbd222a5aba56bd4c1046629b24dfc2331ef526dead58cbd136e32d43948c6329822d4417a80212e7e2b840f749b7a98256ac65e92952bde23041188695039645040f747a78e76369a3cec2490f4d1c0e85e8b508d970e3c905444385fe364a08dc11b0e3208cc1f484428ce750b45d942f185de0bc45bf4667975620349f145f9a4e6304a193c23b0c62544419345b982623b2a2dbc335103621fa108c23b1102520a103c6a12e51075ec0e86e482571e740eb812a83fb3eec74341d783fa075c103821103ae541436089b6840f19cc2dc858f040e1c0a108c1d70ce616e42c78781040f1c4c4df41d79ec654142dc858f03ae58643c0878326e61c4c34b858720c210fca4b81d3040e1b2c78485b70bf212b40058ccf2e32002c1088d251a2e199a2fcd61906b916de2dc858f0bf1075e10395050b72163c0eb8d730bf1075e0eb83910e061c4c2db4abd80165e2a535c0b723911b76a4990188d734afca3f95b88c4f1aac4e48a3f27ed174e85386f28b9b4fd431b45c5a126422c85445899fde3fc41388f6489af0c6431344d5957a4b7437a4455a05a1bc2227c5c5072a29aa225c0cd019e1b72155c2630ba502de1558593016e028a1dcd11321da41ec85b91431f623eda1a4c72124310a564ce8b45165608f45b3422dae5e2e9c6188237199108ae1a481ed1c49028e11580a30d1a0aac1168e30851f1d9c0cac70f06cd028e346859308a62b5c81a8def1be24db433e8455032a1c5c35c8a11233a161c05184d4845b06448a296a28457135c229822b0b0659e2115c68d0556135c2298295051e08ac0499679077208b42698bde87731a342e7919d0de21dec1b4422d8556135c22985930d1a113cb3c83b9052a08b411590710896173437c92cf16125e4ca778588961308b4115801b0b2653bc5c185dd01f2332c45292a68b9b0aac26b84530d1a59e414a828f0456024ca77919c852b0a54ba0961c89af1a342c987670e1a3a6471882ab8d1a164c58484d7251a5c7c3b3951500020aac15c82b301520a1480a919d0de90aae26b868d0b261d9c3868e992e3e545443a928d16125ad42e68285055644122e6c0010e1e545434682b506ce02a451186f5098a34d40058f5689af2c2434685930b06112c59787670e1e0004a77836906da2cdc05484d70b992cbe584844f0896160c04a868d005a00641908f7929de0db459b8ab501520ae42c9971f2b3d2c262c98dd510ea59e42c9868d2565173634682b505724a9c1448a268a231a3c0c885951f1a5ba44c0870f0002173428892ad1662471c58486f495e33eb414284d093971a6c2d086951d79261e2f781ee907b171c9ff478fab3a1dac6fa40e381c60394850464384aa16d61ae90e4804b4604012823315d10b0e2c99403004906ae34881aa804b1e3c6488cc50b6a32842aa872b107a22ec440889715d20b0c0f7891900490b0e3218cbb15d23bbc161464395d20b0c7cd8b2e858731ac2da8ca10f1e32442aa8caf06e62f2c16189ca8b6b33144c38cbb17522ebc2da8ccd252a33144c38cbb17522ebc2da8ccd0c0a1ca43c78c91132e230445c88851f7e166425f8cdb08ae) (ReplayFast.packedGroup 6 0x2b425683d700963dfcbc440ad8dc6201c2f5404b8b421a1c025847f015a045a26dc2971c6112c65d5837b0c4a157c2ac8563094612c454b934b153112c65d5855f052e12c490d978889632eac2ac975e880b1a3495143ff86ea239a1f4c093012a03340678fe887c72aec1f143e5a0d60aca1f1d5ab06970d2c011800a8697486c7ab4349a59a0ae218ecf570447004c26141a9925254bc4d840e981d2231a011c023063a0c640d48349296610143a684f10e46088ca7e959f0f6e368a1a4d3cb296612943919579081506a6a59815f00460c7418c80270e9a13c439192ff07fe1b32011c15f09e24d2c34a8661266e0fac0ff83190e9a13c42a595490756496c2788723004606a218ec3192aaa0c740af91a6863b0c7418c95550c2e13c43a6943b07c651c4227869d02d65f7c0659116863b0c64aaa861709e20d2208bc0951f4d009e18c81172aaa184c31086890e9a13c4391815f2872486c30e802707ca092c0ff8808822f555430f862129f636a2013c74d02c2136c27e854900463e1c0178019004e00b451a83e90856045c3b08763063a12c423d834b2ad205f21a5c7630ec23e1c01784b108f6077c01380a901ba0e2c0c9431d822e1c2c0b0874d004e00b427e92ff00463e1c2a481df063a13ec1b194a31d560d2c3bd8e43253913ee38587610e9a3b9c1ac411782c213f401181170e9a136c2a4959f02c213f497f8f87228e1a1c01380190e9a00b41f481df063a47e4aa884fb024e097c83c8af50b8513ee3438b0a89b710b451a411789b63f52011c02f004e00b46d48023102e136c29040238046045c26dc7210c66432a08bc02d0032092c011c1610e9a28d4aa8842d09fa3c8c2a48027005a00647fe80230232136c0ba85b91faa104c0b0831d021200b4291907903ca16ec093829720c642747c985c3038203a445b82d5203216244274023805a009c0178da9023213f40b0831d00321d34194823109f605dc1ad8175146a045c25285211ffa3f542dc907903ca16ec1a580230b860b5406e80df0c8a509c69b46459e2a3d64aca8e868b871a5415c8cf501522cda2ddc1610e9a28d4252829d0b7602dc91b45bb8ef6501a2dcc33b29ce413a290c02f0032229470444fb8462136a1a4c34925cd136e18e8161005e006401680271b521d3451a92e708062292233c72107b218cc8004353b07a0e541a9919d14da407c80b444fb07a0f9e1ef83e70c722c821f3c38f07ce18448a843e787ce057cb7787472b0a006c88e877e87cf0f9c1ff84fb28f50f9e39090cb185600cc10e907887ab408405d41b987ce0f546158721080618442d981b887e342d45c743e9880228d4812854a8687148c11385a916010cde67995af0f250cae16c95af05650c9e25288a285f30a241b3405787e2015c36842f780ca1eea140c3110e6e206c4378fe1066a191c2718149206d002612a83110e6e181411d95dd10fe222440d886f10020cc419a864502ae09dc0e682cf0d460bdc00442418572013c3e241a186220c9a0a1c5b9160904be57a8e5e816704bc0a1800b016604ac3a38b490632297cb7487a10b861e440a088ea816704bc0a180b30f0a04bc0a1832b025e050c819855b09860a044e240b3825e050c2cb81470e4e4aa445d88b91102506c05993511c0e0be4a8383bf06463dcca38973127e225d40d09760816704bc0598142828f44a46ad40b386861484059412f8482155457f800b028609042aa855b07d258941018337089e051c86298511a4e0dc4097444f97ae2c3a19bd3570632128c3a387a10b750906a0d8143066e080c2cd85fb0b4609042338371111e113c5874467825e3294227d8512bc62c92120c143066e166c10185fb0c02002ca79844f0482262c09742418016050c1b88241111d0cde54083e92c4a4d442b08e2d0503002c9ab81430b320a0419b824085031a54b1081432d921c9c18a8e0715d20efc05b828087d30fa423384db06f20dc455c44db87d24fac233c3e90aaa58921f4c3e9028617f423381ef2576051c012446787d2050c2fe84db08ce0dc456644db86e245f2233c14706e22c3a1f4c1430b362894233814329e6050c2cd85fd0016090626d8daa8287050c7cf41f986e22b720a1cbd5001502ce2ce824103f20fa434881431ee602ca540ce0d06ee2a0227ac4f709ea2b9c9404bd5a02e2f540a0962126ae2f7c5748be7051233e25f3c31906ce5b4c5ac837d2d9246ac9974bdf82820c645ef83672da60df4bc096c897bf05049ab81430e4609fc14481db1b5227ac4ff8abe97ab3b446888d3297271d1cb74838f2da6297c0ef8b930efd051e95488c111721e6c8c48146960316945804bcbad2e46fa5dec2ff0d861bca5d9c371072d2eae1bb83969753541c0f74b7f9af6331a5b3d2731d992d462a8905e897f166c25f4b2fab8254c4be649bf90de055a421c9bf10852c7e17a97c89613184cb8d4af186f22d1a570d44323152b5e3639056919309d446440ef838603ba0acc01902b12b56377913e8c3b186483b459f8b3e343a09bc425026d16ce30e85b294db1a0c82e43879a0a0e1a51ec02519b11b1e3638e8a84db1c8413642818d1a0a02506c33919fd19c630c867083d71a340f54a0386e228f2418c6110e421a4c70d85cd1a3e06e418c88309333268cb688d2e802b00ec00a826e92ff0c7c67a4925854e))) (q (ReplayFast.packedGroup 6 0x20ec4d79134801f61548918083009a40fca928ffb082a003c89a42f7802612048918ffb093e129c2528499225a44ec89c9131074e039ca1e87af104a20bc22391f506c644840e8838905ee0ca416c90e487ff1d24abe43d99f323edc3208fc6839f43e4877848d21f241b484f90ed207243cc0e785e70a650e0e3a1873b199e1d1c38a835d236e54ba1b2c37911fd0b0e34c8c3a83c3333c5ce87030b4a076e684952f172d05166a08d4b252e350a096d48304aa16da074c49b1a51038e26f868f01522f2a05cc5a10d0e08cca9b897100021baa05ac9c9111a221444b88d52e69022e1cd885510ee4fe2043c0e901c63fb2032c06500c209ea042cb7b1905004e0098373028a021445d80b50ea61ca44c4872b0eae4aa4043808b12b225141b2894d0abe158c4a18383127d022e05a8087208a051404288bb0116004a05ac0b5028a021445d9637255226d205ac145010a22ec94a8989010e1d94b1b8558811b072c6f3408ba55212c2042c0b501720214433808700260514045839707fe486c2a38973022e25e2045cddb010d0226343844d1eee19e2042c08910ce004c2c48087010a21d2044c0130116004c1b98931011a022443393c31296021c1bc8f9b11c1022e1b98942810f021c0a2800b0112023404593d71132227445e887d10da4aa43a987572a9602cc1df8661025a187450793c308ae0782096c14500260dc44b6855f072d021e043808b9cc6004a043c087028a022c44c88bd25521d4c3ab8a4b0e5202cc4c481452dde3b544fd8561141d022e0438013011604b4258408b828a002c04381db13121d2c044808d0116291452d8611255222ec433831929360b0c51793c30aee28249328a208587051427c81ab21ba28844828a09284a0b0a045c1450016021c0ed8989011a022c27e86030df61d4c45d886709fe0f6434b866a89ff02240468a4b016e28ac9e18577140a594450c44fd811a022c33643d98d1a0514005874b010a1c8430897972a161734465915b07b2119c93090050c3e182c37b41db811a022caf94087828a002c1c784fd0e42021c4c486451176225c0a28013011613fc1b981db12a6253c2e1876689ff13fc046808b2be6294a27fc145001617f452a956f06a6213434b89dd2c42023404585ea89fb021c4c486451176225c0a2800b011a022c5218609071e45d433743518512449a043c14500160e3c04386451176004c27e801306e2225c0a2800b03de4fbc34b915a81730dc400940b589fe004a043c3510b92051400580b906a20fcc2a780b30c8a22e442c8149016a4764b698087145628643958538810f023404392812596401a1a8c1450632002a05cc1450a9e02cc32288bb001619c434e8319016b05140058089011a02d41a08f35212644b42c28922816b051400592410e8e0d445c3816f028a004c0058329016a02e4043808b2206403487b8fc126b24b2c1839283219919c60a2800b06321726920814500165dcc3fb956e8a9f191445d814500161d1c0af8319071e41e492086710d3a17242a787f70c1d1a7643380130b130dc42c446718e4652cc27889228c8b0514009800b0e9e1d4c3ab87290166262430e83190c8a19c4932903a8ce3004c0a28c79230a28e2322c145089e0e0c51c855f1409187e046808b23b2440230ec14500161d5c78780b28c2f08ec4a445eb8c1219ba2c4c089011a16222e1c8670b86164c51645c3811202349e1857509da281c1f18a1c8b77210c369458992da4f0c4bc401392ca57a400985c2825b0514046808b2e11004e009812d13d20514046808b0b7622ec45c8897231217ac4f8942313c65cdc1be918d2c8616222f5c5bb1176225c4338013025a27a40a280850112023418c90452da624b44f18f83051227349eb8989278627644e09127293516ee0a28013010a1d5c954875313e21cac4e384bf0046274c2af89c080272594af481450016004c4ec846906f223c2009c145134a1cb40058089011a004c3a988bb10ce151c4e693c30aea2704276921b138d04b60a285eb0bfa27647df89650bd616ec478859b010a04b434183771276515c807870b0002293c9d889df014a34d2096c9650bd617f44ec85e10b7623c40a28089011a278c1bb93d71276226444e8995117a21b44e092a9278604b22f5c6170c3a27642f589648c3b16ec47889650466246c11b893a8c2f185c4f1861d13b216ec478823301751876a83945b27ad185e4e985bb11e2051430b89d91f7e012c49d831902b6151c4ef89f1139a0df4b58461792ca16ec47884692bd117ae11d891a8b735ba42bc8a5e828b05142dc85c391e216ee1bc89648b7305141b883fe8b13389c4c44145828a266c0a2837113d905160a289d08ab324dc1bb895e8a431c741b490af024a140a27fc3732bd224c227ec371130513ee0f28f7089b719c475744b186e226820a2c911184104b64e689f10256274a08bd3cd22f2061c21f914e8097012c91784db022e486c0258117003e0a5c05d814506ee04b47d1837d09620da418c8fbe89630a5c08b8377072e012c00f80bb028a061cbb093cd27d9051627984ff032236940a28cd6822f3efc1b9804b06ee0e5c1bd8297152631bc62e92a9202e3e6c18c902880970ddc26d8bab09620a5c80b837312ce0a5c3ab88c310f623043cd874f1f7e1d1c0ad838f2da65ba451e8293031e) (q (ReplayFast.packedGroup 6 0x10c40b1c44f024d05660b187530e564aa40ac9129162105660b181590ea64aa40f5829d04f21ca4c288ac8853b1a0c0ac86190d664d3426993d5053a1b1c202898d170107ae0ac838102c605640f5827884c70c641c5826320f107ae18c9509016e166426993d503d60a7431785bd01ee0aac55342798ea61ca43ab92a91b762d7c2b083771bbe008c61b416382b21d5c78783e682b305640b1875702b602ca0b1c75702b202cc3a987290e564aa46e48a291c161acc4658cf882b31d5c1a983eb004605642b194c082b30d4c0ac83eb0ea61ca4954816306a60fac0ac80232dde5fe20b1cdbb14a23b3a0acc3eb00461d5c3a987292552058c2b1827902b230dc0258e4a84f334bc0258bfe82c738d40258c2c82b313c4391930108064bfc2d9827902b2058c1fb80cf2a06176a1fbc4f1216a10f436795d287d71d5c3a9872925521d3c6ce92f302be100c97f85b32de213e429e929d01963ff426788fc87cf02cc9b28e1709be29b21ebc56329a9053e14b81270e421d1c0a783eb072e0f9c460879b0dca1ba434b84ad0966405c71897f906320e3cc1e8613284224b422783d70a410f9e1cb87572046158c1b9896718be0f9c62d43eb86e6053c1f587530e563c3c62f43eb8e8e23043cd8e390dc90c6e390831a8027004c41543df802628da1e7c01324d10f1600991488787004c40243a5802641ca1c4c0130f7d0bde009927a817f004c05f42f180261f0a007c00f1e610bb633982f117e60bd45a142eb8e96571436c86528563448c9d7912a85470fac4f5427984c61afa120c6d31ae2127422c857c846f17f4b8f85b91725076e0ed8cce845312a4600421189f210042e3854483ef2adc06d80c92975077635586b883a70f3c25a966c83675b3c54d41a383ba077cb0c417f8c4a545204fc769013d05b6a92824082bb1a345f8410dae1632a204fd5ab0971018e1768d64808f12e40238063013d03f62fe901680fb16fc9ea406382da018c119815d02da018c1198baf14625bbc1ef88430c76002c3a3838f063244f426b406382da128c0318caf00fa387a031c10d0016018c07e416d82da128cbe7810d2fc6043c541410d8e9e48540ad82291f7e0d74086416da3021c84c1a815d959e47fc2b2410d9a163874a978b9881fb5b4cc1e8319071e27841518b9280c71d1c1c790452da660f4787956f04fe02cc34b87571176225c03189e129ce614426b40639c3e608c71440478972011c03180fd021a057449c96cf08d2002c2278b9282bb011c3498721022a5b3a09ac00b0e8e2d241c783192dd255bc26b91870c9a36aa086c4b900c603f4023970b0946011c03ecfbf2da60a1414496e906320e3cbaa807d2d9d03f625c809fab56359a03ed1db031e1342031c4b900c60ddc023406389722b8c023d5ab18ea32c4b6b8a9b008e018c3ab90230abe325c9a58c8680c732c4c038c8727da22ec44086df0d2a02c41198e3d19521c04840404d87aa3742023d6d71536118c1cb4043afa25eec5f2403f84aa084411d8278806b2c4c1e2942a801f011475a4007838a069c459803f06e64b0a001d5251ff6003c06280c901be040407f80fd2262442c023807d009a05a401a8013215241d40e08063226a17a47fd8f350006066c2e28f19097a15ac8968483000e1f9442587bd2bb60bac8dd4007908e1ec422280071fa5000e0e0939b1fc6000c02187e722461f4c739852302990136007807d008e03f485480ff0202549481f804d056205fc7fd903f27521ed43f49131226a17a488d81c522724e4c2d89123084236c2023d12b001e0404898848501fa42a407f910b01be549403e91350bd2106c5b6804702d241d42968cd503820fdc0fb4047a15217a48858ffb207e013415893a90f6a1ee43f48835008e0bd43d6404da2163fec01ac297054a54b496490ce801f020cc2a804d224640fc0079139006a44ac89a83a50a16105c3e5813520ea05b48544035801e44e4041804d00326154a92809f033600d204fd123207e44d42858ffb1e6a027c0b6907513661f4442392591f42424c0e98199097a15ac89683a7091a111204fd03f226a3fec85481c5124100d60078083009a1f0401a801d002e549404f840b0812026c89a90cf1ff618fc87287f3221644e408690a902fe07142f2815d27362e0c87f410d95a605b416b9368801f020c026903f30aa448c3e090cf003a006400b801b2a4a068c007810d036644ac99d854324b653a46d1907502fe44d431f86390136042c569820321ca4c9c15d9601154608343e3823b211906ce3e0952530aa020c00c801d009a068c086903f2246433c89a850b082e12ec5b68c71046e08ec5fa95831a5d068e81f91231ff6066c15881a302da0764849913520ea066448b856b0af244b40d9912b082e14b44bb41b3a6764e542e5410d8026020c026903f30aa448c3e090cf006a007400b801b001e043489584090a86496c6d19075226a18e404d80630216142c9938adf21ca2b2c3e3820d07861e1a086c0830036005cc2a9123009a40fc89a8cf925e9003e252849b2256003c898409f8106013481f9855224654940cd809f212606cc086816d040644d425d9075264e1f1c3e781110a461d7c6c8409f8336036c041985522461f048678035002e54947fd82f72256003c89880e922720e243d9809f1f2e0a5c181910a8713) (ReplayFast.packedGroup 6 0x8cc08d82091202073c1c080732182107485c856d008d01ce1c2916920fe45748048fbd091601ca1c2ccb30bce45944764381a13242442f39094835706ac3bb85d90de10d4e89986930c6e2ef42fe924106a61e0c3c086c1260a06aa1a9d7550d26173431b85fd19c20ce45b38c7e867303a40ef89ee86371bcc3bf8cfb0ef90bce39085931f190bc601188e2853b0a745a342eb98ae09545ad417b8f8208240bd42db816e29acb3c90af089253bca8c8afa858f22e48c488bb112e2afcb6497352c4105ce820917f02e6082474e8fca85570c04c15426f9aa60dc464e41eb8bce07aa11bc2370bfa0d4a136c371010908be117861106324d5c390826d2a7e40020a2c0f3090e07441784085afce021418d8d40810b0bac1038d49004622ec44097e72c4a02c404283bf0c62552c1188d0d1a8902161558d4705d6081c6a4802311821e6c45d88812fce02146a195911b5e12b411886e32a0e0b6a042d7890556351c04286991a8a05141638d40810b02146a48207aaa20baa042c26f1a960bac19482ab1a8e26f4042918d11820df43cd8319040e2f844ef83671b2e3512103d6ff03a2081cb9282c105e6121c178426f86723524394833904de352219cc63f05d60aac7c8838084df0aac6a3973f06720bac1558d47208a3e0c6a2414585d60ca41558d470c0a31741c28d4900461ca4af7930306ee23043cd814507621b9437180f304de0afc3ea4145828a352c62e82ab1a8e0bac1bb8be10d3241146a24385828a352c17583850d2e1b2a1c2c1451a960bac1558d470c7e2dbc59783818f4e2f820a2c2ab1a8e189431f8769070a0e040a28b6e870b0aac6a3872f0d4253446f08b6e87030aac6a386a107020e1437143818556351c35083810dca0e16453888118ba5b8c5b74381890e07441758329137a0b0407982f1870a0bc218dc2332c490bae18d8d49025b0bac0964339afa62f82175c31b05d6352218dd7890e3e592cb1243138c22241c32a42eb85d6002a096cfbf1a810026188873704aa002411d96e3251e04b443f8531137d0b6e34b85ef1a890aae5b783131a820b6c1554313ab6e5892175d789058f11a4b1242ab858e0aac7df8d4913a25892155c2ab1a861814aa895ed1a910b1e1638b6e85b708ec62e42c7858e35242fe8d410556350cbcc8c5c858f5e24347871f022a5892155c9c30556263c3479788855731741558d4514263f72155d7891a9631741638d410c0e4c8c155962d1a910b1e32f89c310624c8c6a4814700150aae11d8b6e83b70d740ed429da7ca310a13ed5ab06ba2e148728ccf0e0609544728d0884f3078406e8e110de60b543bf40ef83860b0407787e9017d091e22a86f283cf4c84c2b863c83c31b0489b937c81fb058c07e41ab8e861cec66787470e8a0d74ab18a0121ca1dd40f0913882c74af435a8e811a7e184c0f3889122d6058c0d541e7ae22079c69f8613257a1c840d5874507da0a4c7b641ab82b64af435a8e8106ba34fc750917b2e2243ac2b4815b0c261d3c345835d0ca2524c1894163a57a1ad469f86130d1617f439087451e260d4c3be82db1fa20d741af92051bf25c3c18d853e828f051c1bb87210c221d2c18c871d02c606ac9ab822f224d06ae0b18785202e058c342857f1c61058e13e85990e9609b40a382790e42184418c871d09c6008c45d885302c62f841bc850d14f60efc0d5936f04065ce4123427d84da1c843068e3084db1d2c308953f26ae1c8418c822f200a09e4b7781471ec609b2117c243045d09b6349823306360c640118b9304fa09b414e82ab06f22b645758e3f28990aae1bc8aec853b0de4579426d84665b242ea823304da0de41a1426d8e561c8418c871d09c6008c45c8859231214dc87887712b9205241f9837d0d2e0d641b4812504da16bc1a3841884fb175471685f32dce414c60487f084f35bbc3a780b3257a09e413e8d91128e17f4421427d84f202cc95e87210c221d2c18c871d2dde13d416396ef04f202cc95e87210c221d2c18c871d09ea051c886829d285608c4342802311821e6c3ff86230166156c599827d04ee109c128865d0dcd0a765d7855b182909e61bb814682c70dc40a3c6912716051a0a7cad1308a184439091d7224e27fc86b4147828e610c7b1874f2dde36440a38025072e1d2c0a78023118621ec460879b071e02b42598bbb046627120a3cf630e9e5bbc6c891352dde1d3c7b183971b221a44308874b0046230c43d926b0b9a2e6c5b3823304865c8c18d8341068e0ce40be949b03d23ccc280975d0bd9008e0b187530e56008c3ab80b3028e02120b1c0850eae008c05987530e560ddc1b8904517c5051e8229760810b1d4c954872b028e008e04280231b6905663a78126810b05643ab808504f2058c82884032de2057cc0282ab072e25bc2af829d2c490aae20196f102be60141bc8371307a438414ec38f0eca098c1ea85d115a63ff4040813f02f909e604281630b7e464ca084159964202120aac5631d9502163a98729255202146c2837116bd02163ab92a902aa02145f685611a7105560aa81590b32100cb32947a82b30554201816302b21a240af96f12b9e16f417541558eae4aa43a781551766157c5eb41b9837254f20b1c16325522b920f5c0f1079d058e78781590eae1d3c0f5816306ee053a0b1c16317f107ae0ac87570e9e))))) (q (q (q (ReplayFast.packedGroup 6 0x22a4372869705861a1c0b2cdfb0cf2192c658415d96b60bbc667887d0ffa220cae082773016331c11894dd03dd04ee09087110e2a04ec0f789df0eee4f6a09dc73b16b61d0c667874718ae14d4636412182761b7c090873b02ba4af442183792da2480a0aec73b02ba0de405d920282bb04843a3873b04662acc1c18bfa8277048439d813b1bca05740b0c6b5254a058a0aec73b000a0c3209dc1210e761d0c66780090e8e1d14392813b1a4a383c18884e502ba3984304870710ae143c1bb9647046630fa0aec73b0e8e34944a48743199e31cc321413b824203f4092c74513ce0012090c73b02422e943a383831a35048609281210e761d0c667874510ca37344c08adb09ca58ea092c73b0e8e1c243068ab282431cec3848379134629d2004c7470e861d1439d8d9105ce104c0908dfd024a333c39c813b147600245c2413b8e761d143a381250e721d0c667813b02ba090c13486431709057609d86930e761d143a381250e721d0c6678b8506ba0caca97413b8e765e2c092c7450e7607e417341218e8a1d1c09080b31f7e08d43ca8162824304ec09281208293001407e41258e8a1cec092413b8e8a1cec1b882e6824b02142a88d5882431d1439d81211c661a2c3a387432eb609f2090cecb0e761d146ff84e50e8e34543a18ccf05ce21945d0411d91de047208fce1507363b2a08dd4fd0d2a07fa02bd65700ad034645f8b34819b554406185fd202e03340618cfd0d16498c07e87cd29ba08849648366819f0d0c1138e3f15e5033606180fd0d161bcc99186f9093a088478d80c30d161bcc37c849d01fa4c8c066934108b231a2066d2fd0cee2ff2061c7211f1a030c3098004818744cc00284611d5d00ae0f08dbf04f1001603980050236034401580c30e320482061ce1b0bfa53bcc2c94b5094a12a4424913c80571c842fe8e1b0056030c38c86112279030e70d86930c6e20c4a7382671b96558a015c093002e00ac06693570186033a08dc01f02364684bd4935c823707642fe811b220e56dc104411b823607642fe85c72f522ad410486f7106247da08dc1d90bfa08a4a5a8a5881a3001403985fd01a202dc2ea40cf8196033c2ee40d1800a01cc349920f02360344a9281e7024a047ca8982b506ba12942a1883125fa348c37b411f87fe01cc002920f0d260344a9281e7024a0ae4005835d0f82333c8fb8a008237046c907800500e6386c349812506ba619c8688183030a091417f811f2bf256dc85241259c361a4c3908124823701cc90780050b46386c349872102360d74092d35706321d344269079217620c4419838b02be1c5c8d38f231faa42d485386f682373dbc0c1800b16d605245ad8b7d0f322ed2002ce1b0d261c84002811b26ae0c6485d87170c2a049457381612a91049670d87210d26046c18c800526ae42ec30886150e2e51047ea915282370014349811b2f2e3f54b2a861522a659ca08fcfb51415046e00280730236544c418811f050a2d9ca89824500e61a4c66b85d31ba5047e00280730236544c4188693124a001412280731c361c845b380c28237091470d872105fe0a9c563871b0e2a1c6489980c307561512061cac70e321c547b68dd301960e62002c0730bfa1a4c06186372266046c090811f24fe1c5439e874b000a0eac20497212666036c37b82a7158d00161ae800b29f618fcb3c86570d2e1af485390e52272000c885912b11d243447d2800518fa2e145d08bb522ee2e5a08fc0c30d2618dc039811f16ce1a4c2e68637124a374a08fc11f0d26030c2e691330c6e01cc48e929b16ce04941cc87cd23ce110a092c0cb19ae174a08fc11b018644cc349863700e61c8418c813b023e57e41d788bf068a0cfcadb90a522ad047e1c6831926ae1a4c2e691330c6e17f43908ae702ba0db40c78125023e04647f9817b060247dc15682b482bb1a4c492863682770c6434980c30c6e01cc49283668243386c0908269063244f2090c6930b9a44cc70d812129420b641b38dd307561a02090c6930c6e0d1c8998e1b0e424d5c18c874b29361edc60c812502420da4960818082374a44061c0730d261c6430880c306ce24947ea95b70e32030c1b382850c221854388871700e61c846f9813b0eb2046a09dc00b016e135a08dc40d1c3617f43498ccf0236091431e83bf07de17dc6c88375127a458208dcccf081a282c7c5835911d20d740ed8bdd1359030e3908f8d2b6e164c08d80d901b61c64a7d8693018642d4378815d1fa9030e08d80730d265a6438887210c221c5c06d8df301b203242fe8209123a554430a87190d26127437c81e72192145c09d8b5916da17cc6c889250185057631988268237184403987191e3653ec34987211f1a4b3c37990a708d618f2039c693177a01cc38c871129f6078408d87810726057208dd4fb0d262ef4a77815c80e70bcc11b800b0d262ef42fe80731fd6490c62983c902360594a54975502bb2ad40ae4165ab7e295c184411b846e3facadf8c530e8a490c3498bbd1c3609942e691330e421e04aac8ccf035209e455a8f6d28b222fc07d835f056901ce1798237001617f434983530726046cb3c807282371de40f085d680e744cc3908f8d08d6556489986930bfa08dc00582f30c6e0d4c0d581e1260a0e4c5de8e1b04ca1da414b86f9060221e455a92af166205940488fcd03ce) (q (ReplayFast.packedGroup 6 0x28e39180590e3e002c01188c10f3604d405181d7147904d6331800b004622ec440862b0462552c1df889702c5028e58c8379095d01e639180590e4201e435586991ca6336c005802311762204b71894880f31ca478e872300b21c840f781550016181401188bb11020de403c8169026a4e8c0514169801607bc1bb83291e3a0b4c78a9303050504d606e813501f23a8a03cc72300b207bc1bc816900f2028a0b4c3fd163904d616480dd01be233ca4140a38e421c8c02c81550146139c09a41559ca2393209ac1ef0e52002c302802311721fb41919196814738ac3508e28801f1c8438587230002003c049808f309a53f40aa8f051e3a3a8c02c82a1089625544ad89510d563d62007c0a301fe1d8c3b08cdf001e04d43ee8b8305aa0a3a09ac0db1d6205ec7c0400f814605a466f80a301fe04d429187090e1e1c7c386980904ba151450d907906ba003a0bdc89b094e08920b0cf4f1d0e029414892f908463cfa0aac0010e421c7ca7e89571e09028e051813500021c8438f824906ba61d48728ef904e22ca2051c0010e1e04d483c937b05aa40b44b5872104921d8438682472822028ca544135800204d416980ff060504d6169800104d62834387904326f650a2045c5a7011502ae1f48842814b029438f8999138902960aa80a50d125fe2052d3c90156008c45c918911762204bfc81610ed227140aa801f051a11a469780ab2e6e02941be8d0d203a54ca055c9c502aa5fe423481352791029605280ab2e6e0c6469a94271212063c3ed4161938a0554bfc846917a505564e293c902aa002c01188bb112e22040b086072a96541c1df823102c730f40874161ad9607ba0aac9c502aa29f41198d2e82ab34bcbfc883f138902e614680b88293139c2d390fd256904ee44c88d3053504d67df8d2e80b301a409d80590c4a04d202cc05902a904861ba8af080b3016409d9017001204ec0a4800b02420e3c18c87a111f1055603484c2827701a43a781550275056e3a7904502b6049a0aac06902c24af44218e30824301a409081550d8a4a94718415582420164005822f202d04ee095831c824301a409081358016008c45d88972c420d84261412180d20484095d0451c6104863a78069063902b6049809526d9029e18f89a880d301a4044c00b12fa434a034c08902b601a2044c0690e9e411409380692da601644fb86850c261c84b6982932dd2063c18c91db307a0e3c00485a1205e1edc04480dd014e48d40688f5b1d4901a609080ad00d208bc6d540ad80b201a409096d3051227dc49696e9031e0c648ed983d071e008c461887b11821e6c45d885309a2128c095812d015a04d486288531102604caa68e28826b3b2c71d8e18825b15840aa40ad801255040568eca825701640348121307a5b4c4fb831923b65ba40c7828909a2128c496838f0046230c43d88c10f3622ec3a780091546047c09280ad896602b2092d8150049048603480590a220e3c5c99241107101a680b805980d20164a798125208a04847a9964a824b01a402c859b001625f4a2b4121897e02ca069c37317b1016602c8fbf00d201640058b8d242d016602c80690256008c45d885310ce3c3c1c78a5f2dd2168c0c380d3024204942b8921d09ce3712092cf0f071e01a4b748a5f0b4604ac01188bb10a6219c0c380d302420164be7412180121dfc34b8187004623043cd88bb10ce04ac1b986e503e215c4be840d38ed2034c0238c03182259b4b688c1c81a7094c2b8405980d2034c09083951692002443185fd0b3616ac7dc951500022a1c06e8059014a3fda069c0d300150486c1e85fd00d20eec1f3815b26e101a60348e3081a71ad463d406980d241140698069025604d478780e381663d4a069c5fd2a2a01a41ca800910c6243c5a4812b01c60372034c22300161d94639806900161d94639874f06ba4394050829c80d30dc43a7835d2d6e0de455f952f14c9002603480090e12464439d8747157901a6004870915290026090874702c604b41b8800902421cec0b187250eaa230c43d88bb10ce1d1c0968ecb1f7e002c3a28c851916049451e813b190e16948bc80d32cea48fc21f84ad152e31c42d0806882c71d1c0908fbf00121d14392817b02c6139c0c087551176230c429886710f614341df933509ce002c34381a88303002409087471f7e05ec0b184e70e4a1d5445d88530a1a0efc0c041638e8e002c09d873b03060494b828a3c824b04940b141838e8e002c09d870919520de48698af682f71d1c090800b0d0e04ec7df80090e8a1c940bd87551176230c429886710f6060c481850d077e06140d4d3512542130a0c2c74702423efc08641838e4a0024090875511821e6c45d885302f61d1c005813b0e8a1da40c083bf256a477c64b80471a9a0de4ba28aeb046630420bdc1210e8e002c09d80090e8a1c943aa88bb10a629041df817b030304843a38c69001505ee7df933482cb18143048e4e82bb2144192850e82771c443898dfb0eea5062090c73b0242324c09d8a3d02ba05940928cc682cb1a3c39d8b5b0e8e1d0c66782eb0e8a328c62b81d31902133c9f385b482bb1cec5e68743199e2d6c0ae887d2b8203f4663415d8e760e5c43488290d1a1d1439d8ca30e221ad40b2413b8e761d1c3a18ccf02420bac5ad87451946315c1cb871102762f34177815d10d2) (ReplayFast.packedGroup 6 0x4e9c2378348801f09cc15f825b11590006000800f0106007430d80bd2f8e026200ec0bd0002003c385870901365c8c743801d2351026e04180bd2f8e000400794c701333d1c743952526420264051889e810702f400080a5001e026c74380ff30ae020c79f801d081a61ca04dc0bd00021c2c38486552c2a3a1c07f8083003a026a05ec00f0002029408380bd24c204be07c8f52817b003c000810723961d8c3b080bd0fdd041e0009877014903e62128f3e81c700f401d8efa81933a8c23781fc817b61b423a409d9e3a0a7c7824099814a1d8c39087230ec23d3c74384151e7e205c7e480511b350006be3800080f308d451d40138e421c7c39182e7170a370411d82351c05000604e80bd01920264051870b0e121c7c0098001061641f416a82d7142a1dfc03c40c9801e0324071809981461c2c3b0949301ba026418540c9813a02f607f8107087502763858761017a524c051809d11361f7406e80f9025e1c7c3908127052e104c064412f801e1d8c3b0908921d64c1423a40e7833a3b8205ec00f01c6104c05e80ff01f21c7cbc5829701933b7c74340bd813a028c38780dd1706371a04ec0a301b605ec83e409981b20324264400f81ce026405e800120fa1d84c2780a3001e1c2c38682d50fba5b6c80c8e6b128202748e3941681cf026405e800120fa1d84c27829701461c7c1ae800f0e123ca40738fc30efe416c0978ced13e61b1477587dd20323cbc0e198751cd63a5c03090e5013a00dc165840320163cb41d6843481cf026405e800120fa003c38789df0ec61c2c3b0828f05b245344a040bd81461c7c1ae87210e46092477c8b411c4a0a5402c87cd045a0dfc79440998132028e66f8b7081331c3c04c82d505a641e204cc3290a461c840518001287e40b49628249240a0c0ca5887dd01be057c4b580bd1cd239c47378e6d008208ac0e093ab013102f60518001205a4814386800f02be4bfc05280bd1de2109c77940bd8e1a003c97f80a50e42092481680bd1dfe109c78040bd8e1a003c97f80a5240a40b44b594b1287e1c84384871f0e462d04115812d208e3d8409f8f4b0a96108c8d68f3c8147363c194800f0a465b6c18590190cb6037c05e80a3014a3bdc7a782911e6a193c19d83411eb23ce476b8489059e0bda051c70d014502f6386809d0147100ca3d409d8e3e1c840938297014a3d3c7518e8707a2376469d40138e421c7c5ed400f801e5f1c291870920fa2dc44be8f350652057c76b8013025e3bdc0e08151239e1ea404e82d7113e196c80c81611d0e3a8c2098c9e813b0ca429187091eb21dfc3be929f067627cc2e88f151e9e037c166848905ed004e38f800f00265e2c385909727b61c7c369807999723d62009c00f00f2004cbe380a3017a1c2c3b094930e4601643b1871f05e222ec429809d147a377458c8205014a469471d8e22813b003c03c80130e46016417888c10f361c2c3b094930cf6028c1838ea3017a1784a738f150cbe0b9437286e902c602740738bc716aa08e40c040e78e46016400780790e161d84a49828d0cf502760738489059a0ddc1bc809d0f661ebc3dc87f5108a20d435884b70e4e58bc11d957282c71c8c646837702c502f6385872300b21d84a49867b009602f40b1c28d180d02f67df80230e4601643b1870b0ec202f472e8e371646469471140bd9f7e008c460879b0e4601643858761292619ec17286e9017a3f6c2af88aa817b12b43b1876108520efc183847e8147003c03c80130e460164390870b0ec21c347258dd705e2028c7178b2320623872051d7c700f2004c3908cc10e161d84a4996ad0e421c8c6eb8205014a15847a9401381461c2c3918059001e01e43b094930cf65f1c390816312163d64a738f15059a19047a39463076602f40838fb32f96467c4fc81bd1ea63a1c77b80130d461ab472940bd8e4601644858f590c823d1c1668721017a060c0b4418183023c120c1c2550e42060c3508ba283071c845d341699a3a1a8468c40bd9e9e104c3b1876106520c1c75180e703023c140b480bd1d0d06063908d8282d308341389377271d058e3918059001e1c2c3b080790e121c3457c926f2ffa19e2051c70b0e46016400780790ec2524c384870d01463d6436d94892ff9028e394870b0e46016400780790ec2524c33d97c705ca1d8c0519295117622040b186a1149256e464a84ad077e0ddc23f82a9181d058e391871f147a0ddc60582a702c63c12051c72300b2028c45d82f081471d8438587290e460164a49867b05ca1d8c44080a305520a9c7828163149256e425683bf08fd058e38f86171479028e42988810ec21c2c34b86790e460164a4987630e3e028c51e837718824aa41bc91a5089a2a2c6118b231c7630a40528a871315028e39180590e421a84116948280f31c8c02c800f0e421b4c7ac80790c163c1405181550016008c45d8881112e058c0f7823b0ccd058e302827f0ec61d8435586990cda552c66d843f077e08f423e82a9188105560aa86ab0d32394a051c72300b21b4c7ac8721014604d609a8e468147182c782827f0ec61d8400580231176220444b8db92a964f141df843f060e11f203cc00f0e4601643698f590cea5f1c17287211e3a01e405181ef1c8e396472a83770e4e292461984ad06f22c5c4b889b92b21028e39180590e42028c09ac9611c91))) (q (ReplayFast.packedGroup 6 0x1c24386803b00f6001c2a284d3047d001e01d800f09a601ec0528e87025e019c7aa807b1d0e00ec00786df00021d8c39087230ec211bc1d592611ffe1a7cb2b8057012e02640648e9f1d7e30d400382bb13f23bca04ccf0100923ab204bc2751e09020e13982751e2a0754782407f8002003c3b086f280f7003c267803a80931c7c3918d910a46011201dc00f0073000469840158aaa0112007c0011e4e01fc02480150072003c01d8e871e9e00041fd83d10ec20004390824919ea082c31f807b0f4649b46ca8f1480ff00e40338e8704e63c52024c0492596003c10f93a700ba1d843b1847e80930004793803b9d0e00e478a801500723764782803b0c7e003cc16926d0f4622b420980971e9e0264076986e802b00e400780011d0e3c9c7a78f1504e625243708f5902c2104c024807f002a3c1203fc72104924b2c14b8ea3112a323a024c0011e4e09cc15f83fb1e3a084c4be832904ad00e600780010e421c7c3b082510092539c7438f271e9e01fc01c8f05056609d45a08b3f16762ce43708112807300043908761043a00e203fc721052e092404e404980fe01240414097801e0a42041c71f0e42049a03fc067001e193c7438f4f1eb20184370894904ea3cd478283d12582028c79c807f1dad012674380491e8d01fe0e683c28093019c31f800f00021d847a78291014a10dc02482b91e0a119401d807f1e924ba496a406780023c9a024c05d0295010638794ee803b03a41b4400f8082003c38587090e1e1c7c3b0870d003a126424b849d0936131c6e786790a8a1df47a980b311d2004c781401d9ea63a1c020800f00ce0074024407f84ea236a024c41300023c9c78284391e8e09d4075803b00ee1e8c41b83f9012d00760338e870082104c00e800f000210ac7938f05009209d407580770f461e943e7926d0f6260b478a80831e3a232432f87f700fe3d643328f4881070b7c78280011e4e020c08280fb1dee3a8c1b19307033e3b82041c09313764dd43528f551dae4cfc770407f80023c9c22f8f971d45019e74380410826007400780010ec61d8431f806708565f2c7938f05009209d407580770f4a1ea440887e900fe43ac20883a301063b0c28583cc810700bc3b187230e1a42940cd80e11d464e040d78ef71dc216344b181bf1eaa57ec0f2936280ff0104209800f1d0e3c140008f270c7e0074be380831e2a005603f801481330004390871f0ec20ae4093408385be09ac4fc833b2085019e74380410826003c0008f271e0a10e47a3827501d600ec03385231e6e025a033c041001e020c7824041801e3a1c7828f5300b6038a00ec00f1e0a3a1c04d8f470076026404d80411ea6104c31f80010e161c2405e8f271e721964b0a827501d60b0400e82e100ee019c08287a31eaa20dc74983f91e9102f604d84390081019e0e880bc8083026c00780a501be3d4c052800101c639d473c8e7d0582019c20b8e7b08b211bc73f8e690916010407282a5115e070c0e88e6f23623a12071c0a50002109420f8f3b1e4211bc13a91c31d35037e7388efd083e3c0204dc099001e026a064c0a50e4604b4c06409b9d0e3c147a9805b0806020e266801280b712643b18761014a03e473980830a46016c0228ec28133003c000809901363a1c7938f051e723d5407582c104ea00ec0e884cd014a3d4c05e80f90bb23d1a05ec41f09220e2204dc70901321e0400787630ec2026c147925f017a104c0008e871e4e3c1479c8f551eb203ac13a803b0582074424a8388817b0264007800109c2037c07d8e871e4e3c1479c8f551d463d64030803b0582074415296128137026400780010902126426080a501923a1c7938f051e723d5401b80e5054a018416081d1115d026638794fb001e000404c80491e7e3a1c7938f0501d609d404d91b1149a17d420980770f4a1ec44088f971d46117c7a483a7079a1d8c3b08f530a163b0c0d89040813700047938e87001e3c1413a8f3901323cfc390871f1dee026c3d5880f10160a5c093409b826e3d4a024c0e31cf6012473840998bb2003c0008e871e4e3c1479c8f4701d609d401d801d2362104c03b846f0f4a3a8c3d88f96803b3a1c01d80011e4e09d41608ef703860074245809788b23d2200ece8700023c9c07583c4801f007404c84131e6a00043b187210ec202f4be58e871e4e3d4c01e800f1d86543478a88ad0f461e943d887cf24da026c0008f2702d63b5c390950d1e2a05d477b87f9065209cc075800d1e72070415f80610e46039c0a6811102123b8494981af06c6066c75180971e39039e291852b21d63d547a491c7277e3d6204dc0011e4e1c84a868f1504e60afc31f825904164ed2007c099017a3d4c02285231e6a1c840078ecd25ad003e0008f53008a148cbe5850b02523a1c79380eb007a104c31f800f0f92066c04d8ed702fa14ac9ae8f5481370004793809b02de525c0738ef6801f042c0078ed6817b10e404c40a380021c843b0821d06820b6401cccf50491003e01c8001184e0ca41a080a31e1a003c78f40a380720004194834101463c440078f2481470d04194816f00721c8412482970002142c04d8ee91e0e04dc3d187a524da1ec4a0493a91e2e4b2c74a409b82de1c8c1948341067a003c0428f0b073a3b9204cc0a5025e3a1a041c7210e4610ac8d6401d80ba000439087610492) (q (ReplayFast.packedGroup 6 0x359c01a80410015014e02880451ace00d4005801708d232a2028c0450042005cadb8c1c808b359c7df80358042011401a865f000a043401a8d67004622ec44b88810e4e246400b4045800200d432f8021002e41a405d4035806a362c0008017006a359c0108683022a56dc239804b2fc500d60108017006a273c05c8d62806b005c01080352a2a02e473140358186008601080350466005a01ac0510042359c01a800b004622ec44b8881002e07bc0228ca90462181c9c4954a80a300846b380350016008c45d88971102005c028806924360dc46af8d631a9a1cac48c4051ae0a359c25c8727006a002c01188bd06e2357c6b1869b063204ea010c12727da5f3c01a80510972011c0158d670016362c01083d706ee307c60d8f0f028d014601a97cf1ace362c01597c8808b2ea46544035969e014401a801718c20ddc2348be4806b014c6b38051008a005c02d84b900d200d41188c4b0e5a0dc450f825104aa32b4655405b80a2011400b805b08d2034a02dc05305ea359c95488c5105a23043ff806511724624393801703360dfc9fb95f507421a9c35481c503d62922029c0511aca01049854051808a04347df8d66808b0114086801708d25fba022c625024e01141188287002d011631281270d12359c01188b9231222ec440862b02b60a34b9b80d50971010e0008114808311a400b403d800241a201dc3c7014900e67ce81cb051a34346f38dcb203100b600091908057010c031401d8d36541c43e813a802f06cc1bc96d6802b18840168293063e029c755878880270ca4111400f80021a54b2587670b322c0a006c00106321d1cb6983510e39001e16c97708003001c79a81790ec605dc0068601001e00043b086f51ea61d8c38f87231eb23c9c7a78ec30dc201142918dfc801b004c0068f53000e1d8c3b0842f1e8e3b5c4668ec2802711e4003400d800e00348d18f35000e05dc0528f530ec61d8479f8ec3082e01147a385232a4a1fba006c0a51ea6004c0068f3f08423d3a009c0a51ea63d1c20d8f4e801f003c0038f350ec205dc0b887631d863d4c76b8f431ea9003e0038f350ec2003c3908249009e4e9c0bb8001069205c407a94fd02f20d1c384870f14460d6400b400f8026005400780070e421c7c3918f53003a10b47828f3f0a16141c649401d80263d4c0228129002a3cd4003876302f205c410795231b81005600380010ec200740298014803b21840034015800e54940038f3502ee05c400a80a5001e1d8c38f87230376007401580391dc63a4478081a713ca011201cc00f0e421c7c5a0402b80023ab475982a51f9d007605280070e421c2438f87230e1a30bc6068a8d078e3afc75c855300a246b42a58c16802b3cd40bc8006801f3cd400381792f8e003c0098129002a005c79a8007010205c425487090e1e288c1ac82e129de037200bc0071e6a05c438f8b90802b004c0528f530ab60112009cf35005600ea007cf35001e005439180070e421c2438f870d02e205dc2a48ebf002601e437f8356802b005c0038763025206eca928413002e04a40cd800f0002007400a80391e4a3bcc7a88f4b01e60714243960503e61fac41a84b6803b001c217803c802f3cd4003801700560074217803b007b3d547a98f470a52011201dc7630ec23b0a00ecf350056005c007872300b21a5c0008015003a00e47928ef31ea23d2c07984872c0a3b2c1cb813111f62c34077924680731c8c2858f4d1d9500760158723000e1c2438f870d1d7e3d341cb81710a920d9200ac7231ea63d34765801d002a3ae2015c177000d00763918ecb002a0e5c00387210e121c7c386842d0a8a01e4b3f8b84802f003c39180a5025a3d4a007c7630bf5003600387210e465fd2003c00d0072001c00780010ec61d8437c86f31d624bbc26e8016801b1c3c1b48039001e133c00e802b08ca003421a80388057007401c800f00021d8c3908761007600ac15c83492b3e289c9cc403b800e00742c184a103be00e400780010ec21abc26a84d9171e5a5a015c007003a160c2508091001a00e4007870b0e121c342a5895d0056413426c8205131a5a5a015c007003a1c24006870d0a9625740ef80910072003c000807d1fbe0fc405d401d803a024401c8007001e00043b086f90de6137416e80e8803b1c3c006870b0e12007432c80070ec219fc03f883306cd007600780010ec21bcc00780390076136426e800709361d8c38782e1002e00ac049801c80571d8c003803b0936003c01c84d909ba005c0ca400d9d0e00e401d97cb00023c9c01e8763000e129400780390076137426c80010ec21bcc00b841301d6020c0068076802f1dec17184fa801b1eac015803b001a003c000876100721bcc170842b1116137400384a52aba0104003400d9e2a00f401c800f08261b7c000872105f60a5c0068029002e093414c400d901e003c36f80eb052e1c3c384835900021d84379803909b21374003805b05fa003476381d91616284405d405b8e3e0d747944049882601d2015c00f000234c4003854303c600e400780010ec61c243b0870d09ba13640158da0807300e40248f53014a3a1c20f8427001e134c7a040399ea63a1c007805b0071012600780011a621c247a987230e3e36443868007014a3a1c20f804900b6152a024c0490e461c7c6c885431d7605ac7954007801e) (ReplayFast.packedGroup 6 0x26400c8fbf004622ec44089490476541c733404b8146133c04c807b00b200647df80231176219c19486250b32164c00b80b31a025a4c1df8477087e58941bc850b26f2033c0af804b021902ce04c8a030031028e7df80231176006426792a7077e5a4c044c0991405017e6d680a280333efc03186250112026402f801880d353f4060405f8112018c0348eb71f7e02640598063011203dc0138059072e017cb6440f79f7e022403480b300c61a5449580ef802e0e5c01188bb10ce03bc02fcb2b00bd03be08b8ca4816700f404c808901663efa06fc28b1bdd02ce03186250033046c00c40998056018a044cfbf004622ec4408ba90462225c0f780630c0e552c1df8c3d0d2a026401283152c9e1d3c04481ef1f7e008c46080630d2a0264012892f0d2e0e5c45d8881175208c444b954b077e01641a5859d00f602cc05294d505ca0acc15c827f01524f1421f9317235e183a04cc0992cd2016204cc0891f7e008c45d8881175208c444b81ef00c6181caa583bf187a02dc1cb80230d2a005c18c80ef2d925d442d3962511be16743ae84e325c24c5a044c02d00c501a60bf80628033009401188c10f3622ec4408063051a0c646e5880306da21d4822897b121a461c00c80d310e6180c315823126320b943728de32d91017e01188b92312463491896b10d2e017a033c587002d018e718810f00c638c42cd86250e9e0262031c06300b22b9471897891f7e530480b802306325d447cd801680c738c4312874f142e049a025c0690632018c8bf804b0e9a057c06f8089004622ec0b980c51c0a045420180a509865504b12404b811201a40118063009645fc18c806701ee040c9d882c68097037c044806900c604442d195fd002e1f5c01188bb10a6012c08985a7151e2f3c607813123c9044e0258bc31509044606f80690046230c43d806303d21f5c025811317860444197411394fe2a14088c55f0bd9037e044806902be1d349e584f103b25f7ca8180df1de90226034806300b2341c799859d13563bd2034c22300c7018c044405f80be005a031c203040207ec08880690abe486c042812d014a057c02c8113022a018a089c3190046057c3a680591e46600c10884e30b46005c46f8bd68223008c45d88532436080c7658113107a047400b8401014a1584088411d8226080c90d8ecb072e057c02c883d002e139c08e85a30a990446c088110823b0c6401188df19b9044e90d80590226007c1318ad2822b016409680a525fe100c96f4113a43601641008063803e018a088c203266a01a60f482032436044c02c806929da07a401188c310f63da42d1811080d3080401188bb03d23da42d1815f2a820294c0180692de1044e01188c310f601640428ecb1ed2168c1b88c9502234ffca298016821b420c85f900d124e4152085c5530149037e2c880de81330264093410981621a541a482b91f5e567c9ef4107a5da4d3a082c00d0c664d5c3a3800d071e04f426b40ff9b96406a07dc6930632090c144825f2e8d03e62cc806481eb0dc404e40d1979e2d7462c8c6f13fa334204ecc5f2692168462f8377013a2f8a000c00101a103ce000811c81df000416d40ed80023d72073c00107c9039600088b481c7000422e40e1800234da06fc00110bd03760008df281ab00040e340d38002384a064c00102cd030e00089a2817b000436b40b98002275a051c0012009027e00090d2813b00048d9409b80020eda04cc00128c9025e0008b9e81270004a564083800234b2040c001306901fe0008f8c80fb000438e407b87ba5cc49c586951c6101e62b896f90bd9004e00989931562344c6818ce903da04ca03bc00126b501d634493572e6e0a341cf8a2312d101a62018067a6ae018e69a883880a7000c02d826d00a6019c0528069077e018ca02801680d3029431a85c105621854308937e80cf014c342800a80cb00043b340638ac23dac678405b80a62c2400540539f7e0116022805319d2004c02d921b1aa1016e0298ce90e5a029402d8d6b0ac61d5445c88591176219c0098045001605040318ae1002d018e2b185a509da45e4916923f087e35d45e48d7880b7485c022805319d214540094053a32a02240094045814a1d3c02c800b269e0c7490b85610a8e011400b839b1175011e2a38016808b48ac0c640358322005a015c0012c9500860008fb8800f1a141aa8006802f008401a801718c20ddc1198be48043000401a8017008e029401084ad2722357425998351ac9008601a8d5f0056359401a8b7300420114103920f00a50116022803519ca008400b93e118c24c8c27188651ac1014e00080351a9a008404f84b9008e029400b85531026275c6ae402b806a357c02983bf0055014e01a8021008e029400b9731040e0f1c015cc61006a2dcc010809f097208646b186df002e08ecacb82e5225e00aa023c021241e008402984070826011c01a8d4d040e1cc402d8d5d0b5215440318cd320be45dc46983bf095a2174995843280c7008406680351aca104c02386a12dde358202dc0350042014c00b82152c4d014e022810d006a318401a8ce50042005c3ac932316e61c4c6b093e103e22192028c55722dd0116aa880208083428c9fb403580025facb2580168043005c01080350972359c50b8068806b011400b8021006a0a5cadb97e2806b0114029970b00a2)))) (q (q (ReplayFast.packedGroup 6 0x646648985000e326c0138875002d009e2d68b2b1f45001e00c8cc9130a009c75b8c8b007a001c00b40238032003c0098cc9000233040068e3100162cac9a340138016184c718953f257a003c00680130bfa386c63494dd049e119c0774013801e002c71880118d1202aa007c00d0256002a006ce3100160064006800f130a21d2007c00b1c62184c69e400d9c62005c0068f63072e00040058e31002e0034639805b00b2018c3a7800f18b2190c668400f9c62033c005400d80322a7c022807b00b2322c0168cc9000f03041cb400399e2143400b84e320790006005809f0002006400187d68003002c30c80013082001c2f786c91d5e114443a800d1426000c00c80450072396cacf871b0e2a0c7c66b8a2701aa0f840088012801b00ac0058619000600640008045002a5e4c30c82d904ca1b24035400780161a241d480018632001c00586190e9601f427180231176219c0018019000201ec02c800d0d662f2467180568003002c30c8001000e1d2c03e80231176219c001874f00be01e486e800f024e005c271963f179101e602f8007001618643a5807d09c6008c45d88670006006402c800d0d662f2402bce89087e015c00b405f8016001c3a580010c3201f4001805f001a16643438619015a1acc2698e89209610144c6850324c633dc40b90b280bf59a4006c00100060562000c00b001a000202bc9930add00060059841000e18643a5807d09c6008c45d886700061b1c00084f700f643742ce809b002e16cc07682a3001e02bcb1f93a0801f000c005801915ae264a000c6890c321d2c03e84e30046230c43d88bb10ce006402c8235001e1684058800100ae005c4c9811f238201e202bc68900021b1cc20861901be114ca33805f1792022472b8056801f610430c874b00fa138c01188750032016458a80171326237a003c00b000e18640498ccb0e9601f4271800b0c321a1c00b8059004622e48c488bb10ce000c00c802b162a2f04007400d8c321d2c8c9807c800f002c34386190006332c00c80930e9601f42718007001a010c3eb400d803260ca003c00b0d0e186400b80590046000c00c8b95303d000e7b1800b0d0a4af400181470372029401188bb10ce48ec29183290c3218fca6e8c690b9a0f6c09692730bf2119c069808317fa4b24105826109c6150400b843f2106440c87b8575058a054a001c0632dde02940058007001a1a1430c874f06ba07d400190d11f4a489c2139130801b002c34286192f2e3f5c2e68a132591002e00580bd0146001480b400b801a028c03180f701f608cc00580bf2d92588415e8abe81f7028c07b800d0016008c45c91891176225c0128371017e0c646c640f7817a405a078c5f1014902fe0a7822e80b701ec02d40bd9ec6028e059800d003253b40318081014600640928b1f1cc5028e39380810016008c45c918911821e6c194801900c635dc4ea8d792f925e44a37973b05d20512006c019001a016405e80a3132a485a051c059017a0034051874f024e145400c9334817b02cc006c00b00b200341f18147017a4a02006ce310016016418c838f307a0da40c790e7001a36da051c0592d9a028a05ec243063260f4382913d0209028e02c80a30032141408340b38032130a051c5e1202d018e5948063014647fc051806308d202f48718059208a016a051c063017a0014059807b00b60c640a780fb227a028c5d88747071e08cc38284d6814702cc03d805b004623043cd8063029e0294002894901464edc5aa8379046629c2059c063017a01645ae8233016502f603180bd049e02fc03180bd0d261c9c3b480a3002e169c0678005126a2524406869b247e2e2cb5f80a4819f005c2d392a50d2e27d42b191ff014902fe051855f245622e48c488c10f3602f414b87690bc202fc1bc89150182005c05b8ec5129207bc1ba83de8183157c91588c310f622ec43388531d1902fe03180bd0466028c2af922b118621ec45c91891176219c42988dd0182005c2d3968d263e53dc54e941328a648c424787df03920b3c07880be8183018c05e823314c62374051855f245622e48c488c10f360a5c3b485e1016e3b144a48a7306e20f7a05ec0a30bc202f400b918b14c102f659680630146169c05e80c10ac6029403d96ef14ce2e24adb96ff1291030605e80a30b4e2cb403185e124562a743f089f51176230c256848906fa1a5c167886710f6514c07881c3018210fc04a856f0ae613bc0c487df017e247c81588dc818347cca1080bb14cd02f605180630d22157c91588bb1186214c433887b02922982059c05914ed028e0908ed900323b74911859b144a2ca204ccf452649018e00c8edc80971a2415986dd056d0066031804b014a00647df80231176030c04c85612c490266aa0826c80c74bb4031408f8b3a592428f40898d2a11ec776847480eb1a549ab8a13051a0e7c03a897b1912113435b84c50955012e00c8fbf004622ec025812901123402025c08f0146018c02580af01323efc34a8625051a005412580fe811f028c031804b01323efc312808f01531a54146801519e9023e054808f0d2a0aa41cf844d26d5028e05980991f7e008c45d8881019d012e02580bd0146026403d805900c61a5406040cfaa0e5882060d6c9062a588205ec0bd00c63efc04c807b00b2189418c828d1a1a372cc3296308147) (q (ReplayFast.packedGroup 6 0x3b04012815d251d001e91083330126027429785ad24ae001c02883bf0a310226079888101aa520a03ac37101e60c44194808900ea021407180f7812e0272071c03b0c0a042c39a407581e6022430283110e5e18fc049809d00ea191c446889311621e7c27184ed066a0144293802922c102261bb80f30c0a0c4435586a10d2e038ca0380f68107027427684e5010a020c04480d301fa4584293907a81fb14c4292908281c71cbc198881d104222c444284e30c8e0fcc071809d0a6213b42728525010a420c07dc0d30105038e07185a31ad103de1be8d872a722fba079c3770d561a8434b83710ed203cc0668d8700222fba079c3290ed235e44ed8d7717d2039e341953927b60a34079891d0e2e1c6438890a701cd03ce7ce953927b60a343e6871930c9038602e88f4814f167405380f2812f3fac04b40d382d6025a057c177012d02b60bc8096814f05d404b40919c62030c90b407b812e034c7f5805a803701ec04b80d3019e46042ce801b01da037c07096cd02ea05dc38980d9049217ec3008519015e168c22c846d077e2be412080ad0162002c14a8b3d1f8a08b200dd4c11c621784067801b0176007c0538cf88037025c04885e127c2033c38b80d30176062c07b801b0b3d03de1cc836305c6528a063c05300fd019e5b887cc806307bc1b88d7e8053472ca4a8066803700c4014801b018d03ce072851a8197032c9f48b468047000469540098012008a078cb5700450336066802281df3e2401140ed9b66008a074c84100450396a30802281c75b7401140e1a3e2008a06fc759004503763a0802281b71cfc01140d98e7a008a06bce21189d03560618a0281a70d6c01140cfab56008a065c3712531031e75283d4818b483c01140c1a156021205fd2fb168d0136752804c817b390401a4049810a0dfc6234019809252bc00c40b7aaa2008a059ccd705f102260118051000e14641e9809326460c9c8758088816343647c9807d21a902be2ce809308820ed2055d167015645c2056c0230ebe36cc8b3917102ee02ae03e8fc6814b01fc71840a3a646008a050c3750139027e03b90f4813702c4686400f8aa209ba006c00d001e2eb204bc75f00450226003808880e36064038402589ca1cc43f64023804a008a04ac0732569018e14686891da6277cc3280c70f9a0b8c9d8867d08a2018a049d20f2436008a038c5fb0f2e01c2047d4ef00e100960158024802f00d40298016811301440334083800e014428d40198826006203ec41f014901e621280a480ef12cc052407587ea0292039c55d014901c62b585de802f162c00b406b88a6005a02bc197002d014e2ca801680a3164400b40458b1e005a01fc4f9002d00f63b28e5a80730dc405040278e6e4832009c001259d003e31f8666801b1da4406400982021d6438a8009001a1a34379893306cd0036a5584ca8013483c03f868f2aa2468c066810100e2000499187590ebe0974bad87130e2a1c440bb851d0b3200ac05b84c5099e038c238817330b202943e08eaf056e05c478d8009001a23cc824805102860e5a004c09d04de00240d28363103e41643c781ed1c010036ace83f520f614ac8b04009955a29a454c803f15dd0016219864901490006002800d0d1e01fc03c86f10df21b0455a8393000216442e7806a800300f40068079000a1a3c37886c10df22ad49218b9307260c0434b92c714da01cc01c966900120114013800f061e0ce43ad836b002609fc0004045804e53bc70840278efa1e041c98e10801f1d641ae400d807a00145369016800b00e401e8005001a003c3a3839501fa60f41c7831922da297c1b480bb109a01dc2c080dc801f001401c800f1fbe09aa007c00500724822006c0050d1e2ef400687130e8e0392006c0270d1e2ef403c80050072003418d800f0dda45ec36a82b2804f1a3c5de807f000a00e401e859500da00240f080272486536c2d5402780122e4c079400581020012000c0450002015c1c380272c890016029868f271600f403e839300a6419403f845b01b203140c980050d1e490c06b80cb007200243bf87810d2e1bb40ec80e929de0dac38d827f24ee11c423582b9014a103c1de8231012e4a4c411807510e25882029c07d0726031406b80cb00a61bbc376831b0f061c54074893306dd014e03e839301ae194402981a31b3d014e01e865100a501f601e807d01b61b0c7ef83910e8a1e0c05b85d680fb01f48ce40778332461c091807680fb00f49b2901700f34d94039951480ef47ec03e407594de2644747405ba5ae03c201cd32300b64c8c03b85a1007101ae004878080c7005404a80af08ca00cc04781190fc5017e1908fa880b700ac01140598d1e0aac0e580751bcd004e7318012800300045bf405780020592029c001105101160008cce8073000453c402780023732012c0012f15008e0008f56803300042b3401380023622007c747071e2954426924106320da4039807f273e16e407081988017055409a400789e6005a000c00b013e0002001c2d9233609a2000c00b0166184c2ff80b31ec6002c0598c6929ba38c470d86132a7e4af400184670001000e003874f06ba014a000c0a5001602cc584805900020bc445d8853025a38c4344861318d22b141df800700061e348b0400d8d6a4d9418d40079c62002c00c800d001e004c54f8023004a) (ReplayFast.packedGroup 6 0x766909621157e02d4065401b805a031401f80cf003638c42cd8203013201c401a401b807e037c06c801c802b00fc06f80d900360df400a801da48a00749648dd2803b013c02e807a802b00fc00a839700360df405b80cf003a00f406f80d900a6001c05f8715018a0064349975506ce0da403285bb1d06061c0228317006d007606f87110e2a03647668367043e03848da807a8037037c06c8019007e08c401e80b7019e006c00e8249004a28cc6288b5500821a5c0049026803b00547b1839680372d1c0248c66802b006401f8231007a02dc00d8e310196244c399801d00922afc031876f11a2220401484c32a0e4974318862b2c4212b403b83bf0c060054c254029807e02dc349953d01d2613c1d588312dde03ba00ec01b1c6200fc1be801d048a00cc9398c7e803b0df401e80b70036244c3998e310bc2006401f823109861a5401484ad00b6588434d977f10e200742f1827f00ad016e2f092b9051a277c35d8057914225fa014ce3114ba58846f188d9005247b2019c01b06fa02dc489803d003200fc939800b1c6209140c397552c4a2b9c6e98057051a169ca7b962110da235cbd6401b8016178401f803d016e00cc1249789248a540490f901718d20174992804d06fa006a024d0bd00de310a019c03d003202dc0678033017e012402d8187006a53dc2d3886b10da1e6c46b96ed00a6018c3b687332452310a02dc0cf007e2d9c00f4033807a006405b803318862d1485e80a318a1012e0c3803529ee169c43688d70ee500ce00580cf003200fc01e8033003e006c5a580c100c60104042401fa3ba007a019cb67007d007e00f804f00ba0314051805a803f007c05b80331ba204e4764805f187224745fb4019816e012c00c839700d201aa00dc187017900665749181007e033c06280df0036166c10194750e2a0abc3cb808f003101a600580b70096315401e8c6b06fe32448c08375035a51dcb088aa48097002c86280c52302012c4a4807506e20274272886501463602025c06915d100fe01f918115d2012c034c2331cc9012e01f8ae9230216841a7821712e23d6c0da82d12db63eb49ef403f807a02dc034803f06e2012c0f7869b00da18948928041133a272c489404b807e00e4034809b007a02dc90f837f217a028c544403f80da1894048802b00d201b401e80b70d2a03e4046804b2c42426c46a8079007e08ec69090b1213a29742f397ac807f033c3699621007a02dc489839715265eb499680a10b46169c35d803f282e46e203cc69b016e430c86d8a0312260e5c39997ad0ede168c2f291e280db01a401e80b7019e01e4036802b00f301a401e80b7019e485c71894dd01765fb49c880a30d364dbc8d186d3066d01b626194dd1a9e5954369962100062afc38c869b1afa5f12034c0cb165201a4036837104662dda036c23316a501a60348b29019600f44e5828716f101a63128b29007a02dc1b880bf168a01a4003806316a901a63998b290196497433484ad05ca0422031c6970d36261a029cc5106fe319a025c0b70146228482080ad180900f602980cf1a56336c637803d03de02dc62c85350146334201ec0cf007a2b9405b8794807b033c0298cdb1a563324031868918de02dc62c8009051a1a5c91488a906ea220c55492bf19a200f430c831f12fe012c9138faa80c7033c034405380a6033c0318069860a0bb4124822d2199018e015806280cf154437e405380a608cc031c0cf2d91014e0678b068093002c0248c94806f15ec04e402596a6330485e8c648037010c5744019806a014c0db40178b46169c00b400b814601b40768129014e44440729471077e037c38a80dd0b2e311406780f1015e01e4970808328660f4c00d806900c64b6436980b300ce5b240438019001a409c00581a10049006604980ed01a6029c88880e528e2498428291671f8e421c80991710a5a00dc00c408380da165c03c8083005a0922041c06d011203b405780df01ba024c06980a722220394a3892610b2e17ec0588083015637b48e3952707721f6403e8f7d0f1614b45b1408380da165c07280a722224b8403c80ed015e033c041801b133e3d9c0064083819e01fc04140898b2e029c8888ad500c9020e028822c80db01b4976801a80db01b42ce80a480f30334512801a80eb0dc403a406b812e3282028c0a3000e020455f4025800e028c675837118a100269e08689051a0094a9c4007816e001c0048697280d002634b863f000e000c004868d0de211ac03240098d2e18fc0628051001201ac1ec807929850026004800480d7452c32090e88053169c0354007816e001c350910f005101d605b8cee80a33f9c0fb840e805302dc00386a10c7e1da434b8deb19de269c34180cd01be1c44c2d80e7048d001e01480070d4231ac35581ef0d2e0334632868312ce0ca431f8769168e0a7402880e71771014606683290c7e0a5c11c879c8053001c35586a10d2e0ca43b481ef007200a402886890072265ca9c828d27b6017c38c87db1da60b543a84051819a5454073402981024602012c06719e9001e1b880750c8203cc302831106521cbc31f80070ed60cb401288b110b614ec07b4025804a021427280f6804b138c049809d010613b4028802901f641ea003c37101e6022440e88d10e5e0c443028007010a0094062809c804b1814188872f09ca))) (q (ReplayFast.packedGroup 5 0xe5c06480388037002c6468011012a0dd40238aa08027002c3478c51188e181401d89130c52031c443804310ae02541cb400f8c4a0242006c0a3018a003c00980b700a20034c288e30801b00441a6839700220dcc5df8bb7001a5aa2009c00f00022b92007c0a300221a3c00784d920224f549c884a90072004a007c00b0d1e03140518001072e02dcbad800f192a3164652806719a1003e06f87250e221c5405b8001072e0314557800b00a2028c008800f003607b400e837f0c4e59646468aa104fe012c1b6401d80562a42007c00b0022003c3138c470aa23122007c00b001e323200dc0510146004472280c7157e189c523401586e600465a3801100323192008c0111772030c1bd8a928023033c5a380190022002406f80dd0e2a1c444db401183de00540518c67164e002c6328b47010a00ecaa5887f10de181cbb68010802b07bc632801518de2d1c4b380b71886002405180510d1e319cbad829d03ba43ec86f83bf1fb2209c55a401598de006c00a80a318cd005663282e5168e001c00a8c6b0d1e02dc62192bf111a0204054971d03dd006e5a38019819a005a00ac6df0011004605b8c42801b28fc95f4009803e032c004801f0036005401e8019007e033c0068371165200a4766802d0d2e1a6c2f78b78801b005400f80b716350026005801f0036005401e803f016e033c004800d0022032c0128ecd005a2d945b48b610e5e0072016c00b0e660dc4042801d16e9009600f80cb0466004600f8b288013007c067800900222ca2004c03f016e033c124959f0011007e01f80b7019e005c124959f0146007c004c689051a002484b93b112fe01541b388f709b5007e005801f016e00fc0519563002e3b34124801b002a00f406786d3004a0dc455f808519d635b4399801c804b002c05b872f21f60dc412a808519ce0074690401f814600fc00b8249003200f405b80cf0d2e001c34d80090061007600f8035030e169c57e94f6802f002c00b802901b2006c00a803d016e0ddc1b880852e5a00746348313018a0efc34b8b510139007600d801501760de453d4017802a00f400c8017003a0ddc1b8806f005900760198017002a00f400c803f016e033c0039643217a23544d3879b2f9a2f44008824516ce08cc66b801c802f02dc1be8025006e010490f800b016e269c00d8ce7010a005401e8019007e1a4c1228379155601340178615078239dc00b8073013d01061b88014806f0094019c015016e0dc46754025802a00f41bf8377004a00b65f5837904662b02012c00b010a02dc01f95630036005401e80cf000e095487d86d3212e004463490df2e5a03141df8b511665) (q (ReplayFast.packedGroup 4 0x274c288cd316e900460008011018a03d2009cde9111a4afa008c0010622038a007c0072bce3092002c0012a8a00ac261400380460022000c009000600040628b4d0196002c0018b4b000a03345a9810b017100060018b2900060024065800b00062d2c002839700e60004695808b018d00360668008800b000c0088009000234ac0518b55000e00141ba985114c5001600580030012000469580c5169a1cc45a583970aa20012001c009001a000c06680a31981003600c863f000600240008cc9000e003400180df22e203746f680d721ed00168bb85a919a62d4425688d3077e2174bb783f300090036006800b0006002406f80cd01b6322c64d8551072e0084261400d8006005400c8bc48007002405b800b0036004c347800d0002003c64a803b014633443128c5904aa007443f888910de200495f827b0d2e0b9403f80030dea05b42358f94803b002c00780010026028c6688605001a325401d801c8037002c00980010146003c6688605001a325401d801b003b552c31681ef0462016200dc00b0002028c0078cd1001a02dc62c873704aa004c3028c95007621fc443886f10ae191c03e92b5018e5b22009c001001e028c05b80d0801f02dc005800f00a2004400680a300264fdc46888d31102214c44192bf191a00ecaa581ef0036) (ReplayFast.packedGroup 3 0x680a300022afc06180048003001c0158003019a005c00040038006130a000c003000200240668512800f2ca40018019242d000e005800104da000c05b80011a4200ac90f40038002001c001860510ca0954272800f267a21fc1b8809d01b60a02007c86509ca13a4275825504761cdc188860507961424b7088191a02205403087fb103a223413b802715860cd41d292bf02ae03ac3e981cd0436124c88440078002001c007823b10ca4afc00985091a022232007c0110c0a000400480c5001e139407a400f818a001c39b831106f222c40078a6511a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39657 : (runProg 6 (evenMask 217) (s39657,get4 s39657 0) p39657).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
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
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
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
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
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
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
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
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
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
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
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
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h52 h64 h76 h84 h90 h93 h96 h102 h108 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u38 := (R u102 Z1924 102)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s39657 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3515,Z7015,(R u1 Z3 1)⟩,⟨(R u76 Z795 76),Z4562,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1796,Z5268,Z1796,Z1796⟩,⟨(R (R Z2506 u108 108) u128 128),Z5801,(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩⟩,⟨⟨(R u76 Z185 76),Z3776,(R Z7287 u108 108),(R u76 Z185 76)⟩,⟨(R Z1044 u29 29),Z4928,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1977,(R Z5361 u90 90),Z1977,Z1977⟩,⟨(R Z2771 u125 125),Z6010,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z367 71),Z4096,(R (R Z7676 u52 52) u116 116),(R u71 Z367 71)⟩,⟨Z1224,Z5035,Z1224,Z1224⟩,⟨(R u121 Z2128 121),Z5473,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2945 57),(R Z6386 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R Z4290 u90 90),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨Z1571,(R Z5128 u84 84),Z1571,Z1571⟩,⟨Z2334,(R Z5644 u96 96),Z2334,Z2334⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z6775 u108 108),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3577,Z7061,(R u65 Z25 65)⟩,⟨(R u65 Z845 65),Z4611,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1829,Z5288,Z1829,Z1829⟩,⟨(R u121 Z2551 121),Z5827,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z285,Z3823,(R (R Z7442 u52 52) u116 116),Z285⟩,⟨Z1082,(R Z4947 u90 90),Z1082,Z1082⟩,⟨(R u71 Z2018 71),(R Z5387 u90 90),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2830,Z6090,Z2830,Z2830⟩⟩,⟨⟨(R u65 Z428 65),(R Z4150 u84 84),(R (R (R Z7739 u28 28) u52 52) u116 116),(R u65 Z428 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5053,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2188 u108 108),Z5502,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6506,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u30 Z655 30),(R Z4311 u90 90),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5176 u84 84),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u126 (R u102 Z2394 102) 126),Z5673,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3341,(R Z6843 u28 28),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3651,Z7149,(R u1 Z41 1)⟩,⟨Z885,Z4670,Z885,Z885⟩,⟨Z1885,Z5311,Z1885,Z1885⟩,⟨Z2632,Z5849,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z318 71),Z3862,(R (R Z7486 u52 52) u116 116),(R u71 Z318 71)⟩,⟨(R u7 Z1137 7),(R Z4986 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u102 Z2057 102),(R Z5403 u90 90),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨Z2859,Z6158,Z2859,Z2859⟩⟩,⟨⟨(R u76 Z479 76),Z4214,(R Z7778 u108 108),(R u76 Z479 76)⟩,⟨Z1375,(R Z5071 u84 84),Z1375,Z1375⟩,⟨Z2230,(R Z5611 u96 96),Z2230,Z2230⟩,⟨(R u121 Z3048 121),Z6634,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4431 u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1714,(R Z5200 u90 90),Z1714,Z1714⟩,⟨Z2434,Z5755,Z2434,Z2434⟩,⟨Z3386,(R (R (R Z6879 u52 52) u108 108) u116 116),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3725,Z7212,(R u7 (R u1 Z89 1) 7)⟩,⟨Z958,(R Z4904 u84 84),Z958,Z958⟩,⟨(R u102 Z1955 102),(R (R Z5344 u90 90) u96 96),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2731,Z5869,Z2731,Z2731⟩⟩,⟨⟨(R u7 Z335 7),Z4055,(R Z7590 u28 28),(R u7 Z335 7)⟩,⟨(R u71 Z1174 71),Z5016,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2081,(R Z5433 u96 96),Z2081,Z2081⟩,⟨Z2888,(R (R Z6286 u52 52) u116 116),Z2888,Z2888⟩⟩,⟨⟨Z535,(R (R Z4261 u90 90) u96 96),(R (R (R Z7828 u52 52) u108 108) u116 116),Z535⟩,⟨(R u93 Z1485 93),(R Z5092 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2256,(R Z5627 u96 96),Z2256,Z2256⟩,⟨(R u126 Z3204 126),Z6724,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4454 u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u102 Z1751 102),(R Z5237 u96 96),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2454,Z5783,Z2454,Z2454⟩,⟨Z3447,Z6929,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3545,(R (R Z7029 u52 52) u116 116),(R u1 Z12 1)⟩,⟨(R Z808 u96 96),Z4579,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1813,Z5273,Z1813,Z1813⟩,⟨(R u57 Z2518 57),Z5809,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3783,(R Z7297 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u93 Z1054 93),Z4933,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u7 Z1987 7),(R Z5375 u90 90),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2807 126),Z6026,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z387,Z4117,(R (R Z7693 u28 28) u108 108),Z387⟩,⟨(R Z1232 u96 96),Z5039,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2145,Z5479,Z2145,Z2145⟩,⟨(R u121 Z2949 121),(R Z6410 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z620 u29 29),(R Z4295 u90 90),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R Z1579 u29 29),(R Z5152 u84 84),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R Z2344 u125 125),(R Z5648 u96 96),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3318,(R (R Z6791 u52 52) u116 116),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3611,Z7074,(R u65 Z29 65)⟩,⟨(R u65 Z853 65),Z4620,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1844 u52 52),Z5295,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z5832,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u102 Z289 102),Z3828,(R (R (R Z7451 u28 28) u52 52) u116 116),(R u102 Z289 102)⟩,⟨Z1105,(R Z4951 u90 90),Z1105,Z1105⟩,⟨(R u71 Z2023 71),(R Z5391 u90 90),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2834,Z6106,Z2834,Z2834⟩⟩,⟨⟨Z440,(R Z4184 u84 84),(R Z7751 u28 28),Z440⟩,⟨Z1341,(R (R Z5057 u84 84) u90 90),Z1341,Z1341⟩,⟨Z2194,(R Z5589 u96 96),Z2194,Z2194⟩,⟨(R u57 Z3020 57),(R Z6534 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u30 Z664 30),Z4334,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u1 Z1672 1),(R Z5183 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2407,Z5680,Z2407,Z2407⟩,⟨Z3355,Z6849,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3689,Z7155,(R u1 Z45 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z4688,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u102 Z1898 102),(R Z5318 u90 90),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2652,Z5854,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z322 71),Z3868,(R (R Z7510 u52 52) u116 116),(R u71 Z322 71)⟩,⟨(R u7 Z1145 7),(R Z4990 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2062,(R Z5407 u90 90),Z2062,Z2062⟩,⟨Z2864,Z6178,Z2864,Z2864⟩⟩,⟨⟨Z493,Z4222,(R (R Z7794 u52 52) u116 116),Z493⟩,⟨Z1384,(R (R Z5076 u84 84) u90 90),Z1384,Z1384⟩,⟨(R Z2238 u108 108),(R Z5615 u96 96),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u121 Z3058 121),(R (R Z6666 u52 52) u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4436 u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1727,(R Z5204 u90 90),Z1727,Z1727⟩,⟨Z2439,Z5760,Z2439,Z2439⟩,⟨Z3413,(R Z6891 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3737,Z7220,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z967 u84 84),(R Z4912 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u102 Z1960 102),(R (R Z5348 u90 90) u96 96),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R (R Z2741 u54 54) u61 61),Z5954,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4060 u90 90),(R (R Z7610 u52 52) u116 116),(R u7 Z339 7)⟩,⟨Z1189,Z5020,Z1189,Z1189⟩,⟨(R u57 Z2091 57),(R Z5437 u96 96),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6306,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4266 u90 90),(R (R Z7835 u52 52) u116 116),(R u76 Z574 76)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5097 u84 84),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R Z2267 u12 12),(R Z5631 u96 96),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3211,Z6733,Z3211,Z3211⟩⟩,⟨⟨Z758,(R Z4459 u96 96),Z758,Z758⟩,⟨(R u102 Z1755 102),(R Z5241 u96 96),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2472,Z5788,Z2472,Z2472⟩,⟨Z3472,Z6939,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3559,Z7035,(R u1 Z17 1)⟩,⟨(R u1 Z819 1),Z4590,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1817,Z5277,Z1817,Z1817⟩,⟨(R u121 Z2535 121),Z5815,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3789,(R (R Z7305 u52 52) u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u93 Z1064 93),(R Z4937 u90 90),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u7 Z1995 7),(R Z5379 u90 90),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6046,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4123 u84 84),(R Z7714 u108 108),(R u1 Z398 1)⟩,⟨(R u57 Z1239 57),Z5044,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2160 u58 58),Z5486,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z2955 121),(R Z6434 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u93 Z635 93),(R Z4300 u90 90),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u93 Z1594 93),(R Z5156 u84 84),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u126 Z2380 126),Z5663,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3324,(R Z6802 u108 108),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3632,Z7079,(R u65 Z33 65)⟩,⟨Z864,Z4640,Z864,Z864⟩,⟨Z1857,Z5302,Z1857,Z1857⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z5840,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u102 Z293 102),Z3835,(R Z7464 u108 108),(R u102 Z293 102)⟩,⟨(R Z1123 u94 94),Z4960,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2038,(R Z5395 u90 90),Z2038,Z2038⟩,⟨Z2851,Z6122,Z2851,Z2851⟩⟩,⟨⟨Z459,(R Z4191 u90 90),(R (R (R Z7761 u28 28) u52 52) u116 116),Z459⟩,⟨(R Z1363 u28 28),(R Z5063 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2204,(R Z5593 u96 96),Z2204,Z2204⟩,⟨(R u57 Z3030 57),(R (R Z6554 u28 28) u108 108),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z689,Z4364,Z689,Z689⟩,⟨(R u65 Z1695 65),(R Z5189 u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2426,Z5690,Z2426,Z2426⟩,⟨Z3373,Z6864,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3707,(R (R Z7165 u52 52) u116 116),(R u65 Z65 65)⟩,⟨Z917,Z4708,Z917,Z917⟩,⟨(R u102 Z1903 102),(R Z5322 u90 90),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2659,Z5859,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z327 71),Z3882,(R Z7535 u108 108),(R u71 Z327 71)⟩,⟨(R u71 Z1158 71),Z4995,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u102 Z2069 102),(R Z5411 u90 90),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨Z2869,Z6214,Z2869,Z2869⟩⟩,⟨⟨(R Z518 u12 12),Z4236,(R Z7812 u108 108),(R Z518 u12 12)⟩,⟨Z1389,(R (R Z5081 u84 84) u90 90),Z1389,Z1389⟩,⟨Z2243,(R Z5619 u96 96),Z2243,Z2243⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6690 u108 108),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4442 u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1736,(R Z5209 u96 96),Z1736,Z1736⟩,⟨Z2444,Z5771,Z2444,Z2444⟩,⟨Z3424,(R Z6907 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z141,Z3756,(R Z7250 u28 28),Z141⟩,⟨Z973,(R Z4916 u84 84),Z973,Z973⟩,⟨(R u102 Z1965 102),(R Z5353 u90 90),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2746,Z5974,Z2746,Z2746⟩⟩,⟨⟨(R u7 Z343 7),(R Z4071 u96 96),(R Z7623 u108 108),(R u7 Z343 7)⟩,⟨Z1197,Z5027,Z1197,Z1197⟩,⟨(R u121 Z2112 121),(R Z5442 u96 96),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z2925 u116 116) u128 128),Z6330,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4278 u90 90),(R (R (R Z7851 u52 52) u108 108) u116 116),(R u76 Z580 76)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z5118 u84 84) u96 96),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5636 u96 96),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6744 u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z779 u12 12),(R Z4467 u96 96),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1762,(R Z5245 u96 96),Z1762,Z1762⟩,⟨(R (R Z2480 u46 46) u64 64),Z5792,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3498,(R (R Z6969 u52 52) u116 116),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3568,Z7050,(R u65 Z21 65)⟩,⟨(R u1 Z828 1),Z4599,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1822,Z5284,Z1822,Z1822⟩,⟨(R u121 Z2544 121),Z5820,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R Z269 u38 38),Z3805,(R (R Z7395 u52 52) u116 116),(R Z269 u38 38)⟩,⟨Z1077,(R Z4943 u90 90),Z1077,Z1077⟩,⟨(R u71 Z2010 71),(R Z5383 u90 90),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2826,Z6066,Z2826,Z2826⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4138 u84 84) u96 96),(R (R (R Z7728 u52 52) u108 108) u116 116),(R u65 Z418 65)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5048,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R Z2183 u108 108),Z5496,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u121 Z2962 121),(R Z6454 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z647,(R Z4306 u90 90),Z647,Z647⟩,⟨(R Z1604 u96 96),(R Z5166 u84 84),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u126 (R u102 Z2388 102) 126),Z5669,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3333,(R (R Z6816 u52 52) u116 116),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3644,(R (R Z7105 u52 52) u116 116),(R u1 Z37 1)⟩,⟨Z877,Z4651,Z877,Z877⟩,⟨(R (R Z1868 u108 108) u116 116),Z5307,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R Z2610 u116 116),Z5845,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u7 Z309 7),Z3858,(R (R Z7477 u52 52) u116 116),(R u7 Z309 7)⟩,⟨(R Z1128 u94 94),(R Z4982 u96 96),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2053 u38 38),(R Z5399 u90 90),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z2855,Z6138,Z2855,Z2855⟩⟩,⟨⟨(R u76 Z467 76),(R Z4202 u96 96),(R (R (R Z7766 u28 28) u52 52) u116 116),(R u76 Z467 76)⟩,⟨Z1369,(R Z5067 u84 84),Z1369,Z1369⟩,⟨Z2213,(R Z5597 u96 96),Z2213,Z2213⟩,⟨(R u57 Z3034 57),(R (R Z6594 u52 52) u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z703 u94 94),(R Z4422 u96 96),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1703 65),(R (R Z5195 u90 90) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2430,Z5697,Z2430,Z2430⟩,⟨Z3380,(R Z6870 u108 108),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3716,(R (R Z7172 u52 52) u116 116),(R u65 Z69 65)⟩,⟨Z940,Z4719,Z940,Z940⟩,⟨(R u102 Z1951 102),(R Z5326 u90 90),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R Z2663 u116 116),Z5865,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z331 71),(R Z3923 u96 96),(R (R (R Z7562 u52 52) u108 108) u116 116),(R u71 Z331 71)⟩,⟨(R u71 Z1167 71),Z5012,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2073,(R Z5415 u90 90),Z2073,Z2073⟩,⟨Z2875,Z6234,Z2875,Z2875⟩⟩,⟨⟨(R u76 Z523 76),Z4251,(R Z7819 u108 108),(R u76 Z523 76)⟩,⟨Z1393,(R (R Z5085 u84 84) u90 90),Z1393,Z1393⟩,⟨Z2248,(R Z5623 u96 96),Z2248,Z2248⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R Z6710 u52 52) u116 116),(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4447 u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u102 Z1744 102),Z5214,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2450,Z5777,Z2450,Z2450⟩,⟨Z3430,Z6924,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3760,(R Z7274 u108 108),(R Z165 u12 12)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z4921 u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u102 Z1973 102),(R Z5357 u90 90),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R Z2766 u125 125),Z5994,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z363 71),Z4091,(R (R Z7630 u52 52) u116 116),(R u71 Z363 71)⟩,⟨Z1203,Z5031,Z1203,Z1203⟩,⟨(R u121 Z2121 121),Z5451,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z2930 u116 116) u128 128),(R Z6362 u28 28),(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4283 u90 90),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5123 u84 84) u96 96),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2325,(R Z5640 u96 96),Z2325,Z2325⟩,⟨Z3256,(R Z6760 u108 108),Z3256,Z3256⟩⟩,⟨⟨(R Z784 u12 12),Z4510,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1788,Z5251,Z1788,Z1788⟩,⟨(R (R Z2501 u108 108) u128 128),Z5797,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3505,(R Z6996 u28 28),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3519,(R Z7018 u108 108),(R u1 Z5 1)⟩,⟨(R u76 Z797 76),Z4563,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1799,Z5269,Z1799,Z1799⟩,⟨Z2507,Z5805,Z2507,Z2507⟩⟩,⟨⟨(R Z190 u84 84),Z3778,(R (R (R Z7288 u52 52) u108 108) u116 116),(R Z190 u84 84)⟩,⟨Z1046,Z4929,Z1046,Z1046⟩,⟨(R u7 Z1981 7),(R Z5362 u90 90),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2800 126),(R Z6014 u108 108),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4107,(R (R (R Z7683 u52 52) u108 108) u116 116),(R u71 Z368 71)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5036,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2131,Z5475,Z2131,Z2131⟩,⟨(R u57 Z2946 57),Z6390,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R Z4291 u90 90),(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨Z1572,(R Z5137 u84 84),Z1572,Z1572⟩,⟨Z2336,(R Z5645 u96 96),Z2336,Z2336⟩,⟨(R (R Z3261 u125 125) u128 128),Z6786,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3579,(R Z7064 u108 108),(R u65 Z26 65)⟩,⟨(R u65 Z847 65),Z4612,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1831,Z5289,Z1831,Z1831⟩,⟨Z2556,Z5829,Z2556,Z2556⟩⟩,⟨⟨(R u102 Z286 102),Z3825,(R Z7446 u28 28),(R u102 Z286 102)⟩,⟨(R u30 Z1087 30),(R Z4948 u90 90),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u71 Z2019 71),(R Z5388 u90 90),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2831,(R (R Z6094 u52 52) u116 116),Z2831,Z2831⟩⟩,⟨⟨(R u65 Z430 65),(R Z4154 u84 84),(R (R (R Z7746 u28 28) u52 52) u116 116),(R u65 Z430 65)⟩,⟨(R u30 Z1293 30),Z5054,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2189,Z5504,Z2189,Z2189⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6514,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z657,(R Z4318 u96 96),Z657,Z657⟩,⟨Z1659,(R Z5180 u84 84),Z1659,Z1659⟩,⟨Z2401,Z5674,Z2401,Z2401⟩,⟨Z3351,(R (R Z6844 u28 28) u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3656,(R (R Z7150 u52 52) u116 116),(R u1 Z42 1)⟩,⟨Z897,Z4679,Z897,Z897⟩,⟨Z1888,(R (R Z5314 u90 90) u96 96),Z1888,Z1888⟩,⟨(R Z2634 u52 52),Z5850,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z319 71),Z3863,(R (R Z7488 u52 52) u116 116),(R u71 Z319 71)⟩,⟨(R u7 Z1139 7),(R Z4987 u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u102 Z2058 102),(R Z5404 u90 90),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z2860,(R (R Z6162 u52 52) u116 116),Z2860,Z2860⟩⟩,⟨⟨(R u76 Z481 76),Z4215,(R (R Z7780 u52 52) u116 116),(R u76 Z481 76)⟩,⟨Z1378,(R Z5072 u84 84),Z1378,Z1378⟩,⟨Z2233,(R Z5612 u96 96),Z2233,Z2233⟩,⟨(R u121 Z3055 121),(R Z6638 u108 108),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4432 u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1715,(R Z5201 u90 90),Z1715,Z1715⟩,⟨Z2435,Z5756,Z2435,Z2435⟩,⟨Z3388,(R Z6880 u108 108),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3732,(R (R Z7213 u52 52) u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z961,(R (R Z4905 u84 84) u90 90),Z961,Z961⟩,⟨(R u102 Z1956 102),(R (R Z5345 u90 90) u96 96),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2732,Z5870,Z2732,Z2732⟩⟩,⟨⟨(R u7 Z336 7),(R Z4057 u90 90),(R (R Z7593 u28 28) u108 108),(R u7 Z336 7)⟩,⟨(R u71 Z1175 71),Z5017,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2083,(R Z5434 u96 96),Z2083,Z2083⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6294,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z538,(R (R Z4262 u90 90) u96 96),(R Z7829 u108 108),Z538⟩,⟨(R u93 Z1487 93),(R Z5093 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2259,(R Z5628 u96 96),Z2259,Z2259⟩,⟨(R u126 Z3205 126),(R Z6727 u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4455 u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1752,(R Z5238 u96 96),Z1752,Z1752⟩,⟨Z2459,Z5785,Z2459,Z2459⟩,⟨Z3469,Z6931,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3546,(R Z7031 u108 108),(R u1 Z14 1)⟩,⟨Z811,Z4582,Z811,Z811⟩,⟨Z1814,Z5274,Z1814,Z1814⟩,⟨(R u57 Z2521 57),Z5810,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3784,Z7299,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1056,Z4934,Z1056,Z1056⟩,⟨(R u7 Z1990 7),(R Z5376 u90 90),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2809 126),Z6030,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4118,(R (R (R Z7695 u28 28) u52 52) u116 116),(R u1 Z389 1)⟩,⟨(R (R Z1233 u84 84) u96 96),Z5040,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2151,Z5482,Z2151,Z2151⟩,⟨(R u121 Z2951 121),Z6414,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u93 Z628 93),(R Z4297 u90 90),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u93 Z1590 93),(R Z5153 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2345 u125 125),(R Z5649 u96 96),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3319,Z6793,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3613,Z7075,(R u65 Z30 65)⟩,⟨(R u65 Z854 65),Z4627,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1845,Z5296,Z1845,Z1845⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z5834,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z290,Z3829,Z7458,Z290⟩,⟨Z1108,(R Z4953 u96 96),Z1108,Z1108⟩,⟨Z2024,(R Z5392 u90 90),Z2024,Z2024⟩,⟨Z2836,Z6110,Z2836,Z2836⟩⟩,⟨⟨Z447,(R Z4186 u84 84),(R (R (R Z7752 u28 28) u52 52) u116 116),Z447⟩,⟨Z1355,(R Z5058 u84 84),Z1355,Z1355⟩,⟨Z2196,(R Z5590 u96 96),Z2196,Z2196⟩,⟨(R u57 Z3021 57),(R Z6542 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z679,Z4338,Z679,Z679⟩,⟨(R u65 Z1689 65),(R Z5184 u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2408,Z5686,Z2408,Z2408⟩,⟨Z3357,(R Z6852 u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3690,(R (R Z7156 u52 52) u116 116),(R u65 Z62 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4691,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u102 Z1899 102),(R Z5319 u90 90),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2655,Z5856,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z324 71),Z3875,(R Z7518 u108 108),(R u71 Z324 71)⟩,⟨(R u7 Z1146 7),Z4992,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2064,(R Z5408 u90 90),Z2064,Z2064⟩,⟨Z2865,Z6182,Z2865,Z2865⟩⟩,⟨⟨(R Z514 u12 12),Z4223,(R (R Z7801 u52 52) u116 116),(R Z514 u12 12)⟩,⟨Z1386,(R (R Z5078 u84 84) u90 90),Z1386,Z1386⟩,⟨(R Z2239 u108 108),(R Z5616 u96 96),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u121 Z3059 121),(R Z6674 u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4438 u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1732,(R Z5205 u90 90),Z1732,Z1732⟩,⟨Z2440,Z5765,Z2440,Z2440⟩,⟨Z3415,Z6894,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3738,(R Z7223 u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z968 u84 84),(R Z4913 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u102 Z1961 102),(R (R Z5349 u90 90) u96 96),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R (R Z2743 u54 54) u61 61),Z5958,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z340 7),Z4062,(R Z7614 u108 108),(R u7 Z340 7)⟩,⟨Z1191,Z5021,Z1191,Z1191⟩,⟨(R u57 Z2093 57),(R Z5438 u96 96),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2908,(R Z6310 u28 28),Z2908,Z2908⟩⟩,⟨⟨(R u76 Z575 76),(R Z4274 u90 90),(R (R (R Z7844 u52 52) u108 108) u116 116),(R u76 Z575 76)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5100 u84 84),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2295,(R Z5632 u96 96),Z2295,Z2295⟩,⟨Z3231,Z6740,Z3231,Z3231⟩⟩,⟨⟨Z768,(R Z4462 u96 96),Z768,Z768⟩,⟨(R u102 Z1756 102),(R Z5242 u96 96),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R (R Z2475 u46 46) u64 64),Z5789,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3475,(R Z6942 u108 108),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3560,(R (R Z7036 u52 52) u116 116),(R u1 Z18 1)⟩,⟨(R u1 Z823 1),Z4592,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1818,Z5281,Z1818,Z1818⟩,⟨(R u121 Z2538 121),Z5816,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3792,(R (R (R Z7360 u28 28) u52 52) u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u93 Z1067 93),(R (R Z4939 u90 90) u96 96),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u7 Z1996 7),(R Z5380 u90 90),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2816 126),Z6050,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4124 u84 84),(R (R Z7716 u52 52) u116 116),(R u1 Z402 1)⟩,⟨(R u57 Z1250 57),Z5045,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5488,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2956 121),Z6438,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u93 Z637 93),(R Z4302 u90 90),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u93 Z1595 93),(R Z5158 u84 84),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z5664,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3326,(R (R Z6804 u52 52) u116 116),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3633,Z7081,(R u65 Z34 65)⟩,⟨Z868,Z4642,Z868,Z868⟩,⟨(R (R Z1865 u108 108) u116 116),Z5303,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z2596,Z5841,Z2596,Z2596⟩⟩,⟨⟨Z294,Z3837,Z7465,Z294⟩,⟨(R Z1124 u94 94),Z4964,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2047,(R Z5396 u90 90),Z2047,Z2047⟩,⟨Z2852,Z6126,Z2852,Z2852⟩⟩,⟨⟨(R Z461 u12 12),(R Z4192 u90 90),(R (R Z7763 u28 28) u108 108),(R Z461 u12 12)⟩,⟨(R Z1364 u28 28),(R Z5064 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2207,(R Z5594 u96 96),Z2207,Z2207⟩,⟨(R u57 Z3031 57),(R Z6558 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z699 u94 94),Z4366,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1698 65),(R Z5191 u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2427,Z5691,Z2427,Z2427⟩,⟨Z3375,(R Z6865 u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3708,(R Z7167 u108 108),(R u65 Z66 65)⟩,⟨Z922,Z4711,Z922,Z922⟩,⟨(R u102 Z1905 102),(R Z5323 u90 90),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2660 u116 116),Z5861,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z328 71),Z3883,Z7549,(R u71 Z328 71)⟩,⟨(R u71 Z1161 71),Z4999,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u102 Z2070 102),(R Z5412 u90 90),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2872,(R Z6218 u108 108),Z2872,Z2872⟩⟩,⟨⟨Z519,Z4239,(R (R (R Z7813 u52 52) u108 108) u116 116),Z519⟩,⟨Z1390,(R (R Z5082 u84 84) u90 90),Z1390,Z1390⟩,⟨Z2244,(R Z5620 u96 96),Z2244,Z2244⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R Z6694 u52 52) u108 108) u116 116),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4443 u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1740,Z5210,Z1740,Z1740⟩,⟨Z2446,Z5772,Z2446,Z2446⟩,⟨Z3425,Z6919,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3757,(R (R Z7253 u28 28) u108 108),(R Z162 u12 12)⟩,⟨Z976,(R Z4917 u84 84),Z976,Z976⟩,⟨(R u102 Z1966 102),(R Z5354 u90 90),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2757,Z5978,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z344 7),(R Z4072 u96 96),(R (R Z7625 u52 52) u116 116),(R u7 Z344 7)⟩,⟨Z1198,Z5028,Z1198,Z1198⟩,⟨(R u121 Z2115 121),Z5446,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z6334 u108 108),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4279 u90 90),(R (R Z7852 u52 52) u116 116),(R u76 Z583 76)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5119 u84 84) u96 96),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5637 u96 96),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z6746 u52 52) u116 116),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R Z780 u12 12),Z4478,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1765,(R Z5246 u96 96),Z1765,Z1765⟩,⟨Z2482,Z5793,Z2482,Z2482⟩,⟨Z3500,(R (R Z6980 u52 52) u116 116),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3572,Z7052,(R u65 Z22 65)⟩,⟨Z833,Z4602,Z833,Z833⟩,⟨Z1823,Z5285,Z1823,Z1823⟩,⟨(R u121 Z2547 121),Z5821,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R Z270 u38 38),Z3806,(R Z7407 u108 108),(R Z270 u38 38)⟩,⟨(R u30 Z1078 30),(R Z4944 u90 90),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u71 Z2012 71),(R Z5384 u90 90),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2827,Z6074,Z2827,Z2827⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4139 u84 84) u96 96),(R (R Z7730 u52 52) u116 116),(R u65 Z421 65)⟩,⟨(R u121 Z1276 121),Z5050,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2185 u108 108),Z5497,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u121 Z2963 121),(R Z6478 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z652,(R Z4307 u90 90),Z652,Z652⟩,⟨(R u30 Z1608 30),(R Z5169 u84 84),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u126 Z2390 126),Z5670,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3335,Z6832,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3645,(R Z7132 u28 28),(R u1 Z38 1)⟩,⟨Z879,Z4658,Z879,Z879⟩,⟨(R (R Z1869 u108 108) u116 116),Z5308,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨Z2611,Z5846,Z2611,Z2611⟩⟩,⟨⟨(R u7 Z310 7),Z3859,(R (R Z7481 u52 52) u116 116),(R u7 Z310 7)⟩,⟨Z1129,(R Z4983 u96 96),Z1129,Z1129⟩,⟨(R Z2054 u38 38),(R Z5400 u90 90),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2856,Z6142,Z2856,Z2856⟩⟩,⟨⟨(R u76 Z470 76),(R Z4203 u96 96),(R (R (R Z7768 u28 28) u52 52) u116 116),(R u76 Z470 76)⟩,⟨Z1372,(R Z5068 u84 84),Z1372,Z1372⟩,⟨Z2215,(R Z5608 u96 96),Z2215,Z2215⟩,⟨(R u121 Z3045 121),Z6602,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z704 u94 94),(R Z4423 u96 96),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1704 65),(R Z5196 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2431,Z5701,Z2431,Z2431⟩,⟨Z3382,(R Z6874 u108 108),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3718,(R Z7178 u28 28),(R u65 Z70 65)⟩,⟨Z942,Z4727,Z942,Z942⟩,⟨(R u102 Z1952 102),(R (R Z5340 u90 90) u96 96),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R Z2664 u116 116),Z5866,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z332 71),Z3967,(R (R Z7566 u52 52) u116 116),(R u71 Z332 71)⟩,⟨(R u71 Z1169 71),Z5013,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2074,(R Z5416 u90 90),Z2074,Z2074⟩,⟨Z2876,Z6242,Z2876,Z2876⟩⟩,⟨⟨(R u76 Z525 76),Z4252,(R (R Z7821 u52 52) u116 116),(R u76 Z525 76)⟩,⟨(R u76 Z1430 76),(R (R Z5086 u84 84) u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2250,(R Z5624 u96 96),Z2250,Z2250⟩,⟨(R (R Z3120 u108 108) u128 128),Z6713,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4448 u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1746,Z5216,Z1746,Z1746⟩,⟨Z2451,Z5779,Z2451,Z2451⟩,⟨Z3443,Z6925,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3762,(R (R Z7276 u52 52) u116 116),(R Z166 u12 12)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z4924 u96 96),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u102 Z1974 102),(R Z5358 u90 90),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R Z2767 u125 125),Z5998,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z364 71),Z4093,(R (R Z7632 u52 52) u116 116),(R u71 Z364 71)⟩,⟨Z1205,Z5032,Z1205,Z1205⟩,⟨(R u121 Z2123 121),Z5453,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2939 57),Z6370,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4286 u90 90),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5124 u84 84) u96 96),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2328,(R Z5641 u96 96),Z2328,Z2328⟩,⟨Z3257,Z6761,Z3257,Z3257⟩⟩,⟨⟨(R u76 Z785 76),Z4511,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1789,Z5254,Z1789,Z1789⟩,⟨(R (R Z2503 u108 108) u128 128),Z5798,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3509,(R (R (R Z6999 u28 28) u52 52) u116 116),Z3509,Z3509⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3521,(R (R Z7020 u52 52) u116 116),(R u1 Z6 1)⟩,⟨Z799,Z4567,Z799,Z799⟩,⟨Z1805,Z5270,Z1805,Z1805⟩,⟨(R u57 Z2509 57),Z5806,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z194,Z3780,(R (R Z7290 u52 52) u116 116),Z194⟩,⟨(R u93 Z1051 93),Z4930,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u7 Z1984 7),(R Z5373 u90 90),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2803 126),Z6018,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z369 71),Z4111,(R Z7690 u28 28),(R u71 Z369 71)⟩,⟨(R (R Z1230 u84 84) u96 96),Z5037,(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2136,Z5476,Z2136,Z2136⟩,⟨(R u57 Z2947 57),(R (R Z6394 u52 52) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),(R Z4292 u90 90),(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨(R Z1574 u29 29),(R Z5148 u84 84),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2339,(R Z5646 u96 96),Z2339,Z2339⟩,⟨(R Z3263 u125 125),Z6788,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3606,(R Z7072 u28 28),(R u65 Z27 65)⟩,⟨(R u65 Z849 65),Z4614,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1833,Z5291,Z1833,Z1833⟩,⟨Z2560,Z5830,Z2560,Z2560⟩⟩,⟨⟨Z287,Z3826,(R (R Z7449 u28 28) u108 108),Z287⟩,⟨Z1088,(R Z4949 u90 90),Z1088,Z1088⟩,⟨(R u71 Z2021 71),(R Z5389 u90 90),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2832,Z6098,Z2832,Z2832⟩⟩,⟨⟨(R u65 Z431 65),(R Z4162 u84 84),(R Z7749 u28 28),(R u65 Z431 65)⟩,⟨(R u30 Z1305 30),Z5055,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2191,Z5506,Z2191,Z2191⟩,⟨Z3018,(R Z6518 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u30 Z658 30),(R Z4319 u96 96),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u1 Z1663 1),(R Z5181 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2402,Z5678,Z2402,Z2402⟩,⟨Z3352,(R (R (R Z6846 u28 28) u52 52) u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3661,Z7153,(R u1 Z43 1)⟩,⟨Z909,Z4683,Z909,Z909⟩,⟨(R Z1893 u38 38),(R Z5315 u90 90),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2635 u52 52),Z5852,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z320 71),Z3864,(R Z7497 u108 108),(R u71 Z320 71)⟩,⟨(R u7 Z1141 7),(R Z4988 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u102 Z2059 102),(R Z5405 u90 90),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z2862,Z6166,Z2862,Z2862⟩⟩,⟨⟨Z484,Z4219,(R (R (R Z7792 u52 52) u108 108) u116 116),Z484⟩,⟨Z1379,(R (R Z5073 u84 84) u90 90),Z1379,Z1379⟩,⟨(R Z2236 u108 108),(R Z5613 u96 96),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u121 Z3056 121),Z6642,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4434 u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1720,(R Z5202 u90 90),Z1720,Z1720⟩,⟨Z2437,Z5758,Z2437,Z2437⟩,⟨Z3390,(R (R Z6881 u52 52) u116 116),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3733,Z7216,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z964 u84 84),(R (R Z4908 u84 84) u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u102 Z1957 102),(R (R Z5346 u90 90) u96 96),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2735,Z5871,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z337 7),(R Z4058 u90 90),(R (R (R Z7595 u28 28) u52 52) u116 116),(R u7 Z337 7)⟩,⟨Z1182,Z5018,Z1182,Z1182⟩,⟨(R u57 Z2086 57),(R Z5435 u96 96),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6298,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z545,(R (R Z4263 u90 90) u96 96),(R (R Z7830 u52 52) u116 116),Z545⟩,⟨(R u93 Z1490 93),(R Z5095 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2264 u12 12),(R Z5629 u96 96),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u126 Z3207 126),(R (R Z6729 u52 52) u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4456 u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1753,(R Z5239 u96 96),Z1753,Z1753⟩,⟨Z2461,Z5786,Z2461,Z2461⟩,⟨Z3470,(R Z6936 u28 28),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3547,(R (R (R Z7032 u52 52) u108 108) u116 116),(R u1 Z15 1)⟩,⟨(R u1 Z814 1),Z4586,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1815,Z5275,Z1815,Z1815⟩,⟨(R u57 Z2522 57),Z5812,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3786,Z7300,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u93 Z1058 93),Z4935,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u7 Z1992 7),(R Z5377 u90 90),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z6034,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4119,Z7705,(R u1 Z392 1)⟩,⟨(R (R Z1234 u84 84) u96 96),Z5041,(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5483,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2952 121),Z6418,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z629,(R Z4298 u90 90),Z629,Z629⟩,⟨(R u93 Z1591 93),(R Z5154 u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2346 u125 125),(R Z5651 u96 96),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3321,Z6794,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3619,Z7077,(R u65 Z31 65)⟩,⟨(R u65 Z856 65),Z4635,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1848,Z5297,Z1848,Z1848⟩,⟨(R (R Z2584 u52 52) u58 58),Z5837,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u102 Z291 102),Z3830,(R (R Z7459 u52 52) u116 116),(R u102 Z291 102)⟩,⟨Z1114,Z4957,Z1114,Z1114⟩,⟨Z2030,(R Z5393 u90 90),Z2030,Z2030⟩,⟨Z2842,Z6114,Z2842,Z2842⟩⟩,⟨⟨Z450,(R Z4189 u90 90),(R (R (R Z7757 u28 28) u52 52) u116 116),Z450⟩,⟨Z1358,(R (R Z5060 u84 84) u96 96),Z1358,Z1358⟩,⟨Z2198,(R Z5591 u96 96),Z2198,Z2198⟩,⟨(R u57 Z3022 57),(R Z6546 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z680,Z4340,Z680,Z680⟩,⟨(R u65 Z1692 65),(R Z5186 u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2413,Z5687,Z2413,Z2413⟩,⟨Z3359,(R (R Z6854 u52 52) u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3691,(R Z7163 u108 108),(R u65 Z63 65)⟩,⟨(R Z915 u90 90),Z4702,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u102 Z1900 102),(R Z5320 u90 90),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2657,Z5857,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z325 71),Z3880,(R (R Z7520 u52 52) u116 116),(R u71 Z325 71)⟩,⟨(R u7 Z1148 7),Z4993,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u102 Z2067 102),(R Z5409 u90 90),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z2866,(R Z6194 u28 28),Z2866,Z2866⟩⟩,⟨⟨(R Z515 u12 12),Z4227,Z7809,(R Z515 u12 12)⟩,⟨Z1387,(R (R Z5079 u84 84) u90 90),Z1387,Z1387⟩,⟨(R Z2240 u108 108),(R Z5617 u96 96),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u121 Z3060 121),Z6678,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4439 u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1734 u38 38),(R Z5206 u90 90),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2441,Z5766,Z2441,Z2441⟩,⟨Z3417,(R Z6897 u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3739,(R (R Z7225 u52 52) u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z969,(R Z4914 u84 84),Z969,Z969⟩,⟨(R u102 Z1962 102),(R (R Z5350 u90 90) u96 96),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R (R Z2744 u54 54) u61 61),Z5962,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4069 u96 96),(R (R Z7616 u52 52) u116 116),(R u7 Z341 7)⟩,⟨Z1193,Z5022,Z1193,Z1193⟩,⟨(R u57 Z2095 57),(R Z5439 u96 96),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2914,Z6314,Z2914,Z2914⟩⟩,⟨⟨(R u76 Z577 76),(R Z4275 u90 90),(R (R Z7846 u52 52) u116 116),(R u76 Z577 76)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z5115 u84 84) u96 96),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2310,(R Z5633 u96 96),Z2310,Z2310⟩,⟨(R (R Z3232 u61 61) u64 64),Z6741,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z774,(R Z4463 u96 96),Z774,Z774⟩,⟨(R u102 Z1757 102),(R Z5243 u96 96),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R (R Z2477 u46 46) u64 64),Z5790,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3477,(R (R Z6944 u52 52) u116 116),Z3477,Z3477⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3563,Z7044,(R u65 Z19 65)⟩,⟨(R u1 Z825 1),Z4594,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1819,Z5282,Z1819,Z1819⟩,⟨(R u121 Z2541 121),Z5817,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3801,(R (R Z7390 u52 52) u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1072,(R Z4940 u90 90),Z1072,Z1072⟩,⟨(R u7 Z1997 7),(R Z5381 u90 90),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6058,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4125 u84 84) u90 90),(R Z7723 u108 108),(R u1 Z404 1)⟩,⟨(R u57 Z1251 57),Z5046,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5492,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2957 121),(R (R Z6442 u52 52) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u93 Z641 93),(R Z4303 u90 90),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1597,(R Z5162 u84 84),Z1597,Z1597⟩,⟨(R u126 Z2384 126),Z5665,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3327,Z6810,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z35,Z3641,(R Z7091 u108 108),Z35⟩,⟨Z871,Z4646,Z871,Z871⟩,⟨(R Z1866 u108 108),Z5304,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2607 u116 116),Z5842,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u7 Z302 7),Z3840,(R (R Z7466 u52 52) u116 116),(R u7 Z302 7)⟩,⟨(R Z1126 u94 94),(R Z4979 u96 96),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2050,(R Z5397 u90 90),Z2050,Z2050⟩,⟨Z2853,(R Z6130 u28 28),Z2853,Z2853⟩⟩,⟨⟨(R Z462 u12 12),Z4194,(R (R (R (R Z7764 u28 28) u52 52) u108 108) u116 116),(R Z462 u12 12)⟩,⟨(R Z1365 u28 28),(R Z5065 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2210,(R Z5595 u96 96),Z2210,Z2210⟩,⟨(R u57 Z3032 57),(R (R (R Z6562 u28 28) u52 52) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z701 u94 94),Z4367,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1700 65),(R Z5192 u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2428,Z5692,Z2428,Z2428⟩,⟨Z3376,Z6866,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3710,(R (R (R Z7168 u52 52) u108 108) u116 116),(R u65 Z67 65)⟩,⟨Z926,Z4715,Z926,Z926⟩,⟨Z1914,(R Z5324 u90 90),Z1914,Z1914⟩,⟨(R Z2661 u116 116),Z5863,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z329 71),Z3884,(R (R Z7550 u52 52) u116 116),(R u71 Z329 71)⟩,⟨(R u71 Z1163 71),Z5000,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u102 Z2071 102),(R Z5413 u90 90),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z2873,Z6222,Z2873,Z2873⟩⟩,⟨⟨(R u76 Z520 76),Z4240,(R Z7814 u108 108),(R u76 Z520 76)⟩,⟨Z1391,(R (R Z5083 u84 84) u90 90),Z1391,Z1391⟩,⟨Z2245,(R Z5621 u96 96),Z2245,Z2245⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z6702 u52 52) u116 116),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4445 u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1741,Z5212,Z1741,Z1741⟩,⟨Z2448,Z5773,Z2448,Z2448⟩,⟨Z3427,Z6921,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3758,(R (R (R Z7255 u28 28) u52 52) u116 116),(R Z163 u12 12)⟩,⟨Z982,(R Z4919 u84 84),Z982,Z982⟩,⟨(R u102 Z1971 102),(R Z5355 u90 90),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨Z2758,Z5986,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z361 71),Z4082,(R Z7627 u108 108),(R u71 Z361 71)⟩,⟨Z1200,Z5029,Z1200,Z1200⟩,⟨(R u121 Z2117 121),Z5449,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2928 u128 128),Z6338,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4280 u90 90),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z5120 u84 84) u96 96),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5638 u96 96),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3254,(R Z6754 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R Z781 u12 12),Z4486,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1773,Z5248,Z1773,Z1773⟩,⟨Z2489,Z5794,Z2489,Z2489⟩,⟨Z3501,(R Z6982 u28 28),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3574,(R Z7058 u28 28),(R u65 Z23 65)⟩,⟨(R u65 Z840 65),Z4607,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1825,Z5286,Z1825,Z1825⟩,⟨(R u121 Z2548 121),Z5823,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R Z271 u38 38),Z3808,(R (R Z7409 u52 52) u116 116),(R Z271 u38 38)⟩,⟨Z1079,(R Z4945 u90 90),Z1079,Z1079⟩,⟨(R u71 Z2013 71),(R Z5385 u90 90),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2828,Z6082,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4140 u84 84) u96 96),Z7731,(R u65 Z422 65)⟩,⟨(R u121 Z1277 121),Z5051,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2186 u108 108),Z5498,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z6486 u52 52) u116 116),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z653,(R Z4308 u90 90),Z653,Z653⟩,⟨Z1614,(R Z5170 u84 84),Z1614,Z1614⟩,⟨(R u126 (R u102 Z2391 102) 126),Z5671,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3337,(R (R Z6837 u52 52) u116 116),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3647,(R Z7134 u28 28),(R u1 Z39 1)⟩,⟨Z882,Z4659,Z882,Z882⟩,⟨(R (R Z1870 u108 108) u116 116),Z5309,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R Z2612 u116 116),Z5847,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u7 Z314 7),Z3860,(R Z7483 u108 108),(R u7 Z314 7)⟩,⟨(R u7 Z1132 7),(R Z4984 u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2055,(R Z5401 u90 90),Z2055,Z2055⟩,⟨Z2857,Z6150,Z2857,Z2857⟩⟩,⟨⟨Z473,(R Z4204 u96 96),Z7769,Z473⟩,⟨Z1373,(R Z5069 u84 84),Z1373,Z1373⟩,⟨Z2226,(R Z5609 u96 96),Z2226,Z2226⟩,⟨(R u121 Z3046 121),(R Z6614 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z705,(R Z4429 u96 96),Z705,Z705⟩,⟨Z1706,(R Z5198 u90 90),Z1706,Z1706⟩,⟨Z2432,Z5707,Z2432,Z2432⟩,⟨Z3384,(R (R Z6876 u52 52) u116 116),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3719,Z7194,(R u65 Z71 65)⟩,⟨Z943,Z4730,Z943,Z943⟩,⟨(R u102 Z1953 102),(R (R Z5342 u90 90) u96 96),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2665,Z5867,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z333 71),(R Z4049 u84 84),Z7581,(R u71 Z333 71)⟩,⟨(R u71 Z1171 71),Z5014,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2075,(R Z5417 u90 90),Z2075,Z2075⟩,⟨Z2877,(R Z6254 u28 28),Z2877,Z2877⟩⟩,⟨⟨(R u76 Z526 76),(R Z4254 u90 90),(R (R Z7825 u52 52) u116 116),(R u76 Z526 76)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R Z5087 u84 84) u90 90),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨Z2253,(R Z5625 u96 96),Z2253,Z2253⟩,⟨(R (R Z3121 u108 108) u116 116),Z6715,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4450 u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u102 Z1749 102),Z5218,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2452,Z5780,Z2452,Z2452⟩,⟨Z3445,Z6927,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3763,(R Z7283 u108 108),(R u76 Z178 76)⟩,⟨(R (R Z996 u28 28) u52 52),Z4925,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u102 Z1975 102),(R Z5359 u90 90),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R Z2769 u125 125),Z6002,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z365 71),Z4094,(R (R Z7641 u52 52) u116 116),(R u71 Z365 71)⟩,⟨Z1207,Z5033,Z1207,Z1207⟩,⟨(R u121 Z2125 121),Z5465,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2940 57),Z6374,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R Z4287 u90 90),(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨Z1553,(R (R Z5125 u84 84) u96 96),Z1553,Z1553⟩,⟨Z2330,(R Z5642 u96 96),Z2330,Z2330⟩,⟨(R (R Z3258 u125 125) u128 128),(R (R Z6762 u52 52) u116 116),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z788,Z4554,Z788,Z788⟩,⟨Z1790,Z5256,Z1790,Z1790⟩,⟨(R Z2504 u128 128),Z5799,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3510,Z7001,Z3510,Z3510⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3524,(R Z7023 u108 108),(R u1 Z7 1)⟩,⟨(R u76 Z802 76),Z4575,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1808,Z5272,Z1808,Z1808⟩,⟨(R u57 Z2512 57),Z5808,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3782,(R (R Z7292 u52 52) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1053,Z4931,Z1053,Z1053⟩,⟨(R u7 Z1986 7),(R Z5374 u90 90),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u102 Z2806 102) 126),(R (R Z6022 u52 52) u116 116),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4114,(R Z7692 u28 28),(R u71 Z370 71)⟩,⟨(R Z1231 u84 84),Z5038,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2140,Z5478,Z2140,Z2140⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6406,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z599,(R Z4294 u90 90),Z599,Z599⟩,⟨(R Z1577 u29 29),(R Z5150 u84 84),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R Z2342 u125 125),(R Z5647 u96 96),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3317,(R Z6789 u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3610,Z7073,(R u65 Z28 65)⟩,⟨(R u65 Z851 65),Z4618,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1836,Z5292,Z1836,Z1836⟩,⟨Z2570,Z5831,Z2570,Z2570⟩⟩,⟨⟨(R u102 Z288 102),Z3827,(R Z7450 u28 28),(R u102 Z288 102)⟩,⟨Z1103,(R Z4950 u90 90),Z1103,Z1103⟩,⟨(R u71 Z2022 71),(R Z5390 u90 90),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2833,Z6102,Z2833,Z2833⟩⟩,⟨⟨Z436,(R Z4182 u84 84),(R (R Z7750 u28 28) u108 108),Z436⟩,⟨(R (R Z1312 u28 28) u58 58),Z5056,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2193,(R Z5588 u96 96),Z2193,Z2193⟩,⟨(R u57 Z3019 57),(R (R Z6526 u52 52) u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z663,(R Z4320 u96 96),Z663,Z663⟩,⟨(R u1 Z1666 1),(R Z5182 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2404,Z5679,Z2404,Z2404⟩,⟨Z3353,Z6848,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3663,(R Z7154 u108 108),(R u1 Z44 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z4686,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1894 u38 38),(R Z5317 u90 90),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2637 u52 52),Z5853,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z321 71),Z3866,(R (R Z7499 u52 52) u116 116),(R u71 Z321 71)⟩,⟨(R u7 Z1143 7),(R Z4989 u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2061,(R Z5406 u90 90),Z2061,Z2061⟩,⟨Z2863,Z6174,Z2863,Z2863⟩⟩,⟨⟨(R Z491 u90 90),Z4221,(R Z7793 u108 108),(R Z491 u90 90)⟩,⟨Z1381,(R (R (R Z5075 u84 84) u90 90) u96 96),Z1381,Z1381⟩,⟨(R Z2237 u108 108),(R Z5614 u96 96),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u121 Z3057 121),(R (R Z6646 u52 52) u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4435 u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1726,(R Z5203 u90 90),Z1726,Z1726⟩,⟨Z2438,Z5759,Z2438,Z2438⟩,⟨Z3412,(R (R Z6883 u52 52) u116 116),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3735,(R Z7217 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z966 u84 84),(R Z4911 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u102 Z1959 102),(R (R Z5347 u90 90) u96 96),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R (R Z2740 u54 54) u61 61),Z5872,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4059 u90 90),(R (R Z7603 u52 52) u116 116),(R u7 Z338 7)⟩,⟨Z1187,Z5019,Z1187,Z1187⟩,⟨(R u57 Z2089 57),(R Z5436 u96 96),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z2903 u52 52) u64 64),Z6302,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4264 u90 90) u96 96),(R (R Z7832 u52 52) u116 116),(R u76 Z573 76)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5096 u84 84),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R Z2266 u12 12),(R Z5630 u96 96),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z6732,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z754,(R Z4458 u96 96),Z754,Z754⟩,⟨Z1754,(R Z5240 u96 96),Z1754,Z1754⟩,⟨Z2463,Z5787,Z2463,Z2463⟩,⟨Z3471,Z6938,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3550,(R (R Z7034 u52 52) u116 116),(R u1 Z16 1)⟩,⟨(R u1 Z817 1),Z4587,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1816,Z5276,Z1816,Z1816⟩,⟨(R u57 Z2525 57),Z5814,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3787,(R Z7303 u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u93 Z1060 93),Z4936,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u7 Z1993 7),(R Z5378 u90 90),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2813 126),Z6042,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4122 u84 84),(R Z7708 u108 108),(R u1 Z395 1)⟩,⟨Z1235,Z5042,Z1235,Z1235⟩,⟨(R (R Z2159 u46 46) u58 58),Z5484,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2953 121),Z6422,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u93 Z631 93),(R Z4299 u90 90),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u93 Z1592 93),(R Z5155 u84 84),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u126 Z2377 126),(R Z5652 u96 96),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3323,Z6799,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,(R Z7078 u108 108),(R u65 Z32 65)⟩,⟨Z859,Z4639,Z859,Z859⟩,⟨Z1851,Z5301,Z1851,Z1851⟩,⟨(R (R Z2585 u54 54) u58 58),Z5838,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u102 Z292 102),Z3833,Z7463,(R u102 Z292 102)⟩,⟨Z1121,Z4958,Z1121,Z1121⟩,⟨Z2036,(R Z5394 u90 90),Z2036,Z2036⟩,⟨Z2848,Z6118,Z2848,Z2848⟩⟩,⟨⟨Z458,(R Z4190 u90 90),(R (R Z7759 u28 28) u108 108),Z458⟩,⟨(R Z1362 u28 28),(R Z5061 u84 84),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2202,(R Z5592 u96 96),Z2202,Z2202⟩,⟨(R u57 Z3029 57),(R Z6550 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z683,Z4362,Z683,Z683⟩,⟨(R u65 Z1694 65),(R Z5187 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2423,Z5689,Z2423,Z2423⟩,⟨Z3372,(R (R Z6861 u52 52) u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3696,Z7164,(R u65 Z64 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z4706,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u102 Z1902 102),(R Z5321 u90 90),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2658,Z5858,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z326 71),Z3881,(R (R (R Z7529 u28 28) u52 52) u116 116),(R u71 Z326 71)⟩,⟨(R u7 Z1149 7),Z4994,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u102 Z2068 102),(R Z5410 u90 90),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨Z2868,Z6206,Z2868,Z2868⟩⟩,⟨⟨(R Z517 u12 12),Z4231,(R (R Z7810 u52 52) u116 116),(R Z517 u12 12)⟩,⟨Z1388,(R (R Z5080 u84 84) u90 90),Z1388,Z1388⟩,⟨Z2241,(R Z5618 u96 96),Z2241,Z2241⟩,⟨Z3071,(R (R Z6682 u52 52) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z723 7),(R Z4440 u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1735 u38 38),(R Z5207 u90 90),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2443,Z5768,Z2443,Z2443⟩,⟨Z3422,(R (R Z6899 u52 52) u116 116),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3754,Z7241,(R u71 (R u65 Z127 65) 71)⟩,⟨Z971,(R Z4915 u84 84),Z971,Z971⟩,⟨(R u102 Z1963 102),(R (R Z5351 u90 90) u96 96),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R Z2745 u61 61),Z5970,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4070 u96 96),(R (R Z7621 u52 52) u116 116),(R u7 Z342 7)⟩,⟨Z1195,Z5023,Z1195,Z1195⟩,⟨(R u57 Z2102 57),(R Z5440 u96 96),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2920,Z6322,Z2920,Z2920⟩⟩,⟨⟨(R u76 Z578 76),(R Z4276 u90 90),(R (R (R Z7849 u52 52) u108 108) u116 116),(R u76 Z578 76)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5117 u84 84) u96 96),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5634 u96 96),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6743,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z778,(R Z4466 u96 96),Z778,Z778⟩,⟨Z1758,(R Z5244 u96 96),Z1758,Z1758⟩,⟨(R (R Z2478 u46 46) u64 64),Z5791,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3489,(R (R Z6957 u52 52) u116 116),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3564,(R Z7049 u108 108),(R u65 Z20 65)⟩,⟨(R u1 Z827 1),Z4598,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1820,Z5283,Z1820,Z1820⟩,⟨(R u121 Z2542 121),Z5818,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z268,Z3803,(R Z7392 u108 108),Z268⟩,⟨Z1076,(R Z4942 u90 90),Z1076,Z1076⟩,⟨(R u71 Z2007 71),(R Z5382 u90 90),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2825,(R Z6062 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4126 u84 84) u90 90),(R Z7727 u108 108),(R u65 Z415 65)⟩,⟨(R Z1256 u29 29),Z5047,(R Z1256 u29 29),(R Z1256 u29 29)⟩,⟨Z2180,Z5495,Z2180,Z2180⟩,⟨(R u121 Z2961 121),Z6450,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u93 Z644 93),(R Z4304 u90 90),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1598,(R Z5163 u84 84),Z1598,Z1598⟩,⟨(R u126 Z2386 126),Z5666,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3328,Z6811,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3642,(R (R Z7093 u52 52) u116 116),(R u1 Z36 1)⟩,⟨Z875,Z4647,Z875,Z875⟩,⟨(R Z1867 u116 116),Z5306,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R Z2608 u116 116),Z5844,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u7 Z304 7),Z3854,(R (R Z7472 u52 52) u116 116),(R u7 Z304 7)⟩,⟨(R Z1127 u94 94),(R Z4981 u96 96),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2052 u38 38),(R Z5398 u90 90),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z2854,Z6134,Z2854,Z2854⟩⟩,⟨⟨(R Z464 u12 12),Z4195,(R (R Z7765 u28 28) u108 108),(R Z464 u12 12)⟩,⟨(R Z1366 u28 28),(R Z5066 u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2212,(R Z5596 u96 96),Z2212,Z2212⟩,⟨(R u57 Z3033 57),(R Z6586 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z702 u94 94),(R Z4421 u96 96),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1701 65),(R Z5193 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2429,Z5696,Z2429,Z2429⟩,⟨Z3378,(R (R Z6867 u52 52) u116 116),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3713,(R (R Z7170 u52 52) u116 116),(R u65 Z68 65)⟩,⟨Z938,Z4716,Z938,Z938⟩,⟨Z1923,(R Z5325 u90 90),Z1923,Z1923⟩,⟨(R Z2662 u116 116),Z5864,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z330 71),Z3885,(R Z7561 u108 108),(R u71 Z330 71)⟩,⟨(R u71 Z1165 71),Z5001,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u102 Z2072 102),(R Z5414 u90 90),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2874,(R (R Z6226 u52 52) u116 116),Z2874,Z2874⟩⟩,⟨⟨(R u76 Z522 76),Z4248,(R (R Z7815 u52 52) u116 116),(R u76 Z522 76)⟩,⟨Z1392,(R (R Z5084 u84 84) u90 90),Z1392,Z1392⟩,⟨Z2247,(R Z5622 u96 96),Z2247,Z2247⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6706,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4446 u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u102 Z1743 102),Z5213,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2449,Z5774,Z2449,Z2449⟩,⟨Z3428,(R Z6922 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z164,Z3759,Z7269,Z164⟩,⟨(R (R Z992 u28 28) u52 52),(R Z4920 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u102 Z1972 102),(R Z5356 u90 90),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2761,(R Z5990 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z362 71),Z4086,(R (R (R Z7628 u52 52) u108 108) u116 116),(R u71 Z362 71)⟩,⟨Z1201,Z5030,Z1201,Z1201⟩,⟨(R u121 Z2119 121),Z5450,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z2929 u116 116) u128 128),(R (R Z6342 u52 52) u116 116),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4282 u90 90),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5121 u84 84) u96 96),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R Z2321 u61 61),(R Z5639 u96 96),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3255,Z6757,Z3255,Z3255⟩⟩,⟨⟨(R Z783 u12 12),Z4506,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1787,Z5249,Z1787,Z1787⟩,⟨Z2495,Z5796,Z2495,Z2495⟩,⟨Z3503,(R (R Z6990 u52 52) u116 116),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3575,Z7060,(R u65 Z24 65)⟩,⟨(R u65 Z843 65),Z4610,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1827,Z5287,Z1827,Z1827⟩,⟨(R u121 Z2550 121),Z5825,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R Z272 u38 38),Z3818,(R (R Z7421 u52 52) u116 116),(R Z272 u38 38)⟩,⟨(R u30 Z1081 30),(R Z4946 u90 90),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u71 Z2016 71),(R Z5386 u90 90),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2829,(R Z6086 u108 108),Z2829,Z2829⟩⟩,⟨⟨(R u65 Z424 65),(R Z4149 u84 84),(R (R Z7732 u52 52) u116 116),(R u65 Z424 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5052,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2187,Z5501,Z2187,Z2187⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6502,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z654,(R Z4310 u90 90),Z654,Z654⟩,⟨(R u30 Z1620 30),(R Z5172 u84 84),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u126 Z2393 126),Z5672,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3339,(R Z6841 u28 28),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3649,(R (R (R Z7135 u28 28) u52 52) u116 116),(R u1 Z40 1)⟩,⟨Z883,Z4666,Z883,Z883⟩,⟨Z1871,Z5310,Z1871,Z1871⟩,⟨Z2613,Z5848,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z317 7),Z3861,(R (R (R Z7484 u52 52) u108 108) u116 116),(R u7 Z317 7)⟩,⟨(R u7 Z1135 7),(R Z4985 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2056 u38 38),(R Z5402 u90 90),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨Z2858,(R Z6154 u108 108),Z2858,Z2858⟩⟩,⟨⟨(R u76 Z477 76),Z4207,(R Z7772 u108 108),(R u76 Z477 76)⟩,⟨Z1374,(R Z5070 u84 84),Z1374,Z1374⟩,⟨Z2228,(R Z5610 u96 96),Z2228,Z2228⟩,⟨(R u121 Z3047 121),(R (R Z6622 u52 52) u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4430 u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1712,(R Z5199 u90 90),Z1712,Z1712⟩,⟨Z2433,Z5754,Z2433,Z2433⟩,⟨Z3385,(R Z6878 u108 108),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z88,Z3722,(R Z7198 u108 108),Z88⟩,⟨Z954,Z4731,Z954,Z954⟩,⟨(R u102 Z1954 102),(R (R Z5343 u90 90) u96 96),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2719,Z5868,Z2719,Z2719⟩⟩,⟨⟨Z334,(R Z4050 u84 84),(R (R Z7586 u52 52) u116 116),Z334⟩,⟨(R u71 Z1172 71),Z5015,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2076,(R Z5431 u96 96),Z2076,Z2076⟩,⟨Z2878,(R Z6278 u108 108),Z2878,Z2878⟩⟩,⟨⟨(R u76 Z529 76),(R Z4255 u90 90),(R Z7827 u108 108),(R u76 Z529 76)⟩,⟨(R u93 Z1484 93),(R (R Z5089 u84 84) u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2254,(R Z5626 u96 96),Z2254,Z2254⟩,⟨(R (R (R Z3123 u108 108) u116 116) u128 128),Z6716,(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z3123 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4451 u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u102 Z1750 102),(R Z5235 u96 96),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2453,Z5782,Z2453,Z2453⟩,⟨Z3446,(R Z6928 u108 108),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3775,(R (R Z7285 u52 52) u116 116),(R u76 Z182 76)⟩,⟨Z1023,Z4927,Z1023,Z1023⟩,⟨(R u102 Z1976 102),(R Z5360 u90 90),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R Z2770 u125 125),Z6006,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z366 71),Z4095,(R (R (R Z7650 u28 28) u52 52) u116 116),(R u71 Z366 71)⟩,⟨Z1212,Z5034,Z1212,Z1212⟩,⟨(R u121 Z2126 121),Z5471,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2941 57),Z6382,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),(R Z4288 u90 90),(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨Z1560,(R (R Z5126 u84 84) u96 96),Z1560,Z1560⟩,⟨Z2332,(R Z5643 u96 96),Z2332,Z2332⟩,⟨(R (R Z3259 u125 125) u128 128),Z6764,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z791 76),Z4559,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1793,Z5257,Z1793,Z1793⟩,⟨(R (R Z2505 u108 108) u128 128),Z5800,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3512,Z7013,Z3512,Z3512⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39657 ok39657)
