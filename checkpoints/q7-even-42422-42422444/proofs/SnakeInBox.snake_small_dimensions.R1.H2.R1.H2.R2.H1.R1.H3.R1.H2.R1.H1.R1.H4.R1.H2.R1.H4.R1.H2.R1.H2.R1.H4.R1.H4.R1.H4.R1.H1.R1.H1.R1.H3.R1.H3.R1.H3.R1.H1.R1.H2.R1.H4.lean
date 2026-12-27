import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s27448 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408231) (lf 90117) (lf 90117)) (node (lf 2885984291) (lf 85767007715356) (lf 2885984291) (lf 2885984291)) (node (lf 55530505150531) (lf 1053967664244621388) (lf 55530505150531) (lf 55530505150531)) (lf 131407411765419)) (node (node (lf 221195) (lf 85770967285788) (lf 221195) (lf 221195)) (node (lf 1450121) (lf 1053936877918847020) (lf 1450121) (lf 1450121)) (node (lf 7449731143) (lf 6124985639985762959368) (lf 7449731143) (lf 7449731143)) (lf 2007267)) (node (node (lf 10134659219) (lf 125353386082362) (lf 10134659219) (lf 10134659219)) (node (lf 11216124835161333678096) (lf 9150620987438333214772) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16711950551) (lf 909804097522712588) (lf 16711950551) (lf 16711950551)) (lf 3252619)) (node (node (lf 1253513) (lf 8412417942723020161048) (lf 1253513) (lf 1253513)) (node (lf 1482905) (lf 1080983764853276730) (lf 1482905) (lf 1482905)) (node (lf 7181492323) (lf 8191246163922941165590) (lf 7181492323) (lf 7181492323)) (lf 3211569))) (node (node (node (lf 1138823) (lf 3359091) (lf 1138823) (lf 1138823)) (node (lf 29140078338083) (lf 1026906483658948636) (lf 29140078338083) (lf 29140078338083)) (node (lf 98531217821735768159698950) (lf 1053962166686400596) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 62129856929871)) (node (node (lf 774698310208405636) (lf 94567328596012) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1417261) (lf 9150566939844758159404) (lf 1417261) (lf 1417261)) (node (lf 12396716473473078771728) (lf 7305631303900850290696) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 8121147447)) (node (node (lf 46730922074117) (lf 123154362794060) (lf 46730922074117) (lf 46730922074117)) (node (lf 16174686353) (lf 1116992771199696950) (lf 16174686353) (lf 16174686353)) (node (lf 122060489244874) (lf 6272613642368306118676) (lf 122060489244874) (lf 122060489244874)) (lf 3195149)) (node (node (lf 18143888187405) (lf 981868287690752024) (lf 18143888187405) (lf 18143888187405)) (node (lf 12684992669) (lf 963875879145603136) (lf 12684992669) (lf 12684992669)) (node (lf 57731139018789) (lf 6125057710773940551712) (lf 57731139018789) (lf 57731139018789)) (lf 3244351))) (node (node (node (lf 2483134469) (lf 100064618266635) (lf 2483134469) (lf 2483134469)) (node (lf 12148056197) (lf 8412697168098940895260) (lf 12148056197) (lf 12148056197)) (node (lf 1712265) (lf 1117021358502264916) (lf 1712265) (lf 1712265)) (lf 16040943847)) (node (node (lf 1695883) (lf 963869285364187188) (lf 1695883) (lf 1695883)) (node (lf 8707655931444491223180) (lf 8265006135112823734324) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698602707) (lf 5903624713299868942348) (lf 14698602707) (lf 14698602707)) (lf 25233924214)) (node (node (lf 30238650343447) (lf 126452897726548) (lf 30238650343447) (lf 30238650343447)) (node (lf 1482805) (lf 8855419040162426601526) (lf 1482805) (lf 1482805)) (node (lf 53332690001951) (lf 7674728321559367811092) (lf 53332690001951) (lf 53332690001951)) (lf 3326231)) (node (node (lf 4228128799) (lf 981868287690965016) (lf 4228128799) (lf 4228128799)) (node (lf 1581121) (lf 8855419045659984740416) (lf 1581121) (lf 1581121)) (node (lf 56631493189671) (lf 8191246172719034187814) (lf 56631493189671) (lf 56631493189671)) (lf 3293511))) (node (node (node (lf 319495) (lf 83571944095768) (lf 319495) (lf 319495)) (node (lf 12282290339) (lf 819749695819005996) (lf 12282290339) (lf 12282290339)) (node (lf 5436448843) (lf 8855464095949909688410) (lf 5436448843) (lf 5436448843)) (lf 141303419363505)) (node (node (lf 10805715085) (lf 100064618512438) (lf 10805715085) (lf 10805715085)) (node (lf 11879702695) (lf 1053941275965423668) (lf 11879702695) (lf 11879702695)) (node (lf 12618104419007622332438) (lf 7305586270103599759372) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 140753998954686)) (node (node (lf 13745439023113) (lf 1026940571136852058) (lf 13745439023113) (lf 13745439023113)) (node (lf 12282388647) (lf 128649974612026) (lf 12282388647) (lf 12282388647)) (node (lf 1008928926708973774) (lf 720658410730946582) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3309861)) (node (node (lf 87046200935750735069642768) (lf 9150611964845915668504) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 9445602264933595480224) (lf 1035945568885194828) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9076870067985174806694) (lf 999913473465630800) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359063)))) (node (node (node (node (lf 155659) (lf 3342697) (lf 155659) (lf 155659)) (node (lf 3422904355) (lf 1035913683047759900) (lf 3422904355) (lf 3422904355)) (node (lf 11953868503918561476612) (lf 1080990361923141708) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 1071986469458493610)) (node (node (lf 1269899) (lf 85767544340491) (lf 1269899) (lf 1269899)) (node (lf 58827831894059) (lf 981879282807242796) (lf 58827831894059) (lf 58827831894059)) (node (lf 14966989007) (lf 666607518621007880) (lf 14966989007) (lf 14966989007)) (lf 2023635)) (node (node (lf 10403111059) (lf 131950724382778) (lf 10403111059) (lf 10403111059)) (node (lf 132503030849709) (lf 981884780365168694) (lf 132503030849709) (lf 132503030849709)) (node (lf 2040033) (lf 6124994653782087483412) (lf 2040033) (lf 2040033)) (lf 3326211)) (node (node (lf 85232590831888008332066826) (lf 774702704428941336) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 2039961) (lf 1080987063388209210) (lf 2039961) (lf 2039961)) (node (lf 15504023779) (lf 936831192845123606) (lf 15504023779) (lf 15504023779)) (lf 3195187))) (node (node (node (lf 1204363) (lf 3252619) (lf 1204363) (lf 1204363)) (node (lf 55528894275589) (lf 1116978477548535836) (lf 55528894275589) (lf 55528894275589)) (node (lf 127008023044291) (lf 1035951066443415636) (lf 127008023044291) (lf 127008023044291)) (lf 61030076833839)) (node (node (lf 385041) (lf 94567328743468) (lf 385041) (lf 385041)) (node (lf 26941055082509) (lf 8634103141776224976940) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101206673) (lf 7231871349203642138632) (lf 15101206673) (lf 15101206673)) (lf 2040055)) (node (node (lf 83418980840616371454885892) (lf 131950455947340) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3691421747) (lf 1026920777310175286) (lf 3691421747) (lf 3691421747)) (node (lf 999919527894007962) (lf 720657311219318804) (lf 999919527894007962) (lf 999919527894007962)) (lf 3162383)) (node (node (lf 103914654638235) (lf 864774696439644184) (lf 103914654638235) (lf 103914654638235)) (node (lf 35738356244511) (lf 1035933474257272896) (lf 35738356244511) (lf 35738356244511)) (node (lf 1603336999258325028) (lf 7453232291282698944544) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3375425))) (node (node (node (lf 4630814725) (lf 702645114081869848) (lf 4630814725) (lf 4630814725)) (node (lf 125905692565637) (lf 8412724189696705167388) (lf 125905692565637) (lf 125905692565637)) (node (lf 99739700883462732043010058) (lf 8486484176279750525014) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16040911055)) (node (node (lf 927837190414745734) (lf 1026919680147488820) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 1433647) (lf 981883680853688372) (lf 1433647) (lf 1433647)) (node (lf 14698569875) (lf 6493920523659648335884) (lf 14698569875) (lf 14698569875)) (lf 2007277)) (node (node (lf 84022336846697872777953286) (lf 131948912214023) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 169328347742228) (lf 8855473083357955145782) (lf 169328347742228) (lf 169328347742228)) (node (lf 12913153249393756454942) (lf 936830093333495828) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3195163)) (node (node (lf 6375596059) (lf 1053925882802634776) (lf 6375596059) (lf 6375596059)) (node (lf 175926222913568) (lf 8486529200181396406336) (lf 175926222913568) (lf 175926222913568)) (node (lf 131407143526599) (lf 8191291208715307974694) (lf 131407143526599) (lf 131407143526599)) (lf 3244363))) (node (node (node (lf 1368199) (lf 1026904286984699928) (lf 1368199) (lf 1368199)) (node (lf 15503646887) (lf 981879282807029804) (lf 15503646887) (lf 15503646887)) (node (lf 5436448837) (lf 8634103170363527299168) (lf 5436448837) (lf 5436448837)) (lf 1153054011731837104)) (node (node (lf 11879456905) (lf 1008906381149601846) (lf 11879456905) (lf 11879456905)) (node (lf 12819226795) (lf 8855401024664405458996) (lf 12819226795) (lf 12819226795)) (node (lf 14967038151) (lf 6125012663782550487052) (lf 14967038151) (lf 14967038151)) (lf 2105585)) (node (node (lf 1261021641035644936) (lf 1053962168901124186) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 16577388711) (lf 119852807913530) (lf 16577388711) (lf 16577388711)) (node (lf 1585320401457250336) (lf 738672809240461334) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3260711)) (node (node (lf 106113677893777) (lf 774704902915325980) (lf 106113677893777) (lf 106113677893777)) (node (lf 5570601027) (lf 1008926169741606988) (lf 5570601027) (lf 5570601027)) (lf 66528037642341) (lf 3277151)))) (node (node (node (node (lf 548883) (lf 3162479) (lf 548883) (lf 548883)) (node (lf 15235063971) (lf 8265006121918684200988) (lf 15235063971) (lf 15235063971)) (node (lf 125357547602052) (lf 1026938369496236116) (lf 125357547602052) (lf 125357547602052)) (lf 15906726117)) (node (node (lf 80999653353768227677749252) (lf 981870490002604060) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90068884532267569981440010) (lf 1053936877918912556) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040714443) (lf 6493929528659879837704) (lf 16040714443) (lf 16040714443)) (lf 1728691)) (node (node (lf 14161240211) (lf 963875882433953856) (lf 14161240211) (lf 14161240211)) (node (lf 12953460909) (lf 100061195894838) (lf 12953460909) (lf 12953460909)) (node (lf 1794139) (lf 7305586274501646270484) (lf 1794139) (lf 1794139)) (lf 3547567)) (node (node (lf 981870491076804746) (lf 810731500911099928) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1414164371814629418) (lf 963875879145537600) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15772475619) (lf 6493974574551758274586) (lf 15772475619) (lf 15772475619)) (lf 3473717))) (node (node (node (lf 1597587) (lf 3449251) (lf 1597587) (lf 1597587)) (node (lf 10773348927598900822020) (lf 1026906483659014172) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1630405) (lf 1035953265466703956) (lf 1630405) (lf 1630405)) (lf 132507192090855)) (node (node (lf 647199) (lf 1116987274648551468) (lf 647199) (lf 647199)) (node (lf 97318390292621) (lf 98961147248692) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728595) (lf 8191102041038283653128) (lf 1728595) (lf 1728595)) (lf 2023639)) (node (node (lf 6641530511650192507012) (lf 117656804573268) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3691405347) (lf 8043744286519220420662) (lf 3691405347) (lf 3691405347)) (node (lf 745501) (lf 8191102047635353419796) (lf 745501) (lf 745501)) (lf 3293455)) (node (node (lf 103914386137229) (lf 83568521478168) (lf 103914386137229) (lf 103914386137229)) (node (lf 34638576148511) (lf 8043744292016778559552) (lf 34638576148511) (lf 34638576148511)) (node (lf 1099004218327990436) (lf 8781397864592202580000) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3547567))) (node (node (node (lf 13221601413) (lf 810731505138958360) (lf 13221601413) (lf 13221601413)) (node (lf 56628540137507) (lf 8855473069064303984668) (lf 56628540137507) (lf 56628540137507)) (node (lf 129206509461699) (lf 8855464093750886432854) (lf 129206509461699) (lf 129206509461699)) (lf 62129856913489)) (node (node (lf 5435957261) (lf 1080962875676033076) (lf 5435957261) (lf 5435957261)) (node (lf 7449485359) (lf 1053941275965358132) (lf 7449485359) (lf 7449485359)) (node (lf 5704818709) (lf 7453151215494289850380) (lf 5704818709) (lf 5704818709)) (lf 17248936127)) (node (node (lf 100615582834835) (lf 136348770959444) (lf 100615582834835) (lf 100615582834835)) (node (lf 1499191) (lf 1008911876090232890) (lf 1499191) (lf 1499191)) (node (lf 123710025195727) (lf 6272586621870053474326) (lf 123710025195727) (lf 123710025195727)) (lf 3326235)) (node (node (lf 1318945) (lf 8855401009271242670104) (lf 1318945) (lf 1318945)) (node (lf 12953575585) (lf 123151745450060) (lf 12953575585) (lf 12953575585)) (node (lf 135805726941351) (lf 891820485338775620) (lf 135805726941351) (lf 135805726941351)) (lf 3211601))) (node (node (node (lf 9739988966106397196292) (lf 1053925885017407512) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1368229) (lf 864785692092792876) (lf 1368229) (lf 1368229)) (node (lf 5436465227) (lf 1103464381204840456) (lf 5436465227) (lf 5436465227)) (lf 1153054011597390000)) (node (node (lf 14027202705) (lf 1053942377691824182) (lf 14027202705) (lf 14027202705)) (node (lf 16040583343) (lf 8855419039062914973748) (lf 16040583343) (lf 16040583343)) (node (lf 16577650839) (lf 6125039685380314759180) (lf 16577650839) (lf 16577650839)) (lf 17249018081)) (node (node (lf 10805780631) (lf 1035951068658057312) (lf 10805780631) (lf 10805780631)) (node (lf 135801968320663) (lf 128649974677562) (lf 135801968320663) (lf 135801968320663)) (node (lf 123710025113761) (lf 747680008495218710) (lf 123710025113761) (lf 123710025113761)) (lf 3195179)) (node (node (lf 123708011454609) (lf 810733700471226396) (lf 123708011454609) (lf 123708011454609)) (node (lf 14161584323) (lf 1080983764853276748) (lf 14161584323) (lf 14161584323)) (lf 58830516477995) (lf 3408225)))) (node (node (node (node (lf 1138821) (lf 3309935) (lf 1138821) (lf 1138821)) (node (lf 12013887651) (lf 85767544733724) (lf 12013887651) (lf 12013887651)) (node (lf 12027664488512300269574) (lf 1117010363385823316) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 15906676909)) (node (node (lf 95118293082253) (lf 1116978478555529244) (lf 95118293082253) (lf 95118293082253)) (node (lf 8633859947400709554314) (lf 8855401020266358947884) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1712209) (lf 675614717875765256) (lf 1712209) (lf 1712209)) (lf 2007221)) (node (node (lf 46732801122323) (lf 5637767179) (lf 46732801122323) (lf 46732801122323)) (node (lf 132504104607917) (lf 1026920777310109750) (lf 132504104607917) (lf 132504104607917)) (node (lf 52232909840411) (lf 6272586620770541846548) (lf 52232909840411) (lf 52232909840411)) (lf 3227913)) (node (node (lf 18143888236565) (lf 819738700165857304) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953559213) (lf 1035933474257207360) (lf 12953559213) (lf 12953559213)) (node (lf 15772442787) (lf 7305658335394219212826) (lf 15772442787) (lf 15772442787)) (lf 3359035))) (node (node (node (lf 872488965) (lf 3187075) (lf 872488965) (lf 872488965)) (node (lf 125905692565667) (lf 1116978477548601372) (lf 125905692565667) (lf 125905692565667)) (node (lf 1630345) (lf 1053968763756265556) (lf 1630345) (lf 1630345)) (lf 16175194343)) (node (node (lf 1187975) (lf 864790093561856052) (lf 1187975) (lf 1187975)) (node (lf 130304007577741) (lf 1035926877187293236) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107619411) (lf 891787499989942280) (lf 6107619411) (lf 6107619411)) (lf 16577650871)) (node (node (lf 810733705035423876) (lf 123154631229524) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 12148170899) (lf 8265123229802647207990) (lf 12148170899) (lf 12148170899)) (node (lf 696397) (lf 765693307493105684) (lf 696397) (lf 696397)) (lf 3211543)) (node (node (lf 846763051944411276) (lf 1035911484024651800) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953575607) (lf 8265123235300205346880) (lf 12953575607) (lf 12953575607)) (node (lf 61029942616135) (lf 7010528450110397169700) (lf 61029942616135) (lf 61029942616135)) (lf 3162439))) (node (node (node (lf 7231862348606289805445) (lf 864774700399067160) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10847144912192639614982) (lf 8486313016404165951532) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1053955576127045770) (lf 8634085152666482901082) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 1657386792662138960)) (node (node (lf 3288604689) (lf 864791193073483830) (lf 3288604689) (lf 3288604689)) (node (lf 4228243495) (lf 981883680853753908) (lf 4228243495) (lf 4228243495)) (node (lf 65427317907527) (lf 8781316788803793485836) (lf 65427317907527) (lf 65427317907527)) (lf 16577716415)) (node (node (lf 963870386017198214) (lf 1026938371845161046) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 11437512784544503578662) (lf 119852807847994) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610245099727) (lf 6493974572352735019030) (lf 122610245099727) (lf 122610245099727)) (lf 3178789)) (node (node (lf 53328528777233) (lf 8412724187497681911832) (lf 53328528777233) (lf 53328528777233)) (node (lf 106115557105825) (lf 131948912214092) (lf 106115557105825) (lf 106115557105825)) (node (lf 1108016365720846502) (lf 8781560015069509140550) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3342675))) (node (node (node (lf 1122437) (lf 810733704162213916) (lf 1122437) (lf 1122437)) (node (lf 1368201) (lf 981879282807177260) (lf 1368201) (lf 1368201)) (node (lf 5302214727) (lf 5460866824533992112136) (lf 5302214727) (lf 5302214727)) (lf 811059)) (node (node (lf 5570207763) (lf 9060384826) (lf 5570207763) (lf 5570207763)) (node (lf 62126769446957) (lf 8855464075059188760628) (lf 62126769446957) (lf 62126769446957)) (node (lf 122609976533143) (lf 7305658327697637818380) (lf 122609976533143) (lf 122609976533143)) (lf 3162371)) (node (node (lf 1253527) (lf 1080992560946429963) (lf 1253527) (lf 1253527)) (node (lf 1581239) (lf 1080981565829988410) (lf 1581239) (lf 1581239)) (node (lf 1153045214564843680) (lf 8191120063133374562326) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3391789)) (node (node (lf 1008911880453062800) (lf 819740899189112860) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 15235342531) (lf 1053965465221333068) (lf 15235342531) (lf 15235342531)) (lf 131407546245323) (lf 3391845))))) (node (node (node (node (node (lf 155653) (lf 3457383) (lf 155653) (lf 155653)) (node (lf 2886000675) (lf 85767544586268) (lf 2886000675) (lf 2886000675)) (node (lf 55531042021443) (lf 1080989262411497548) (lf 55531042021443) (lf 55531042021443)) (lf 129207851638955)) (node (node (lf 352267) (lf 85771235721244) (lf 352267) (lf 352267)) (node (lf 96768164659336) (lf 1080958476085723180) (lf 96768164659336) (lf 96768164659336)) (node (lf 7449862223) (lf 7010429355525432049672) (lf 7449862223) (lf 7449862223)) (lf 2007251)) (node (node (lf 10403094675) (lf 125353654517818) (lf 10403094675) (lf 10403094675)) (node (lf 11216124835161333661712) (lf 9150666023434607001652) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 15101255833) (lf 999876090070286348) (lf 15101255833) (lf 15101255833)) (lf 3260675)) (node (node (lf 1269787) (lf 8855139800492854706200) (lf 1269787) (lf 1269787)) (node (lf 2039989) (lf 1117012562409111610) (lf 2039989) (lf 2039989)) (node (lf 6913024067) (lf 891795196571336726) (lf 6913024067) (lf 6913024067)) (lf 3244337))) (node (node (node (lf 1204359) (lf 3391859) (lf 1204359) (lf 1204359)) (node (lf 55528894275619) (lf 1035913683047907356) (lf 55528894275619) (lf 55528894275619)) (node (lf 15503777987) (lf 1080983764853276756) (lf 15503777987) (lf 15503777987)) (lf 62129856897103)) (node (node (lf 774704907479523466) (lf 94563100622855) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 26941055131685) (lf 8412724198492798189612) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101206735) (lf 8191075019440519381000) (lf 15101206735) (lf 15101206735)) (lf 7986798679)) (node (node (lf 46732801155093) (lf 123154631229516) (lf 46732801155093) (lf 46732801155093)) (node (lf 132504104607889) (lf 963870381587464246) (lf 132504104607889) (lf 132504104607889)) (node (lf 122060489244826) (lf 7010483405318030360596) (lf 122060489244826) (lf 122060489244826)) (lf 3244301)) (node (node (lf 2214830101) (lf 1026904284635545624) (lf 2214830101) (lf 2214830101)) (node (lf 864795044384964764) (lf 981890277923520576) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1603338648727339076) (lf 6494001599448057430048) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3277119))) (node (node (node (lf 4630618117) (lf 9060384779) (lf 4630618117) (lf 4630618117)) (node (lf 15369412773) (lf 8486484144393913319452) (lf 15369412773) (lf 15369412773)) (node (lf 114362498449544) (lf 1117024657037197396) (lf 114362498449544) (lf 114362498449544)) (lf 131407411994831)) (node (node (lf 1433735) (lf 981883683873701940) (lf 1433735) (lf 1433735)) (node (lf 8707709976289488486540) (lf 8412580087702768582708) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14430134467) (lf 6051198665889813790732) (lf 14430134467) (lf 14430134467)) (lf 25233924200)) (node (node (lf 47830836387863) (lf 126450682986507) (lf 47830836387863) (lf 47830836387863)) (node (lf 169328347856932) (lf 9150566945342316298294) (lf 169328347856932) (lf 169328347856932)) (node (lf 52232909938767) (lf 882786897804951572) (lf 52232909938767) (lf 52232909938767)) (lf 3490073)) (node (node (lf 6375612447) (lf 1008889885857841176) (lf 6375612447) (lf 6375612447)) (node (lf 35738356162593) (lf 9150566950839874437184) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029808136231) (lf 8191264187117543702566) (lf 61029808136231) (lf 61029808136231)) (lf 3342663))) (node (node (node (lf 581639) (lf 83572212531224) (lf 581639) (lf 581639)) (node (lf 15503515811) (lf 8043600165833586163756) (lf 15503515811) (lf 15503515811)) (node (lf 44535388921869) (lf 9150612001129799385178) (lf 44535388921869) (lf 44535388921869)) (lf 132507057660081)) (node (node (lf 11879456909) (lf 100064886947894) (lf 11879456909) (lf 11879456909)) (node (lf 12819243183) (lf 1080962874132299828) (lf 12819243183) (lf 12819243183)) (node (lf 12618104422856248573974) (lf 675616916899020812) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 140753462083774)) (node (node (lf 18143619768329) (lf 1035947770123173978) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819292327) (lf 131948912148538) (lf 12819292327) (lf 12819292327)) (node (lf 1843297) (lf 8781370837496880168982) (lf 1843297) (lf 1843297)) (lf 3162407)) (node (node (lf 87046201075363972919787536) (lf 8855473066865280729112) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1597507) (lf 1053959967663112268) (lf 1597507) (lf 1597507)) (lf 62129454243941) (lf 3490135)))) (node (node (node (node (lf 286731) (lf 3391851) (lf 286731) (lf 286731)) (node (lf 11208532131) (lf 1080949679992553500) (lf 11208532131) (lf 11208532131)) (node (lf 11953940561512599404548) (lf 1117019159478976588) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 1062978719843958954)) (node (node (lf 1400971) (lf 85771235786780) (lf 1400971) (lf 1400971)) (node (lf 58827831861283) (lf 1008900880974118956) (lf 58827831861283) (lf 58827831861283)) (node (lf 16040730831) (lf 5903633718300100444168) (lf 16040730831) (lf 16040730831)) (lf 2023603)) (node (node (lf 12013723795) (lf 105562176585792) (lf 12013723795) (lf 12013723795)) (node (lf 12953460911) (lf 864791189114060854) (lf 12953460911) (lf 12953460911)) (node (lf 1843353) (lf 6272568606372032331796) (lf 1843353) (lf 1843353)) (lf 3449251)) (node (node (lf 85232590957989897410068490) (lf 8043555118842196099096) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1116998272919437464) (lf 1035953265466703930) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 15772459235) (lf 999881587628425238) (lf 15772459235) (lf 15772459235)) (lf 3375413))) (node (node (node (lf 1335435) (lf 3375481) (lf 1335435) (lf 1335435)) (node (lf 10773132750418740527108) (lf 963856087936303132) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 127008023109831) (lf 1053965465221333076) (lf 127008023109831) (lf 127008023109831)) (lf 110620845065368920025317422)) (node (node (lf 647185) (lf 94567328809004) (lf 647185) (lf 647185)) (node (lf 1351106279510458404) (lf 819754093328646196) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16174948497) (lf 7305658325498614562824) (lf 16174948497) (lf 16174948497)) (lf 16712130791)) (node (node (lf 99516339626131) (lf 131948912148491) (lf 99516339626131) (lf 99516339626131)) (node (lf 3959857203) (lf 1035927976699134006) (lf 3959857203) (lf 3959857203)) (node (lf 794715) (lf 6272631656766815633428) (lf 794715) (lf 794715)) (lf 3211535)) (node (node (lf 86322065875085) (lf 864774696976515096) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738356211759) (lf 1053947873035190336) (lf 35738356211759) (lf 35738356211759)) (node (lf 130307497435301) (lf 7674593220167616217120) (lf 130307497435301) (lf 130307497435301)) (lf 3408193))) (node (node (node (lf 9463472261) (lf 774702707851493400) (lf 9463472261) (lf 9463472261)) (node (lf 125906229436549) (lf 8855446047466539712540) (lf 125906229436549) (lf 125906229436549)) (node (lf 99740291179273090748661770) (lf 8634058128869695373398) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16040911023)) (node (node (lf 1187857) (lf 1026919680415924276) (lf 1187857) (lf 1187857)) (node (lf 3288719403) (lf 1008905279020564532) (lf 3288719403) (lf 3288719403)) (node (lf 981902380672499858) (lf 7010429357724455305228) (lf 981902380672499858) (lf 981902380672499858)) (lf 2007229)) (node (node (lf 84023517438318590189256710) (lf 131950455947348) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12148170901) (lf 105558217064506) (lf 12148170901) (lf 12148170901)) (node (lf 12913153249393488019486) (lf 999880488116797460) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3244315)) (node (node (lf 4228112407) (lf 1080947480969510936) (lf 4228112407) (lf 4228112407)) (node (lf 12953575613) (lf 8855464081656258527296) (lf 12953575613) (lf 12953575613)) (node (lf 131407143526567) (lf 7305703380186586021930) (lf 131407143526567) (lf 131407143526567)) (lf 3260747))) (node (node (node (lf 1630343) (lf 1026904287253135384) (lf 1630343) (lf 1630343)) (node (lf 127005875364007) (lf 1008900880973905964) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388872717) (lf 8855473106447699329120) (lf 44535388872717) (lf 44535388872717)) (lf 1085498367919390896)) (node (node (lf 14026940553) (lf 1026920779659116598) (lf 14026940553) (lf 14026940553)) (node (lf 16040452267) (lf 8265123228703135580212) (lf 16040452267) (lf 16040452267)) (node (lf 14967038103) (lf 6272586616372495335436) (lf 14967038103) (lf 14967038103)) (lf 2105569)) (node (node (lf 1261025489527685128) (lf 1117012563684425818) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 105015642841255) (lf 123151745450042) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101321425) (lf 7305658333195195957270) (lf 15101321425) (lf 15101321425)) (lf 3309863)) (node (node (lf 123705863938193) (lf 774704903452196892) (lf 123705863938193) (lf 123705863938193)) (node (lf 5033746499) (lf 1026940568519524428) (lf 5033746499) (lf 5033746499)) (lf 1621357445551800420) (lf 3318163)))) (node (node (node (node (lf 548899) (lf 3244399) (lf 548899) (lf 548899)) (node (lf 11476983971) (lf 8412580074508629049372) (lf 11476983971) (lf 11476983971)) (node (lf 1630279) (lf 1035945568885194836) (lf 1630279) (lf 1630279)) (lf 15906726061)) (node (node (lf 81000833945388945089052676) (lf 1008892087766876188) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 129204361732267) (lf 1080958476085788716) (lf 129204361732267) (lf 129204361732267)) (node (lf 14966972615) (lf 7010438362724686807048) (lf 14966972615) (lf 14966972615)) (lf 1108019663920054450)) (node (node (lf 7748434236364146507923) (lf 1035933476472012864) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879686289) (lf 963870381587398710) (lf 11879686289) (lf 11879686289)) (node (lf 6107586635) (lf 7674521155976508391444) (lf 6107586635) (lf 6107586635)) (lf 3383707)) (node (node (lf 119857237680266) (lf 810731501447970840) (lf 119857237680266) (lf 119857237680266)) (node (lf 1414164371814629402) (lf 981890277923455040) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15504007363) (lf 6272631660065350516762) (lf 15504007363) (lf 15504007363)) (lf 3522869))) (node (node (node (lf 1597603) (lf 3473785) (lf 1597603) (lf 1597603)) (node (lf 11611185315) (lf 1035913683047972892) (lf 11611185315) (lf 11611185315)) (node (lf 13356277897) (lf 1053967664244621396) (lf 13356277897) (lf 13356277897)) (lf 16175194347)) (node (node (lf 647215) (lf 819754097288069172) (lf 647215) (lf 647215)) (node (lf 130304007577771) (lf 98961684119604) (lf 130304007577771) (lf 130304007577771)) (node (lf 5839167571) (lf 747672311913824264) (lf 5839167571) (lf 5839167571)) (lf 2023607)) (node (node (lf 702645114753925252) (lf 117657073008724) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 3691405331) (lf 8412679167994082541622) (lf 3691405331) (lf 3691405331)) (node (lf 794709) (lf 747678908983590932) (lf 794709) (lf 794709)) (lf 3326223)) (node (node (lf 720662262378037388) (lf 981868287690899480) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 96111964126363120197550110) (lf 8412679173491640680512) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1099008066820014244) (lf 855771897110446112) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3178821))) (node (node (node (lf 11074183301) (lf 819738704125280280) (lf 11074183301) (lf 11074183301)) (node (lf 56628540203047) (lf 810742496027377708) (lf 56628540203047) (lf 56628540203047)) (node (lf 129207314800843) (lf 8855473100950141190230) (lf 129207314800843) (lf 129207314800843)) (lf 62129856913457)) (node (node (lf 2214731785) (lf 1080962875944468532) (lf 2214731785) (lf 2214731785)) (node (lf 3154468903) (lf 1080962874132234292) (lf 3154468903) (lf 3154468903)) (node (lf 1531270608053633044) (lf 7674512144379207122956) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 17248805055)) (node (node (lf 819738705199775878) (lf 981902375571374166) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 34638307680295) (lf 1026926274868150330) (lf 34638307680295) (lf 34638307680295)) (node (lf 15101321435) (lf 7305604289999667413014) (lf 15101321435) (lf 15101321435)) (lf 3178785)) (node (node (lf 35736342749209) (lf 8412697165899917639704) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115691323553) (lf 125351037141068) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407143297191) (lf 909834883848290372) (lf 131407143297191) (lf 131407143297191)) (lf 3244369))) (node (node (node (lf 1188959098322862084) (lf 1080947482513244184) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11208532105) (lf 8265006130714777223212) (lf 11208532105) (lf 11208532105)) (node (lf 5436465223) (lf 1103463281961631756) (lf 5436465223) (lf 5436465223)) (lf 974947)) (node (node (lf 7674638256168252833928) (lf 1080963973643681803) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1450033) (lf 8412724202890844700724) (lf 1450033) (lf 1450033)) (node (lf 122609976631495) (lf 6272613637970259607564) (lf 122609976631495) (lf 122609976631495)) (lf 17248952545)) (node (node (lf 10805780631) (lf 1080987064931844192) (lf 10805780631) (lf 10805780631)) (node (lf 9076653868811560468630) (lf 131948912214074) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17248821457) (lf 6494019608349008805910) (lf 17248821457) (lf 17248821457)) (lf 3244331)) (node (node (lf 864779649611399312) (lf 8264952078723155656732) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 15235326147) (lf 1117012562409111628) (lf 15235326147) (lf 15235326147)) (lf 1630363545429098570) (lf 3440993)))) (node (node (node (node (lf 1204357) (lf 3342703) (lf 1204357) (lf 1204357)) (node (lf 15235113123) (lf 963856087936237596) (lf 15235113123) (lf 15235113123)) (node (lf 12027736546106338197510) (lf 1008926169741606996) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1080994218402152620)) (node (node (lf 95118293049477) (lf 1116978478823964700) (lf 95118293049477) (lf 95118293049477)) (node (lf 1053937981860438154) (lf 8265123224305089069100) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 62128917192781) (lf 8781325793804024987656) (lf 62128917192781) (lf 62128917192781)) (lf 2023543)) (node (node (lf 29139004497941) (lf 9328820300) (lf 29139004497941) (lf 29139004497941)) (node (lf 132503030833297) (lf 1035927976699068470) (lf 132503030833297) (lf 132503030833297)) (node (lf 122610245066955) (lf 6493947549655459119124) (lf 122610245066955) (lf 122610245066955)) (lf 3260681)) (node (node (lf 18143888236557) (lf 8855256894083166552088) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953559197) (lf 1053947873035124800) (lf 12953559197) (lf 12953559197)) (node (lf 8634112179769926238370) (lf 8191102050933888303130) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3391803))) (node (node (node (lf 1409359877) (lf 3219847) (lf 1409359877) (lf 1409359877)) (node (lf 12148121765) (lf 8043744272225569259548) (lf 12148121765) (lf 12148121765)) (node (lf 1712325) (lf 1080990361923141716) (lf 1712325) (lf 1712325)) (lf 132507192058031)) (node (node (lf 1433745) (lf 98965375254580) (lf 1433745) (lf 1433745)) (node (lf 130303739076749) (lf 1080962874132086836) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839151171) (lf 909801898499457032) (lf 5839151171) (lf 5839151171)) (lf 2039929)) (node (node (lf 1237015) (lf 125351037140999) (lf 1237015) (lf 1237015)) (node (lf 12282388643) (lf 8412697182392592056374) (lf 12282388643) (lf 12282388643)) (node (lf 696349) (lf 7010555462912068419604) (lf 696349) (lf 696349)) (lf 3227927)) (node (node (lf 846764701413179532) (lf 1053925882802569240) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12953575599) (lf 8412697187890150195264) (lf 12953575599) (lf 12953575599)) (node (lf 61029942616103) (lf 7010555471708161441828) (lf 61029942616103) (lf 61029942616103)) (lf 3211591))) (node (node (node (lf 1105927) (lf 83567984181255) (lf 1105927) (lf 1105927)) (node (lf 10847144912193109417990) (lf 8855247897879028072492) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1053962173398212746) (lf 8855446081551400173658) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 1657386792662138928)) (node (node (lf 5436088337) (lf 100064618446902) (lf 5436088337) (lf 5436088337)) (node (lf 7449468967) (lf 1008905279020630068) (lf 7449468967) (lf 7449468967)) (node (lf 52232641372183) (lf 5682272791614206427148) (lf 52232641372183) (lf 52232641372183)) (lf 16040845503)) (node (node (lf 963870385950048390) (lf 1035945571099918422) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11437512784544503578646) (lf 123151745384506) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14967070935) (lf 7010483406417541988374) (lf 14967070935) (lf 14967070935)) (lf 3195173)) (node (node (lf 35736342700049) (lf 8855446045267516456984) (lf 35736342700049) (lf 35736342700049)) (node (lf 12953460897) (lf 136347495596108) (lf 12953460897) (lf 12953460897)) (node (lf 1071983720075411622) (lf 936857581124190278) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3375445))) (node (node (node (lf 1187977) (lf 819740903148535836) (lf 1187977) (lf 1187977)) (node (lf 1450149) (lf 1008900880974053420) (lf 1450149) (lf 1450149)) (node (lf 6375989323) (lf 6124949611188743929864) (lf 6375989323) (lf 6375989323)) (lf 679987)) (node (node (lf 1812127763) (lf 9328820282) (lf 1812127763) (lf 1812127763)) (node (lf 62126769446929) (lf 9150611980239078457396) (lf 62126769446929) (lf 62126769446929)) (node (lf 135804116066455) (lf 8191102043237306908684) (lf 135804116066455) (lf 135804116066455)) (lf 3187075)) (node (node (lf 10805780629) (lf 6346382606463792283672) (lf 10805780629) (lf 10805780629)) (node (lf 1499289) (lf 1008926169741606970) (lf 1499289) (lf 1499289)) (node (lf 1859683) (lf 7305703369191469744150) (lf 1859683) (lf 1859683)) (lf 3440941)) (node (node (lf 1008911880453030032) (lf 819740899725983772) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 14161633475) (lf 1080987063388209228) (lf 14161633475) (lf 14161633475)) (lf 130307900137643) (lf 3457381))))) (node (node (node (node (node (lf 286725) (lf 3178857) (lf 286725) (lf 286725)) (node (lf 3422871587) (lf 981870486714007580) (lf 3422871587) (lf 3422871587)) (node (lf 55531042086981) (lf 1117018059967332428) (lf 55531042086981) (lf 55531042086981)) (lf 1071986469458690250)) (node (node (lf 614411) (lf 85767544340487) (lf 614411) (lf 614411)) (node (lf 1400875) (lf 1116987273641558060) (lf 1400875) (lf 1400875)) (node (lf 14027448523) (lf 7305577260705321746440) (lf 14027448523) (lf 14027448523)) (lf 2007219)) (node (node (lf 12013707411) (lf 126452897726522) (lf 12013707411) (lf 12013707411)) (node (lf 11879702701) (lf 100060658876470) (lf 11879702701) (lf 11879702701)) (node (lf 2040023) (lf 5682272796012252938260) (lf 2040023) (lf 2040023)) (lf 3293443)) (node (node (lf 50031738724379) (lf 774702702684110872) (lf 50031738724379) (lf 50031738724379)) (node (lf 1581209) (lf 1026943867054456890) (lf 1581209) (lf 1581209)) (node (lf 7181459523) (lf 8781541974282720559126) (lf 7181459523) (lf 7181459523)) (lf 3260721))) (node (node (node (lf 1335431) (lf 3424627) (lf 1335431) (lf 1335431)) (node (lf 29140078338053) (lf 1053928081825824796) (lf 29140078338053) (lf 29140078338053)) (node (lf 15503843527) (lf 1117012562409111636) (lf 15503843527) (lf 15503843527)) (lf 62129856897071)) (node (node (lf 774704907278172292) (lf 94567060308012) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 26941055131661) (lf 8634085127377715462188) (lf 26941055131661) (lf 26941055131661)) (node (lf 16174948559) (lf 720650714149552136) (lf 16174948559) (lf 16174948559)) (lf 7986798647)) (node (node (lf 46732801187861) (lf 126450682920971) (lf 46732801187861) (lf 46732801187861)) (node (lf 8855301943827497320592) (lf 981884780365381686) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 122060489179290) (lf 7305631310497920057364) (lf 122060489179290) (lf 122060489179290)) (lf 3260685)) (node (node (lf 88521223397525) (lf 1035911484024504344) (lf 88521223397525) (lf 88521223397525)) (node (lf 1564735) (lf 1008911876090396736) (lf 1564735) (lf 1564735)) (node (lf 1603338648727339044) (lf 7231871362397781671968) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3309887))) (node (node (node (lf 2483200005) (lf 117656804573195) (lf 2483200005) (lf 2483200005)) (node (lf 15369281669) (lf 8634058096983858167836) (lf 15369281669) (lf 15369281669)) (node (lf 1663051) (lf 8265123247394833252438) (lf 1663051) (lf 1663051)) (lf 16040943823)) (node (node (lf 1695879) (lf 981883684142137396) (lf 1695879) (lf 1695879)) (node (lf 8707709974640019669132) (lf 98961684267060) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430134419) (lf 6124985642184786214924) (lf 14430134419) (lf 14430134419)) (lf 2105581)) (node (node (lf 47832447000599) (lf 128651921014868) (lf 47832447000599) (lf 47832447000599)) (node (lf 169328347856916) (lf 8855446061760190873654) (lf 169328347856916) (lf 169328347856916)) (node (lf 12913153249393756520526) (lf 891794097059708948) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3522841)) (node (node (lf 2080595991) (lf 1026904284635758616) (lf 2080595991) (lf 2080595991)) (node (lf 175926223028272) (lf 8486511185782886891584) (lf 175926223028272) (lf 175926223028272)) (node (lf 108203214782563847118798918) (lf 909818391173873702) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3162443))) (node (node (node (lf 1122439) (lf 981868290979348504) (lf 1122439) (lf 1122439)) (node (lf 12282355879) (lf 94563100737580) (lf 12282355879) (lf 12282355879)) (node (lf 5167996997) (lf 8855491117547673960538) (lf 5167996997) (lf 5167996997)) (lf 141303419117745)) (node (node (lf 14026940557) (lf 963870384875814966) (lf 14026940557) (lf 14026940557)) (node (lf 16040468655) (lf 8043744285419708792884) (lf 16040468655) (lf 16040468655)) (node (lf 14430134471) (lf 5903651734897633214476) (lf 14430134471) (lf 14430134471)) (lf 135255903944894)) (node (node (lf 18143619751945) (lf 1035947770391609434) (lf 18143619751945) (lf 18143619751945)) (node (lf 12819292311) (lf 136347495530554) (lf 12819292311) (lf 12819292311)) (node (lf 53332689952801) (lf 6125057705276382412822) (lf 53332689952801) (lf 53332689952801)) (lf 3211559)) (node (node (lf 88521223381137) (lf 8855491081263790243864) (lf 88521223381137) (lf 88521223381137)) (node (lf 4765294659) (lf 1080981565829988428) (lf 4765294659) (lf 4765294659)) (lf 66527500755045) (lf 3162463)))) (node (node (node (node (lf 548875) (lf 3441003) (lf 548875) (lf 548875)) (node (lf 11476967587) (lf 864776895462899740) (lf 11476967587) (lf 11476967587)) (node (lf 15369543875) (lf 1117021358502264908) (lf 15369543875) (lf 15369543875)) (lf 1071985919098699946)) (node (node (lf 1663115) (lf 963856091224653852) (lf 1663115) (lf 1663115)) (node (lf 90067113590792198824411146) (lf 1026915279752036396) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893198023) (lf 6124994647185017716744) (lf 13893198023) (lf 13893198023)) (lf 1859795)) (node (node (lf 14161207443) (lf 105562176651328) (lf 14161207443) (lf 14161207443)) (node (lf 16174686383) (lf 864791189650931766) (lf 16174686383) (lf 16174686383)) (node (lf 2039961) (lf 6493929535256949604372) (lf 2039961) (lf 2039961)) (lf 3482023)) (node (node (lf 120407060603027) (lf 8855211858086892765208) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638576115755) (lf 1053967664244621370) (lf 34638576115755) (lf 34638576115755)) (node (lf 15369789635) (lf 6051252716781923729434) (lf 15369789635) (lf 15369789635)) (lf 3391797))) (node (node (node (lf 1597579) (lf 3408249) (lf 1597579) (lf 1597579)) (node (lf 10773348927599370608674) (lf 981870486714220572) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8486466157489704943750) (lf 1080987063388209236) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 13503521126143398363182)) (node (node (lf 253963) (lf 963864887317676076) (lf 253963) (lf 253963)) (node (lf 1351104630041640972) (lf 819754093865517108) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 132506252353681) (lf 7453232278088559411208) (lf 132506252353681) (lf 132506252353681)) (lf 16712130775)) (node (node (lf 99516339658901) (lf 136348502523980) (lf 99516339658901) (lf 99516339658901)) (node (lf 3557187619) (lf 1053942375477051446) (lf 3557187619) (lf 3557187619)) (node (lf 745557) (lf 6272640663966070390804) (lf 745557) (lf 745557)) (lf 3244303)) (node (node (lf 88521223348365) (lf 8412580072309605793816) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738356211743) (lf 1080969471202066496) (lf 35738356211743) (lf 35738356211743)) (node (lf 1099008066820260036) (lf 8191102054232423186464) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3440961))) (node (node (node (lf 10000375941) (lf 774702708119928856) (lf 10000375941) (lf 10000375941)) (node (lf 8412526040113556504708) (lf 8486529180390187106332) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99740291233317385788735498) (lf 8855446079352376918102) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 8855513644349823500462)) (node (node (lf 1140957193) (lf 1035926879402246196) (lf 1140957193) (lf 1140957193)) (node (lf 3288719399) (lf 1026919677798481972) (lf 3288719399) (lf 3288719399)) (node (lf 5704933445) (lf 7231790286609372577804) (lf 5704933445) (lf 5704933445)) (lf 1941693)) (node (node (lf 84023517546408279848181766) (lf 131948912214027) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12148056213) (lf 105558753935418) (lf 12148056213) (lf 12148056213)) (node (lf 12913148743045081579550) (lf 1071938082557460500) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3277083)) (node (node (lf 6375596055) (lf 1116976278525345816) (lf 6375596055) (lf 6375596055)) (node (lf 106115691421857) (lf 117653516222540) (lf 106115691421857) (lf 106115691421857)) (node (lf 127008828350631) (lf 8191147095726255112234) (lf 127008828350631) (lf 127008828350631)) (lf 3342667))) (node (node (node (lf 1122313) (lf 1035911486239457304) (lf 1122313) (lf 1122313)) (node (lf 8486322024707295297670) (lf 1053936877918699564) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5167947789) (lf 8855491120846208843872) (lf 5167947789) (lf 5167947789)) (lf 9445818464107209818288)) (node (node (lf 11879587985) (lf 1026920779927552054) (lf 11879587985) (lf 11879587985)) (node (lf 12819226791) (lf 8412697181293080428596) (lf 12819226791) (lf 12819226791)) (node (lf 16577650887) (lf 6493947545257412608012) (lf 16577650887) (lf 16577650887)) (lf 2105537)) (node (node (lf 1261025489527668744) (lf 1026943867054456839) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 105015642742935) (lf 125351037141050) (lf 105015642742935) (lf 105015642742935)) (node (lf 17248821471) (lf 7674593214670058078230) (lf 17248821471) (lf 17248821471)) (lf 3326247)) (node (node (lf 123708011454621) (lf 7895981168451274506268) (lf 123708011454621) (lf 123708011454621)) (node (lf 13356277955) (lf 1035947767908483148) (lf 13356277955) (lf 13356277955)) (lf 1925227) (lf 3342687)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260783) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 8486367050803601473564) (lf 12013854883) (lf 12013854883)) (node (lf 56630687883331) (lf 1053959967663112276) (lf 56630687883331) (lf 56630687883331)) (lf 16175177957)) (node (node (lf 81000834017446539126980612) (lf 1026906486276390940) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129204227498147) (lf 1116987273641623596) (lf 129204227498147) (lf 129204227498147)) (node (lf 16040714439) (lf 7305586267904576503816) (lf 16040714439) (lf 16040714439)) (lf 2040053)) (node (node (lf 1220629) (lf 5637767175) (lf 1220629) (lf 1220629)) (node (lf 16174686381) (lf 981884780365316150) (lf 16174686381) (lf 16174686381)) (node (lf 6107586587) (lf 675621314945531924) (lf 6107586587) (lf 6107586587)) (lf 3178761)) (node (node (lf 119857170497674) (lf 8412526029114077249560) (lf 119857170497674) (lf 119857170497674)) (node (lf 1414162721943142426) (lf 1008911876090331200) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15504007331) (lf 6493992588950267789338) (lf 15504007331) (lf 15504007331)) (lf 3359031))) (node (node (node (lf 7158066364012550996100) (lf 3506553) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12148056227) (lf 1053928081825890332) (lf 12148056227) (lf 12148056227)) (node (lf 1712327) (lf 1080989262411497556) (lf 1712327) (lf 1712327)) (lf 132507192090831)) (node (node (lf 81605370723245044590002182) (lf 819754097556504628) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915460059301) (lf 981883680853540916) (lf 103915460059301) (lf 103915460059301)) (node (lf 6107603027) (lf 7305676339897124077576) (lf 6107603027) (lf 6107603027)) (lf 16577781975)) (node (node (lf 810733705035423890) (lf 119856096297044) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 92484965266054652776169490) (lf 8486466144289054965814) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 794701) (lf 6494019607249497178132) (lf 794701) (lf 794701)) (lf 3277077)) (node (node (lf 846764701413228692) (lf 1008889885857775640) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 11732417495893667069982) (lf 8486466149786613104704) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1892455) (lf 891800694129475616) (lf 1892455) (lf 1892455)) (lf 3195205))) (node (node (node (lf 13221666949) (lf 819738704393715736) (lf 13221666949) (lf 13221666949)) (node (lf 10846928735012479320070) (lf 810742496564248620) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 129207314768067) (lf 8412724223781565628506) (lf 129207314768067) (lf 129207314768067)) (lf 62129856716849)) (node (node (lf 3288473609) (lf 1116991672695062580) (lf 3288473609) (lf 3288473609)) (node (lf 4228243499) (lf 1116991671688069172) (lf 4228243499) (lf 4228243499)) (node (lf 1761367) (lf 8191020978444014092300) (lf 1761367) (lf 1761367)) (lf 16577847519)) (node (node (lf 963853893275631750) (lf 981902375839809622) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 30239992635415) (lf 5637767226) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101321431) (lf 6051252714582900473878) (lf 15101321431) (lf 15101321431)) (lf 3244321)) (node (node (lf 18143888220177) (lf 8486484142194890063896) (lf 18143888220177) (lf 18143888220177)) (node (lf 141300197744801) (lf 126450682986572) (lf 141300197744801) (lf 141300197744801)) (node (lf 135805189808295) (lf 999906876395864132) (lf 135805189808295) (lf 135805189808295)) (lf 3342673))) (node (node (node (lf 1188963496369373188) (lf 1116976279532273688) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1450151) (lf 94563637755948) (lf 1450151) (lf 1450151)) (node (lf 6376005711) (lf 1103490770423824406) (lf 6376005711) (lf 6376005711)) (lf 974899)) (node (node (lf 1204243) (lf 1080963975456096310) (lf 1204243) (lf 1204243)) (node (lf 35737416622125) (lf 8855446060660679245876) (lf 35737416622125) (lf 35737416622125)) (node (lf 118211661586583) (lf 7010483400919983849484) (lf 118211661586583) (lf 118211661586583)) (lf 17248952513)) (node (node (lf 10268893321) (lf 1117015862219309152) (lf 10268893321) (lf 10268893321)) (node (lf 12953510069) (lf 136347495596090) (lf 12953510069) (lf 12953510069)) (node (lf 15101206689) (lf 7305676347593705472022) (lf 15101206689) (lf 15101206689)) (lf 3260715)) (node (node (lf 1008894837687255184) (lf 8412526031313100505116) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 13624729795) (lf 1026943867054456908) (lf 13624729795) (lf 13624729795)) (lf 1630363545429098538) (lf 3514795)))) (node (node (node (node (lf 1335429) (lf 3457393) (lf 1335429) (lf 1335429)) (node (lf 8338730055520019054755) (lf 981870486714155036) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027736550504384708614) (lf 1026940568519524436) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1957999)) (node (node (lf 6346382602072256233604) (lf 810742500255236140) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1053936882281627786) (lf 8634058105779951190060) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 12396644407632502292496) (lf 6125039683181291503624) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 8121147495)) (node (node (lf 46731190542357) (lf 117657073008716) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953460881) (lf 1053942375476985910) (lf 12953460881) (lf 12953460881)) (node (lf 122610245066907) (lf 6051252713483388846100) (lf 122610245066907) (lf 122610245066907)) (lf 3293449)) (node (node (lf 2214830107) (lf 83567984459800) (lf 2214830107) (lf 2214830107)) (node (lf 12685058221) (lf 1080969471202000960) (lf 12685058221) (lf 12685058221)) (node (lf 1876069) (lf 6494019610548032061466) (lf 1876069) (lf 1876069)) (lf 3440955))) (node (node (node (lf 2483101701) (lf 3416479) (lf 2483101701) (lf 2483101701)) (node (lf 11611185285) (lf 8412679153700431380508) (lf 11611185285) (lf 11611185285)) (node (lf 14027366537) (lf 1117019159478976596) (lf 14027366537) (lf 14027366537)) (lf 16175194319)) (node (node (lf 1695889) (lf 98965106884660) (lf 1695889) (lf 1695889)) (node (lf 6936768500368374268044) (lf 864790090139303988) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5839151123) (lf 5534689831825006821388) (lf 5839151123) (lf 5839151123)) (lf 206716307161192)) (node (node (lf 30238247673875) (lf 125353386082388) (lf 30238247673875) (lf 30238247673875)) (node (lf 12282388627) (lf 8486484158687564480566) (lf 12282388627) (lf 12282388627)) (node (lf 630813) (lf 855765300040679444) (lf 630813) (lf 630813)) (lf 3277079)) (node (node (lf 2214846491) (lf 1080947480969445400) (lf 2214846491) (lf 2214846491)) (node (lf 12819292335) (lf 8486484164185122619456) (lf 12819292335) (lf 12819292335)) (node (lf 57731273252903) (lf 7453376409769309945894) (lf 57731273252903) (lf 57731273252903)) (lf 3227975))) (node (node (node (lf 73735) (lf 83571944030232) (lf 73735) (lf 73735)) (node (lf 88859811120685952352403462) (lf 9150395803058917769260) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8634058124478159274122) (lf 9150593986731289870426) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1657386792259289136)) (node (node (lf 5436219409) (lf 100060658843659) (lf 5436219409) (lf 5436219409)) (node (lf 7449600047) (lf 1026919677798547508) (lf 7449600047) (lf 7449600047)) (node (lf 12618104422856248672326) (lf 6051207673089068548108) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 140753999085790)) (node (node (lf 1253401) (lf 1080981567373705302) (lf 1253401) (lf 1253401)) (node (lf 11437512780695877238806) (lf 125351037075514) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14967070927) (lf 7305631311597431685142) (lf 14967070927) (lf 14967070927)) (lf 3227941)) (node (node (lf 53330676293657) (lf 8486529178191163850776) (lf 53330676293657) (lf 53330676293657)) (node (lf 17248559265) (lf 981902372551442508) (lf 17248559265) (lf 17248559265)) (node (lf 1108012517094375590) (lf 999910174930747466) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3391829))) (node (node (node (lf 1253513) (lf 819740903416971292) (lf 1253513) (lf 1253513)) (node (lf 11879620745) (lf 1026915279751970860) (lf 11879620745) (lf 11879620745)) (node (lf 7449731147) (lf 5534689829625983565832) (lf 7449731147) (lf 7449731147)) (lf 1666396739890462770)) (node (node (lf 5570224147) (lf 117656804573242) (lf 5570224147) (lf 5570224147)) (node (lf 11215908654132681342992) (lf 8634112153373526245428) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9076798001593970114710) (lf 6494019602851450667020) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3195139)) (node (node (lf 1253525) (lf 702645109854011416) (lf 1253525) (lf 1253525)) (node (lf 2039991) (lf 1026940568519524410) (lf 2039991) (lf 2039991)) (node (lf 6913040483) (lf 882787997316579350) (lf 6913040483) (lf 6913040483)) (lf 3457325)) (node (node (lf 1335331) (lf 8043600157037493141532) (lf 1335331) (lf 1335331)) (node (lf 15235375299) (lf 1117015860944044108) (lf 15235375299) (lf 15235375299)) (lf 131407411962059) (lf 3539301))))) (node (node (node (node (node (lf 548869) (lf 3309929) (lf 548869) (lf 548869)) (node (lf 6644097059) (lf 1008892084880883740) (lf 6644097059) (lf 6644097059)) (node (lf 55531042021381) (lf 1053968763756265548) (lf 55531042021381) (lf 55531042021381)) (lf 1071986469458690218)) (node (node (lf 1155211) (lf 85770967351324) (lf 1155211) (lf 1155211)) (node (lf 58827831877675) (lf 963864884029325356) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027448519) (lf 8191020976244990836744) (lf 14027448519) (lf 14027448519)) (lf 2023651)) (node (node (lf 14161191059) (lf 131950455947322) (lf 14161191059) (lf 14161191059)) (node (lf 106114751783085) (lf 100061195747382) (lf 106114751783085) (lf 106114751783085)) (node (lf 1761433) (lf 5903633724897170210836) (lf 1761433) (lf 1761433)) (lf 3318163)) (node (node (lf 85231410240267290920763402) (lf 774702703892070424) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 2040001) (lf 1035951066443415610) (lf 2040001) (lf 2040001)) (node (lf 7181459491) (lf 909809595080851478) (lf 7181459491) (lf 7181459491)) (lf 3309873))) (node (node (node (lf 1597575) (lf 3506547) (lf 1597575) (lf 1597575)) (node (lf 55528894341157) (lf 1080949679992700956) (lf 55528894341157) (lf 55528894341157)) (node (lf 15503909063) (lf 1026943867054456916) (lf 15503909063) (lf 15503909063)) (lf 61030076833871)) (node (node (lf 253969) (lf 94563100622859) (lf 253969) (lf 253969)) (node (lf 24741897609229) (lf 8855446056262632734764) (lf 24741897609229) (lf 24741897609229)) (node (lf 16175079633) (lf 7010501413119470108680) (lf 16175079633) (lf 16175079633)) (lf 7986667575)) (node (node (lf 83418980732527781374738436) (lf 128652189450316) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1466419) (lf 1008906378532257846) (lf 1466419) (lf 1466419)) (node (lf 120410617757850) (lf 8191075026037589147668) (lf 120410617757850) (lf 120410617757850)) (lf 3326221)) (node (node (lf 88521223397517) (lf 1080947480969297944) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356244535) (lf 1026926274868314176) (lf 35738356244535) (lf 35738356244535)) (node (lf 13134550210374361710628) (lf 7305658338692754096160) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3350935))) (node (node (node (lf 4630683653) (lf 702645113813434392) (lf 4630683653) (lf 4630683653)) (node (lf 125906229502117) (lf 9150566931048665137180) (lf 125906229502117) (lf 125906229502117)) (node (lf 58829979623499) (lf 8412697199984778100822) (lf 58829979623499) (lf 58829979623499)) (lf 16040943791)) (node (node (lf 1695919) (lf 1008905281637974068) (lf 1695919) (lf 1695919)) (node (lf 8707709976289488437388) (lf 963869282075770932) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698569923) (lf 6272559594774731063308) (lf 14698569923) (lf 14698569923)) (lf 2105533)) (node (node (lf 47832447049751) (lf 128652189450324) (lf 47832447049751) (lf 47832447049751)) (node (lf 1387137825643986964) (lf 8855464076158700388406) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 105784551419033653416149022) (lf 7674755343157132083220) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3162395)) (node (node (lf 4228112411) (lf 1035911484024717336) (lf 4228112411) (lf 4228112411)) (node (lf 175926223028256) (lf 8855446067257749012544) (lf 175926223028256) (lf 175926223028256)) (node (lf 108203214782563847118798886) (lf 8781559997477323096102) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3195211))) (node (node (node (lf 1237127) (lf 1008889888475185176) (lf 1237127) (lf 1237127)) (node (lf 15503581351) (lf 94563637608492) (lf 15503581351) (lf 15503581351)) (node (lf 42336231399437) (lf 9150639022727563657306) (lf 42336231399437) (lf 42336231399437)) (lf 1153054011731837136)) (node (node (lf 10805715081) (lf 981884783385329718) (lf 10805715081) (lf 10805715081)) (node (lf 11745452199) (lf 8412679166894570913844) (lf 11745452199) (lf 11745452199)) (node (lf 14430134423) (lf 6051225687487578062860) (lf 14430134423) (lf 14430134423)) (lf 2105593)) (node (node (lf 1261025489527685140) (lf 1053962168632688730) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12282290327) (lf 117653516222522) (lf 12282290327) (lf 12282290327)) (node (lf 6510223393) (lf 7305649325995941199894) (lf 6510223393) (lf 6510223393)) (lf 3227943)) (node (node (lf 123705863938201) (lf 9150666008041444212760) (lf 123705863938201) (lf 123705863938201)) (node (lf 5033730115) (lf 1117010363385823308) (lf 5033730115) (lf 5033730115)) (lf 66528037642343) (lf 3244383)))) (node (node (node (node (lf 286739) (lf 3457387) (lf 286739) (lf 286739)) (node (lf 12013838499) (lf 864776895999770652) (lf 12013838499) (lf 12013838499)) (node (lf 15369543813) (lf 1117024657037197388) (lf 15369543813) (lf 15369543813)) (lf 16175177963)) (node (node (lf 42334217805837) (lf 963856091493089308) (lf 42334217805837) (lf 42334217805837)) (node (lf 90068884478223274941366282) (lf 1035922479140995116) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966972619) (lf 6272568599774962565128) (lf 14966972619) (lf 14966972619)) (lf 1859763)) (node (node (lf 12013756563) (lf 105562445086784) (lf 12013756563) (lf 12013756563)) (node (lf 132504104607919) (lf 7896071254737473241142) (lf 132504104607919) (lf 132504104607919)) (node (lf 136354475983000) (lf 7010438369321756573716) (lf 136354475983000) (lf 136354475983000)) (lf 3514795)) (node (node (lf 85772310036618) (lf 9150359763266782461976) (lf 85772310036618) (lf 85772310036618)) (node (lf 34638576050203) (lf 105558754033728) (lf 34638576050203) (lf 34638576050203)) (node (lf 15369789603) (lf 6272613645666841002010) (lf 15369789603) (lf 15369789603)) (lf 3424565))) (node (node (node (lf 1335443) (lf 3424633) (lf 1335443) (lf 1335443)) (node (lf 10773348923200854310916) (lf 1008892084881096732) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14027382981) (lf 1117015860944044116) (lf 14027382981) (lf 14027382981)) (lf 13503516619794991923246)) (node (node (lf 385055) (lf 1053936877918584843) (lf 385055) (lf 385055)) (node (lf 97318390292645) (lf 8855256909476329340980) (lf 97318390292645) (lf 97318390292645)) (node (lf 1080987069898670224) (lf 7674593206973476683784) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 2023655)) (node (node (lf 99516339626117) (lf 136348770959436) (lf 99516339626117) (lf 99516339626117)) (node (lf 3959873587) (lf 1080963973643927606) (lf 3959873587) (lf 3959873587)) (node (lf 745549) (lf 7305658332095684329492) (lf 745549) (lf 745549)) (lf 3260687)) (node (node (lf 103914654638221) (lf 8855301930079440338968) (lf 103914654638221) (lf 103914654638221)) (node (lf 34638576148527) (lf 1116998268757901376) (lf 34638576148527) (lf 34638576148527)) (node (lf 1099008066820260004) (lf 747685506053357600) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3522881))) (node (node (node (lf 11074117765) (lf 810731504870522904) (lf 11074117765) (lf 11074117765)) (node (lf 1368103) (lf 8855464061865049227292) (lf 1368103) (lf 1368103)) (node (lf 120410416439491) (lf 8486529212276024311894) (lf 120410416439491) (lf 120410416439491)) (lf 1974385)) (node (node (lf 3288473613) (lf 1053941278180196404) (lf 3288473613) (lf 3288473613)) (node (lf 4228259887) (lf 1035926877187440692) (lf 4228259887) (lf 4228259887)) (node (lf 5704933397) (lf 7305577262904345001996) (lf 5704933397) (lf 5704933397)) (lf 140753864851644)) (node (node (lf 84023517546408279781031942) (lf 136348502523988) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9002857884217955877012) (lf 981890277923356730) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123710025195735) (lf 6125012669280108625942) (lf 123710025195735) (lf 123710025195735)) (lf 3293467)) (node (node (lf 6375858207) (lf 8412679151501408124952) (lf 6375858207) (lf 6375858207)) (node (lf 12953575601) (lf 119852807913548) (lf 12953575601) (lf 12953575601)) (node (lf 135805726941383) (lf 882798992432857130) (lf 135805726941383) (lf 135805726941383)) (lf 3178833))) (node (node (node (lf 9739988966106397196292) (lf 1035911486507892760) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11879637157) (lf 864785691555921964) (lf 11879637157) (lf 11879637157)) (node (lf 1695823) (lf 1103463281693196296) (lf 1695823) (lf 1695823)) (lf 1153054011731607728)) (node (node (lf 14027071633) (lf 1035927978913873974) (lf 14027071633) (lf 14027071633)) (node (lf 16040452263) (lf 8486484157588052852788) (lf 16040452263) (lf 16040452263)) (node (lf 14430036119) (lf 7010456379322219577356) (lf 14430036119) (lf 14430036119)) (lf 17249018097)) (node (node (lf 88520954929289) (lf 1026943867054456843) (lf 88520954929289) (lf 88520954929289)) (node (lf 135802505322663) (lf 126450682986554) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101321377) (lf 8191102048734865047574) (lf 15101321377) (lf 15101321377)) (lf 3162411)) (node (node (lf 123705863905425) (lf 810733699934355484) (lf 123705863905425) (lf 123705863905425)) (node (lf 13624713411) (lf 1053962166686400588) (lf 13624713411) (lf 13624713411)) (lf 61030076604459) (lf 3375457)))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 1106053) (lf 1106053)) (node (lf 15235080355) (lf 8855301932278463594524) (lf 15235080355) (lf 15235080355)) (node (lf 56630687948871) (lf 1080981565829988436) (lf 56630687948871) (lf 56630687948871)) (lf 16175177901)) (node (node (lf 95117487743109) (lf 1053928084040663068) (lf 95117487743109) (lf 95117487743109)) (node (lf 783720904639398026) (lf 8043744281021662281772) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040845519) (lf 8191029983444245594120) (lf 16040845519) (lf 16040845519)) (lf 2007269)) (node (node (lf 29138736029715) (lf 9060384844) (lf 29138736029715) (lf 29138736029715)) (node (lf 106114751766673) (lf 1008906378532192310) (lf 106114751766673) (lf 106114751766673)) (node (lf 6107521051) (lf 6051225691885624573972) (lf 6107521051) (lf 6107521051)) (lf 3211529)) (node (node (lf 1286173) (lf 8855247886883911794712) (lf 1286173) (lf 1286173)) (node (lf 12953559221) (lf 1026926274868248640) (lf 12953559221) (lf 12953559221)) (node (lf 15772442819) (lf 6272640667264605274138) (lf 15772442819) (lf 15772442819)) (lf 3522871))) (node (node (node (lf 1089541) (lf 3539321) (lf 1089541) (lf 1089541)) (node (lf 15369281699) (lf 1080949679992766492) (lf 15369281699) (lf 15369281699)) (node (lf 14027382921) (lf 1117018059967332436) (lf 14027382921) (lf 14027382921)) (lf 132507192090799)) (node (node (lf 1187979) (lf 98965375107124) (lf 1187979) (lf 1187979)) (node (lf 130303739125925) (lf 1008905279020417076) (lf 130303739125925) (lf 130303739125925)) (node (lf 5704933443) (lf 7305766411889671651336) (lf 5704933443) (lf 5704933443)) (lf 16577781943)) (node (node (lf 810731505810817156) (lf 123154362794068) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12148170915) (lf 8855401025763917086774) (lf 12148170915) (lf 12148170915)) (node (lf 794653) (lf 7010528441314304147476) (lf 794653) (lf 794653)) (lf 3162391)) (node (node (lf 846764701413228684) (lf 1026904284635693080) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 11732412989545260630046) (lf 8855401031261475225664) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 57731273482279) (lf 1071944679627227168) (lf 57731273482279) (lf 57731273482279)) (lf 3227973))) (node (node (node (lf 13221798021) (lf 83572212318232) (lf 13221798021) (lf 13221798021)) (node (lf 10847144907794593103878) (lf 8043591158634331406380) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 981897982089117834) (lf 8486511200076538052698) (lf 981897982089117834) (lf 981897982089117834)) (lf 62129454063665)) (node (node (lf 5435957257) (lf 100064886734902) (lf 5435957257) (lf 5435957257)) (node (lf 7449468971) (lf 963869282075836468) (lf 7449468971) (lf 7449468971)) (node (lf 52232641470535) (lf 666609717644263436) (lf 52232641470535) (lf 52232641470535)) (lf 16577847487)) (node (node (lf 7896026202252887867526) (lf 1008923973335646294) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 34638307581975) (lf 117653516156986) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101321423) (lf 6125039690877872898070) (lf 15101321423) (lf 15101321423)) (lf 3277089)) (node (node (lf 35736342732825) (lf 8634058094784834912280) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953559201) (lf 128649974677580) (lf 12953559201) (lf 12953559201)) (node (lf 1108016365720846534) (lf 909835983359918150) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3277139))) (node (node (node (lf 1188963496839159814) (lf 810733703893778460) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 11879637129) (lf 963864884029259820) (lf 11879637129) (lf 11879637129)) (node (lf 7449747535) (lf 1103473178908606496) (lf 7449747535) (lf 7449747535)) (lf 811091)) (node (node (lf 1543675923) (lf 9328754746) (lf 1543675923) (lf 1543675923)) (node (lf 62126769446959) (lf 8486529193584326639668) (lf 62126769446959) (lf 62126769446959)) (node (lf 135804653068487) (lf 7010501415318493364236) (lf 135804653068487) (lf 135804653068487)) (lf 17248821441)) (node (node (lf 10268893321) (lf 1080989262411497483) (lf 10268893321) (lf 10268893321)) (node (lf 1499317) (lf 1026938369496236090) (lf 1499317) (lf 1499317)) (node (lf 17248821409) (lf 7453250300183650320406) (lf 17248821409) (lf 17248821409)) (lf 3309867)) (node (node (lf 1008911880453062808) (lf 8855247889082935050268) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 14161600707) (lf 1035951066443415628) (lf 14161600707) (lf 14161600707)) (lf 1630361895557480490) (lf 3539297)))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 1008892084881031196) (lf 1351717) (lf 1351717)) (node (lf 12027736550504854511622) (lf 1035947767908483156) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 62129856929895)) (node (node (lf 702640716170477700) (lf 819749699509993516) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1053937981793255562) (lf 8855419034664868462636) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12396716465226540220432) (lf 7010483398720960593928) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 8121147479)) (node (node (lf 29138736029701) (lf 119856096297036) (lf 29138736029701) (lf 29138736029701)) (node (lf 16174817457) (lf 1080963973643862070) (lf 16174817457) (lf 16174817457)) (node (lf 122610245001371) (lf 6125039689778361270292) (lf 122610245001371) (lf 122610245001371)) (lf 3326217)) (node (node (lf 15944730714125) (lf 83568521330712) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685058205) (lf 1116998268757835840) (lf 12685058205) (lf 12685058205)) (node (lf 57731139264549) (lf 7010528444612839030810) (lf 57731139264549) (lf 57731139264549)) (lf 3473723))) (node (node (node (lf 4630585349) (lf 3383707) (lf 4630585349) (lf 4630585349)) (node (lf 15369347237) (lf 8265123215508996046876) (lf 15369347237) (lf 15369347237)) (node (lf 1613961) (lf 1080992560946430036) (lf 1613961) (lf 1613961)) (lf 16175194287)) (node (node (lf 1433739) (lf 98965375320116) (lf 1433739) (lf 1433739)) (node (lf 8707709976289488486564) (lf 8043645206227906461748) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 102157552558725185994768402) (lf 5682263784414951669772) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 206716307161192)) (node (node (lf 47830433718291) (lf 125351037141003) (lf 47830433718291) (lf 47830433718291)) (node (lf 819754100241744018) (lf 8634058111277509328950) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1826911) (lf 7453367392674450538516) (lf 1826911) (lf 1826911)) (lf 3293463)) (node (node (lf 2214846487) (lf 1116976278525280280) (lf 2214846487) (lf 2214846487)) (node (lf 105565935550638) (lf 8634058116775067467840) (lf 105565935550638) (lf 105565935550638)) (node (lf 61029808365607) (lf 7674737338654227218470) (lf 61029808365607) (lf 61029808365607)) (lf 3260743))) (node (node (node (lf 188423) (lf 83572212465688) (lf 188423) (lf 188423)) (node (lf 11745419427) (lf 819749695282135084) (lf 11745419427) (lf 11745419427)) (node (lf 44535388921925) (lf 8486529214475047567450) (lf 44535388921925) (lf 44535388921925)) (lf 132507192107185)) (node (node (lf 9731940489) (lf 100064886882358) (lf 9731940489) (lf 9731940489)) (node (lf 11879702699) (lf 1035926877187506228) (lf 11879702699) (lf 11879702699)) (node (lf 12618104422856248672278) (lf 6124994649384040972300) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 140753999085758)) (node (node (lf 18143619768341) (lf 1026940570868416602) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819292339) (lf 126450682921018) (lf 12819292339) (lf 12819292339)) (node (lf 14967038159) (lf 8191075027137100775446) (lf 14967038159) (lf 14967038159)) (lf 3260709)) (node (node (lf 87045020344130017658339344) (lf 8855464059666025971736) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 141300197630113) (lf 1026938369496236108) (lf 141300197630113) (lf 141300197630113)) (node (lf 1108016365720617126) (lf 1071967769371410506) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3490133))) (node (node (node (lf 106507) (lf 85771235573788) (lf 106507) (lf 106507)) (node (lf 1351817) (lf 1035922479140929580) (lf 1351817) (lf 1351817)) (node (lf 6375989319) (lf 5903624711100845686792) (lf 6375989319) (lf 6375989319)) (lf 2023669)) (node (node (lf 5570256915) (lf 119856096297018) (lf 5570256915) (lf 5570256915)) (node (lf 11216124826914795126800) (lf 8855473082258443518004) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1843415) (lf 891789699013197836) (lf 1843415) (lf 1843415)) (lf 3227907)) (node (node (lf 1319065) (lf 702645110390882328) (lf 1319065) (lf 1319065)) (node (lf 1581237) (lf 1035947767908483130) (lf 1581237) (lf 1581237)) (node (lf 7181475939) (lf 7674737329858134196246) (lf 7181475939) (lf 7181475939)) (lf 3178801)) (node (node (lf 2617548835) (lf 8264961085922410414108) (lf 2617548835) (lf 2617548835)) (node (lf 1613893) (lf 1035953265466703948) (lf 1613893) (lf 1613893)) (lf 131407411962027) (lf 3359079))))))
set_option maxRecDepth 524288 in
private def p27448 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x37ca22cc08d08b109b6034826c853f022c14f429781160a5a14cc08b05310a6e045829a9bf3022c6fc429d81160a720acc06702b1056e033815a813b021c04e40a3810e028a0abc06702ad055603381548b5b1a5c2d645b38d2e16ca2d8c6970b6106460448190831f02240c74de580d237923b7c6eb0d9d077e3b7828e82a7019c0a9406f83be01ba0a9c17102a53bf62cb80349df7019c0a9477d903e1df20b7c06702de054a73ac2cf1ce905d6033817502a539d606c83c305f91dc673a87708097012c06f809e9d03021c7404eb38ade07d20fbc56f03ed10b6035842c9d5f18cc724c6e90dc51d36757874c8f4b1fac3d2476b9d661daa3b3c2d9038e0e3c72483b70ece20a43d047cd8f4e1f323a3c8390e8d3be672482871cc53a76018841082a305440894dfb9d3a0a42397c08b1bf5095e0308256816b1cbc05a4ef78096037c7344ef581e23bce24380c89de303c4777c48901910c2e18580c89ddb0c340644735902e1cd2775c655093d3ba625386709dcf020c7484ee58f721c5273dc0ef1cf5200641188009d870fac7614e6b9cd602d2771c2d31c913b860788edc9dbf1eec3e3c83b0f8d3b7604582df019139c607680c88e53017405a872910721c5403980051c990c6e18d80c88f7b02d4738814a8e5b02d4394872d107220a438a87bd00e2001c20c4ed9816a1ca4396883910521c543de8ed908311176046845c9db701a417080c89dab071c0408ed49db3001c039445b811a123c22d4ed786ae395a76ac0fb1da70d5c7484e7b82e239ea768c0d508f21c02767c47100ba0fac20d4ecd80ba106a765c0d508fe16f43804ec98f9e127a399c73301693b1e05a872910721c540394ec580ba058c0a54ec38bde1132380c05d0e011d560b187549d831ca405a4e4d9c9a095a411c83d104619f275ec05d1d793afe38c878280ef017403b4ebd807a01ba75dc16301a60b3472b4eb980ba207275bc3c3060139e62b284a09caf017473c87eb0ed6095400780051cad39e602e871d0e7e39e2735ce6b04b51e8e40b87a29cb3005405a8e590df91dde3f587769d6b019c27581548f6f20a43db47c38f4e1f0a759c7eb0e9d1cae39580b49cb70e3c05a8e5b030d3a5675683c883bf3a540ef4eb18e321c8a146c08305191e6e41e879a8eab017406981bf03be052439d87549d5f205c3ba47278faa1e9c3934ead905e1eb2707c777002a1fac382470f8e1e1f7a417c831105d1cc639880b48fbb20f43ee479986560d123b7c76f1c1e0bf2389c3c50e261e6271cce3906853aae0f683e09d530cac1a14ea78f261ec441b8dec9d4b0d0c3c987b1106e1b02751c5e51bed3a8624580c89d3f019c1b281529d3b02d472c87709d3720e43b74e998406170c12e4e9790521d9a74ac7550e3320a438c4e9382c6077a748c05f016a39c40a74e8f907e1e62746ce390d7d3a2e3b88e7505fd38ee71d86be8e4320ec3904e459c8a0bfa050c08701413a0e041806104063a0c14787651cdf20ec3b84e6b9cde1d9a3b1c087009e028607280a08e0f018474146fb8ec61dac37d87070e2a1f047354e898e5a02d2380c0b50e521cb437d87010e2a1ef4735ce6b00e53a1e41487bc9d0b1dac3f587c09d07080c12b4e818542028273fc3eb09b6108273ec0ef1cf715d40fd4e7980de000c0a44e7781220bf43908e7590761e02739c08d090a0322736ce6d01691cee414873a9ce31cec737c8290e5939b63978e0702911e1e38387869cd7001c20d4e69810e028239bc8390e6d399e02f803d01a6058c40ec06f016a207438a4e65902e1d32731ce1105f9027e043809e9ca7394c3b14e61838a052272fc8390ec51d2641d87488f7320e43dc4e5d816a396e3a48e5990761caa0c9c08903251cf639e88170ed1395e0a4806f1cab1cdc729c8390e29392e0458e4a9c0b02347024e518e0e1daa727c1ed0af1202e41e880a9c9b1dac05a87070e61392e174829a832b02240ca4e49840609520cac1090329391e17e8e45816a1dfc40ec8390e511c36386881c9c8702240ca47978dd218e436f47118e221e5a720c215042e1a4a387c70f106938a671487989c7f0cac71ec6c11c770d1471cc82d0f1b20f43c6470b905e1c2c3d683c48f530bcc1e247138e261ea271bc1dd078d38d61e3835b1c671ea43cac83f0f291e3e3c783c70e161eb2718c329068938be0a2835a904b209433e4e2d8d521b7a715c111021e1a4a3a1c70f0e8538a641f882a8fc320fc3f04e2790621e3a712c323061e03222cdc02f0062166a711c6a7028a137a710c2e9052d387e17d81db0791387617382989c37102470cc0150f6620e437c42b5841a0ad414b4e1789f213cc0894e0187ea3802607c08d091a0fd422e4c039806301660285e30bd2302a602cc0f0bca3022601cc051806179c5ff4e1596ba2d942f48b629c270bfc708c7631c1f20e43bf4e0d8dda0e643674e0b817a07d2704c7bf1c0f205c39e40c18182031401a4211841e08443494e05891e1172701c49701911f9641c87e49c03023424684569bff1a6412185b29bfb02341f7848508ad37ee175829a9bf3084c14b4df78d7e16946fac82d0ff320f43fc4df38ba637926f8c4a3095203226f7c69f0d81064608881909bdb1a843604deb8d8219d41a14de985f219726f3c32f074e0e426f2c21305ce09b26f1c2f90555) (q (ReplayFast.packedGroup 6 0x6da7fac6a1065e0e9c71a4ff3810e02240db4ff18332066c6654fef9caa052233bc6730cee137210cc21904361a4a7f6c08305961cc276fc47907d6108476f844c9fd701840ff86f89fd311f41f585c308413f9e07d87bc9fcb04e422e4fe3810a11ec3fa4fe183fe08aa157c2df055e3f7e10682969fbb0f4c1df4deb878e1eac3d6878d105e37aa6fbc57f1bed3f6e6fa86be9fb33a640fd4fd784760a0a2d4c57f0b513f56231845f19993f4e2978bd69fa314e45f94fcf8cb63f3638688329f973e246f64f659eca10627e4c4570c193f1e07780e119a53b962398ee5083d3f162f78e8a9f87014c09b4fc18ba609b27dfc2e3077d3ac675880909f7b022c17480c89f7739a430c84109f731bf438b47bd80be1ef27dbc05700693ed637586dc8ee30b2c17e877105193ece165820105460a3a7d8c4810b72106a7d7c10902b53eb617483be85730ae40718e689f57389c3d64fa98afa169209cc4c10a4504d609c801b02693e9e30786ce9f4b03942574fa38dde1b3a7d0c6150ce13e7e3c983429f3b091c1a74f9b8de61b3a1cbc3970d9d3e662c586049f2f20b43604f958dea1b3a18dc31b068919d62c7858d00690c6e33a86c086130c2418d4f939f0e15e27c8c63f0c7a03247c38f8f895a15e27c6c63f01913e2e34f86c11f133ab41e34f8783d603224a1c1d10af124964a189249f0b0bc432649438a72250a7c1c32b07293e0604280830bed3dfe417880c9efb122425680c88bef15fc2fb4f7b892219327bcc6b10dc93dde03087c11d0e3944744800b04ad200640085c69eeb1c843dd4f7387d63dc620d8ee59dca01ca0c8c49309e6064428e81eb0ac13dbe0778eee903f017c26d881f1c12053a7b6c03f1ed703540394f698b2218121d9c2cf07861cc43d283b29ecf00fc20d8f659dca01c27b1c48b0c9905be084816e8ab315647b0c4c10a41064628e81909ebf19442dc862a9ebb043c0c744e789ce1482037c3c3038201ba7adc15506f6056a7acc4c10a9e1482021c0d1008611ac04a4f1b8c223c6a0c9c18f032604442904e8b854608047454f578e2a01ca7aac0511cd13bf62cc8efc9ea717242e786929ea3080c169838f05221dcc74b83571dc50fe635986dc87ef0fe41fb86929e9f1f0c20c4e5b81060b5472d4dfb81060b541c78dfa9e9b1d843824f4b9ca6095a1efc17f03f50f661ef83d90d9d3d2631e86dc9e8f394c12a4e859d0a09627a2c49308593d0e0268e689e831ac437585550dc13cfe38f87d509413cf60b881f29e7738cc1e24f398c8a1b7279bc3cf077d3cd62c585ac9e67183c798c6330c11199603380c88cc7199433186ce9e5f1bb436f4187871e071c0c34f2d8742185c1624f2b85c63bc2735c201051e39ac1174f298b22182a793c3e508313c9631a80c89e47201c3b64f218202056a78fc2570026106a78ec2cd0b76194c3154e0385e2380a78dc58b0c153a16742841e9e330cac1c84f1786861e343d583c49e2b001c20c4e13859a16ec3298e1304ad3c4e26d814e9d931fd476446d38da61b3a77acef5077d3c4627581589e1f049c39a87029e1b0fb42164f0b86a20efa784c0c3077d3c1e26a85b508593c167298ee29e071c640394f018b7a39e43834ef9877e1ac477ac2f10db93b5635886dc9da30bc4160c49501910af616086cd05793a2e1658e8b051d3b360708e689d970bc40644ec585e20efa730c7371cc13b0e1e083be9d83184c16141df81060a8c10081de87e70fcc1f886929d7707243fa4eb780e239547304e99877e0bc473fc6eb0d62155436e4e6b8eba1dca067c0531cfd01060678041055239aa741c1631cc139fe1a681369cf33a1420d4e7780c23be20efc2cb03bd39ae03f8e769c9b01847264e6780c239aa41fc0851da120f61668eca8df7018c37d483b837e399a3b3c0610ecd20e623a8e7890630b3c75b4829810a3b0a413c4830a99209616c8ed49043018c74c481f88f639fa40dc06b1de920660df8ec4902f06fc75d481188e63b32407c2d31d0501ce02e807280eb017403a407180ba01c20c3c081030d09560308254812b01fc04a428f81060a3a0c4c0810311062e040818a883b018c20e441b80c6106a048c07f0121112e042844a8833018c20c442180c6108220fc063083d0966030825884bb018412e425b80c2096a0a7c05f029d052e02f814a829b017c0a6414980be0522224c0850891024e03f80928523020c148444d810a1132404c83110491de641e87788dff20a437f475d90521d723fac8391d811be641c86f88f8b20e440847b190721f123d7c7b10f5d1e4e3d887928e8b1ec43a247e38fea1f8a3efc7f50fbd200e40f880e8fff207c40147fb903e1fea3c4c83f0f111e9e41f87fe897f1e9c25f48078f4e206a3f6c7a710111fae3d387ec8fab1e9c3ea47e98fd620623ecc7eb100d1d863f587608e13205c38447d7902e1fa23abc8170ead0cd641d83348dfb20ec37e47b590761ed23adc83b0eb519f6413867c8f13208433e44bf8fb212fa384c7d7097d0cd63c48334802b1c2400a47058e0a0052381c70300291bfe37f80148dfb1bf400a46f98df20052037c0d300ba01ba77fc38f038e0b541d94ee380c23b8a730c0fb00be398270ec08b1c3938860458e20856b022c15a4457811a115a052c087014916be34b85ae869f1a641a74df380d2) (ReplayFast.packedGroup 6 0x348e03480671a4e341c68f86db1a460d5c29988e89a27008c1c48017070604dc05c86a9070e0df406280671a7636443f98d511b1a12bc6894d919b1a01ac034806702c605946848d110b7a34526c6c53310cd35e61ab8db29a27058c0b28d128fe725c44368913119a23bc4a081dd0652048c2b483451c4e1fca6bbc95703ba24426a8c06b00d218e42ef48cf82463202465c8cb119d34ee430893703ba243269bc14511dd34d6433853310c134b603580691a5716242ee47ef8fc21fba690c71b0f7e106400380709a3b180430185d69a370b347264d178df6095a687c1c5038e38d2685ce33078d34163468691043933f60878105036933de277817702a933d60ff8cef85b6095a676c49d19d73c0c3e947b788e2117c22484090f6e1f22674c6e91e91339e1f7845699cb1acc36f4cdb8dfe1dcc147451d8a3a390a5b1c519031526560e280fb029d26061fe869292eb147c700496185a60972337c055082119ae33586c50cdd13d608684f502b5251e0e5814e924f0774491cf890d8524265b9853916c5240e0648f8701ca23d61d088f1836e06ec0818e4291a713fc46948ed892217f41fe845891bf237c297852d17b1237e61188d78a722fc2469c69f182e14e45f2412583060e4a08ec11d024a26040918a30824b046c09289c4823b26544fa811d15b9233e4238861024a213a465c8cb10ee048c44348cb823a046c45e48c5905a1fe42d148b78afe16045ff48b58c7222ae35786dc91431a7435e489f8afe168a44ec6b30772402244dc6cd0d8a3aaa44bc6cd036e3d0c0da48958c3e16042f94893881a103c01a489180363a72447c0510149220e046808b1e5121fe2bf85a50ffb3e7c3fe4247810e022c30c8247058921f611d82bc90f33d2c03947db8fb61f8426f487192ea14cc4a847978d5e1e5a435c3a50dbd0a96152889290cb0234044852490af14ec29e891a90ab222c29c888290a3183c798484d8a72248a424c6150d9d0a96299888a833720b43c68798830b0e1c44d8185054a066c44f837f113a0e14426832f0d4222ac1a3c1231c79066e18888490732021c04582c3057a184c30c821f068e23d41bf819b11a50d1e10f837f068e1b0441687f90f1a3aa4467900111950d1e33986a1116a23b475485e90b4a1fec3c842a5830a0e1c44d80870116235c45086a110922424152882d0d7e17a41888903047e0af2152c18511420e1c44d88d7054a21fc3c6834690930e64043808b0632401a1a3c38506fe215c45b832902360d12152d00b043e0a9408a834d116e0ca47538346854b0e640cfc087011206e20c2c387113606140cf88d683430e6c04380891a1d067e1c2837f10ae22dc194819f10fe046c7538344833f22dc194808701120e6c6f6882d0f1a342c1a24185a01a06120ccc62d0fd21cc20c2c37f070a0a847fe808d010e00a400c808b00560224098818507b60f440cc819f050e06841528ced1b2a09c41268ce91e36023c49342a5805200640988087071e403c66582a51a75068614382a1011a021c00c808b005622d442a88f102363c6c677824d11da0e3c1138cf6833f0f441ed8029003204c4043808b033e22d442a811b198e023c46f419f805200640988087011602240d0819f201e331c1548d051a6e34ac1ab82711a5906866758d511b3a367c1ab82a91b2e09c46c94199810e022c044887d10f20cbc0cc81a1072a33ac6ce879d05520a9e7138ea883430a840468019011600ac1438ced112e365478d824c8333212405b81f5011a022c7a0888f028a0684143838f112e3c6c0cc41a1816e023404580891aee3acc2928d790a3222420ccc8790542021c00c808b0056093444a822719ee36e20c2c38506fe0e1c44d8185033221f20cdcea71d51066643c900f1d4e1e620c2c029070a00641bf813105423ff40468087011600ac0448199050e061467781a119b633940af887110a23c6c126886b044e339a0c2c38506fe00a400c813103320a1c043838f030a33d41e783cb054e066c46242a79a4214ec4a3419b830a00a400c813103320a1c150808d010e022c015900510ca3c6c08d824d12c2089c68e819b1985068615282a70342364413d8d8c99df021c0448cbf054a0a9c68d827b1a2d33a666d8ce906ae33ba0cfc087011633f40cf8d349a43023404580890a4e1494346860d0dda1b6c1f04ced810e022415382a319d933de67b82a51b7534662bf85a499e7023404485530a4906660458d190332066c0cf8d2083333464043808b198e06646795005a00a225a687c1ed036d248e49185331235342e08a81b89a0b342c68283d11a1d403e807901110a204944315011823a046c45f500f909221e4091888a9a0b341465e819b1a0d342e685838f1a0938be3538e2e9137403444d853b12a140361cd808700520064044838506fe04dc0dc4d95810e022c0448ce71b260a946ca500b8736021c0458089057a0f6c0db50098dda1b827ffc39d1ffd400e1cc80870116400a803c6170585363e14383950bea1e7e401879e9a33021c045808919d6363c0d08d189ee711e47b9471186b61c4435f5005830a25a2798c08d01163cc2801c311058540062bf85e90b493ffe11d82c49ffb00a47fdc1791df53fc63508ffa99eb3fc4691819f19e93fee1ad86c10e231c4441b43978d320e5a7fcc4c10a4d3fde043808903ce))) (q (q (ReplayFast.packedGroup 6 0x14f45e950378a72288281ac22720670ca41a1498187f62602818c61d0bad11b62538666855b11b4156502f8d12148a50fca1f205a286429a8a2ea05b14dc29e8bd0943f14e4299853b143d40ae51c853d17b5283e5c7853d141d40a62f288a0a04f09a42ee409f81ca027a336c485092219b2812c48508b1408e20288c4a0430fd424684589c730ca471c501f8d621a4a2efc5df0d8140761d38fca9f3f1b9c7cf501b83063e0a80cc4c30069405e74a86c0a02b09a42ed50138dd622aa808c4990cb1403e37686dc9223160434e89108bc31abc2f0500d87fa0fbc2d64f438d3a3d0c44a500b8bce2282804ce390d85401e2f4865a85530aa41e445df8bbe20b2802c4c50d25400606e8ec89f471a547d14ffd8de615e27f6c67f0d9d3f9e18b82c692af255c6f64fd9847e16ca7e0c21305ce0a7a7cfc6a90dc11ff62f187fc99db035c6764e5b838e396a6fdc1c71bf5388e2488e22918b17944624d2181ae34823dbc3e70f6d3b9606b8ee4903f073440f4f5f89023d7a50ec69f1439037e04380de96c707245b14ee985c639c241cc6f31dd120c606d883890530364418482788f220a2410c1cf104d15de16b882087bb15dc1ee4f9985de3f027b8c6111f310ad617482b4848f0e7412348b58dd222d2716c6e71c5937e61738df89c1705cc7054f678b86214a7a5c08101063e0a7a4c49705d60322396c72d000200347b24f2f8d623cba7a1cf7f0d813cc634785dc9e53162c30885ae9e2f1974781cfcd0d853b5e06a88529d5b0f447ec4e75854639d268bc49105d61804326485390a6345a4b0c20312c13aae2ad81389d4f1bac37049c18a5a270250ec4b309c1270629d8539143926ce4e0852d0a7226ca4e0c9c10a6225fa74ec5890bad1476088851c81bf019406f8e029c6b1a4c1f98e338b2a00d2711c6011fc938761098e1c87f30fe41df4dbb82123a7a689c3a10de6344a6dcc20b04d936ce04080fb038a3962462c69d0afa231435f4cef8b8633ba6cfc0671ac13676291845c87bb0f741ef4d978ad614442b04d95851a1ddc7f6475d86a23eb2391c4cb0d250aa675686c280830aa40ff82cd008236541e087230eba3a5c7f0825506820d441c54d9585520242693c8610a722172637c2f9079106be0d786ce8ae715cc36741b19a4e06c20bec0650046005c34c8c6f02fa04da6c9cfcd0cb136461ab88169b1b1c540384d7790661b0a6b1c7eb0e81357e1a88e669ab71f742694d5183fe095269dc1a7013d34d61438de69a531a4434584fc9a4f008c00b839d074204c2691c2031c991c1e16987068f031d6c3c04d138c2e1b3a0d8c0b9002e06c2652c6a1192f3a3471846778cee17124abc82d0f1a38c2103c207040a1e22488c6bd0f1220aa474c5890b5d231e3e3876490cf0b6476b45df8f1a0d222edc5df0d0e176a1efc0b907bd21660068420836306c404e47f18e6e05223f7c357078d1f8e0ff8d1a8fb71abc6a8467d818a009c33e478f87d6112237dc1c51fcd066e0cd86c28cfb183c22c45698f1e1e62282c5050ad2219c3f781450cfa14cc1be88e08cfb0df447445698cfa0e1c05c886702ba07ec2b4849900d601943f886fb02ca110c69d83ff1aee1a9c25987db09a51bee06b806b00d2019c6af8d611aba355c23985bd0df6214c3f1825690a7004c0028f708fe315a433e80d7070e02e4433815d03f601ac03480670fe2357c6b08d5d1aae11cc2de86fb04b61f8e16d82d91ac61b6c6ad467d870e02e4433815d03f6019c032885919161aa46bb8d3b09661fc40338065193201ac64a8069191a16f464b86a710a6137c2ee85df0fc615ec36d867d06a6324a42cc3870172219c0ae81fb00d601a40328d13028a24444ab8d77118e329464e8ca10d5216f41ab885910a5344e1c380b910ce05740fd806b00d2019401180171a26329464e8ca10d5216f41c1837d116623bc2ef88e1026e048c6914d13870e219c3f8c37d0fe1328e30a85ac92e7252c2998972993f1c543dc841898fb186470649718c321b3a489c3291e2d23661f28f668ffb1ff47d448cf9d7e0bfa463c0b900ca05740ee81fb194522e6011801702660e7c09b486d84ba1cf40a741f583f60e6c0fa4867871234d2429c9710fe714cc4a047ef92ae14cc4984569871234d43f7856906fa1aa41c38383071201ac03480650046005c3f8886703ba231c45c81371a7621b442981230fe6321c36d85de917301a403380650046005c646815f026e3202433c3870fde15a41c1838900d2019401180171172219c48981371a76233c436c06b00ca008c00b81371a76048c64285bd1911219e1c186a9070e22e41be87ef0fe215a41c4806b00d2019401180170bbe04dc69d8123190e320436d885380ce01940118017026e34ec0918c7d06ae320a3f8c8e903ba23623f7c569071202e4354838703f60df41c180651946214c28287ef0fe1214e032806b194232940348c9d0b7a019c645885310da0d5c42cc5df0db6327a2b4c37d070e0e0c1c4806900ca344c693886710b2214c2b4884e9a4f0e0c354838706fa344c3f883890a0a1fba3fbc78d06891fc60348065117a24dc470890d0ad315a419487f10fee1e343d783430792087c17982828fdf008c00b8137017207ec03580690fde048c6928d291a3e16f43f98d230bbd1fbe46088c7116612cc2b487ef1c45) (ReplayFast.packedGroup 6 0x24da816c06b00d2019c35b913d0d1e0dca7ecc3ff0932110a7c8c2eb04320a7a7b2c39f2181393e37b8e4e947f14ec8164a2f947e28ba73cc6191fb108e630c8238808303340204e778dd23e42736c05f1cd9343e0de8d0e876707041d94289851239da690c5c31cf233ba008c1631a42381c40c801100063d92183c317060e03228a6c6eb2299364e6c9900aa2cb1abc32586dea2c7439c3cb4b2d8b5a41cc4494b1d965a14e458e51618c3a19628afc39d0d9d45760778ea0a2b707c48a851599f121afa8abc32b22ab046c71e4f8d8c7a3e328a9c2e51ce145461dd80c891371bac1dd86df05ca226a8a7c1f107c145362a98578a1170cf419d86b71a5a162487588932116444a8a5c2c7058a0c1c14f4fe781323f9a8a4c089011a149a8a3c6c70ce1451613883728c770c3431d866aa0d31a243458112972741a45c985391745247e2968539123d450e2c7823704c3098410e496b925e14bc4b551418ba21a4a89fc39b03da06ea2acc559019144f635b85dc8473163c11c85aea27706ec0db81031f85015602a8136a2730cf472151378b1e44b2897c39f037606dc095912e85570a1c15550698a5a41a289aca670a722992899c2a3078944c68988b7b0a5e2d6a898c52b0a6a2d62897c089006944b630a85ae87df02341f7512b8a6614d45c7510b831a442a894c2df05ca181a893c287072144960848efa87df0fbc01a512381ee052a890c2e9053d447e1fd84568df7136c37d511d8992063488e90b70a4d4476290852308b20634060511b8d6e444c3495005821a1a4a35cc6b9200944662d7868f0b1a163c1a79117825600d288ac337067200d2889c33b067a00d2888cc9909b632e2887ce4303711cb6031872c820b04140838692a21b02f40fd41e583ca03226fdc2031bf523d67c380c9013223d2885c4c90a4544262638458a20f00a47e94aff8bca17a457f510581ca3d52881c57f0be50e5e30d8396a0af089c82b51018a5a43fe29c8b14a1fb129c33550fb844e35de80486791aed43e654490f78a5e29d2570cc230a5e2f6225ac4b509662ec2568cad10a722b8282ed05520b93f4e00c8137033d30862978ad897df2fbc2968fd297df2fbc29c8c20a0c314fc7274fd19fa214b48304fd19fa230921a9c5c706a60f1287ac5570dc543ce3758f910db943c65938539162d42c62998535162138ce2c98e328b2b165485845a9844e16a26bbcd770b4943be34f86a1166143b611a8241006943ae35b82690b26108c2ee50dda1ba309a874c53321a1428e2f490a2a1cf1ba431c88b50cd23cac3334d778ff635da872c65b05464352870d0e10d8536561658d949f2f1a847cb50e3864212ac33550e19bea346286fc5351361437629c8bf4a1b70ca40918344a1b3060c0da4ecd85f23b3286bc52b0a662a2286ac57f0be9434e630852d186921fe113887e9f5738dc7d58344858301ac16050d18a6a2f4a867d03514e9433619487fca1972ca44e28145182143261fb842ca18f06d40db9045809a04da651c615194616bc21d9044a0f741ec61550c58d5e1b7a261c4c3203d430e12185b0a18304bc125834e80a32fa402881b8a17f224c2d650bd85f2196a85dc40f0b6142e629c8bfa936b048c4da4adb8a6614d45624acb95b614e45654bdb985e14cc29a8bda985f30bc29c8bfca16f123c22c50b58a6a2f5a859c63d094a199a858c2630bb942be2c485b0a15b14fc37050a78d6e429a855c61511d142a630a85b2a14f109c2ee4ecd83ba0f225f4c1b51d9a06e25e8cbe917a1429612285b2a1470be483550a18a5a14cc59c509f8d421a74595509d86521a841ac509b8b86346a84cc48f210d425e2c0861f0be9425629a8ad295d709ec1f04ac995922baa849ce6903752b2629a852b15913fce05b81fb1fe542463608b0f8d421a7c587508f836a06e407081faa11b0e94370508b848a16c2844c6c50dbd421e1f78458a10b14d45f8508383d20f82840c6b704d216242ec4a9b953614bc53d4e358d5e38d281dc6e7207541fe17c8227122541f677d84fca0f714d42958beea0f318743344c5d8a6a14ac5f54bf397e614bc2958bfc97e7317429a8bf2a0ef09dc2ed4aeb959614bc5755075865238f2839c58f046e16ba838c6b50d25292652485350a6e2882508d071172a14f450850718a6a14dc5064a4997ea14f452449f3a0e22b2c29e89f2a0e314d429b89ee93eb2b3429e89f4a01b1854806506f964a14ac593506d8a5e286260dcb110a5e2c92517cc1b0a5614c45174c1b983614dc516506b8e161afa834c52f171d419e60f852f17a9419660e852f17a53f6e7ed889ea0c314bc5ed4bd1a0c214bc2958bd0a0c72f5429a8c28a0c32f3c29a8c1aa0bf30742958c26a0bb2b642978ac4942714ec5094a3f8a7628fa82dc52d0a722faa82bc53920ad4166296853917dd3166296853318b128fe2968533147d415e2968a78a0ab14b482a4f978652208c7cb50558a722b225f4c52d0a7214cc5f450538a7a29d2828cac50a7a27c2514c5391451413e2998a7aa09b14e4512504b8fb21f02824c53b13d1411e29c853b13dd411613d8670a08714cc4ff50418f4e20aa751c57d0d3a3a8a81fc3290d4a1e22813c5890d6e409a81ec2271c7338e46f64ea586523a922d4c6c1105a1fe43c685a909a20d22776c3211dd940ee35486dca073)) (q (ReplayFast.packedGroup 6 0x612010c021010e00b40148019005604cc897813690e30c5412642a5925e0a94438450d810e022c36286c705890a961c383830a1a24bc05b80870052006404481fb026e06cc51f82a4925f1424497853912a1220e3098882a39f1a2c34785d6a39b0a1c38951cb84f217728e4c0bf030a0efa798c68b1e61471e66185a1199947161bc8184a3431abc2c891a0a38700cc018833e9f47185c7d14a07a386281c2998a02a38714dc29d8b6a940b2814298852d14052816502853b16d13b56045808d1e353a361ce823b057d2be62ad8ed495ef111488149e38bca278a3d9c6970d3219e657f8af70bce2be21a1c51f0ac108160ff8205068509660ff8258897f1a847469032881319e41a1401587d21be400a87b3097e14bc20451c18a7a26c28dfc20d231d46f67c68e7ea2b31a848ac455f8abe33a28ddc5e713bd30de61b8c430bc630f28dccefb005e09b28dbc53517a946d631f8668a1a3434461351b38bce17a461851b1986a179461d51af895619c28d6c6b706e546ae19591a9850e0e528d3c6130b22181a8cdc60f0c661b9c333919b0cd10fee1fd851b08b946961d28390a3470f14435c61d10d5468632085d6a33f08fc2d7c6190b5d454e24b91529eab1854333407d850601f41c54afd8d5e19042ec41af8d2e06bc30c8f5494b3296455c828715f92a0606a86571501467636681b69d7f3afc75e519ba0763cac716519981160bac8ae519785b2096a8cac5bd114d3d9e2408f669f9b03340394ddf8c9a125c3704dd985d60a7a389cde7074e1c4a6e3c6ed22a21b826e2cdc71b8a375c2e18dde9b8f37646de85b91b8d37662de85bb1bb134862408d208cbb3f3432e518b8e920622894c58b0c2244a47785163873606da891c219052d42b62478ce6a13308647104ebf9d7e0bf2846c3eb08f2106a827c485210d3d4619783928ee30804151877083bf332466181df198d38666658cbd197e33147a88cc69507020c16582a31c8d2a06165830094fb04240aa48a9891a0fd421647ed8b7633d43b687ed0bd5229e7bb841b114b0034451c0131c99149e1fe85270a4642642d847f78c22462a387c4830c5d1bfe02f806106b91a9e39d86ff0976448a280c5530a45055e0808156868b048c3fb432d868a2a141968a830bd2179c53e8a7f0b121c3c2d8821f0d4e297c1bd85008d4f0d14542832d150617a453e85e714fe1c3c2c485b1043e413c71c8a5289bb10c42ee432d868a2a143538a770d3e413c52988a7114622944c388a914de37bc416882b106e1f743f087af0a02464453d86f3094e2a0417983c903a215e429f8a750966048c26f84dd09a638f409f83e500921684205832d1c312a068c88a7b094e0d1454288390cd6185453e85e50c7229fa467c0d5119e01ca280c345150a1a9c53b8987209e294c34f85010bbd22a68278a53068a2a1438786a714ee22a453e86150b66087c8468dee915322944c388a906f2297a454c345150a17948278a53115208a4111859f0d4e29dc0a2904f14a60ca41a28a850d3e229c4518def1fe220ac3ca835d05b2095c3b28f97097612f437e48a9a09e294c1a28e39150922961a28a850e1e413c529837b14be38e410f88a5215229f2452c345150a179453f88a514e91c3e1a28a8514ea0ffc3538a77209e294c38789870a66142c53d470f8966048c269870f1bdd22968568a7d0d4e29dc2598345150a413c52988a5115218e43cb916321c6183c540857f1f2e297c13483bd0bb6109406450ad914a22a47d5508d905a1e347548a649f5718548b146ad843e38e224fc471093d1a9e27f91928a03048c53a4345a09e294c1c38a6f06fa297c1948389130e0d1453b86ad0dce140453d8a750a5a048c53c8fab0ab642321a2d04f14a629d4259838906fa261c52f8123028a0ca435383450f161aa437387950fc20d6c85684dea32729ec8c8c53314e9413e82783831509413e45288a9209e29fc2f285e714fa2a0c12186151e5237fc839840f081a224c53a852d0a7629e488e89e8a09f0ddc8c88a7d0bd2413c541463b894e18ec1df504fa09e0dfc537504f8d5e297c350904f1bda20ac3ca86390bb2093c1ac8a64a09f297c53a857b1bda20b48c98a7709fe413a8c9c6a10966208c1978a64a3230ddc52f8699114a22a412185890b6216bc1ff86cd081e103488a8a75069e04546f6882d0fba134c25884b30d261ad453b44fda24a13f21fec68d0a46149c1fe90b68cdb123c22b46358cda18d4302493788aa14823fdc57f0ff6200c49b85a4a31f015c1f74f618ab63d8276bc2cd1dad3bae06e8eea9d8f01747634eef81d60194777518d81160b9c06443d588f20fac20c421b85360a5c10d8604879b0f541e686ce9e270734789518b8b16181a8c4c6330cd1461e31986069d4b1a848c08ea4a15b0e9485651858d3e38fa8c1c71b00e1460610f8282a2ff094c2e3517d8d76143a8bdc535110145e62998537110d45561949154a2ef0cac1c95175906a402a8b9c0c5018617e432651719242245e2998535122d45be29989209f9b3f3435f516d86561e227f5c2431ad13d5e01e8feb1ead37d606b80db02d522867d48df5114145ae23f8548a2d313542874fb99f7201ca8b3c1a5205d3216035806509b6058c642513d89b60042860c6e919c90d6619783a706b124de86a821f050a0afa490c9210a72) (ReplayFast.packedGroup 6 0x11c423984f319a2333c13688a906a213540388e5511f5004606580e918f203c466980ed198247cc6628163037e00f404180bd017631cc0088ccf042a09b41a8807110761c5416a8737199605341b5836f09aa4322008c0ed198203a463c8163037e020c02e80f119a6032c00884db1d7a335438a87190fea477c16b91f11995085606580e918f203c466980ed198247cc6628215042e00cc05e8c7309ca10b2279cc7308e211cc23a8cd1199e335427988a8a3e7020c0b181bf05a620ec433847508ee332c66a91f18db633628f7c15d02c6475677d8cbc9d870b2c1518ec31d7d05ce26a84db23a905be0e681c9038632f465f8cc102de05cc63c51ed8f720d8c6f98de5199e16d420f51eb886a334a8f4c2711985479e2f6829ea3cb09fc66151e380ca03a406451e1832e063a8efc08305aa3a2270cc0ab016211cc238847508ee333c6688cd519b2023445491531c323322770c2cd05a633247708cc69f6f0fcc7db51dd86ce32f2780c06501ce10fc66684390882333c66983e508e6335c016827d092e032416482eb05de331c7808cc482ef06fc0de8cbd197e05dc8dcc4eb14f93ad60bb8eb4923b07fc166847301ba125c2488cd519a2021448e8cc103860f8c68d491d810a11cc031891d0f823a1c7288e8904aa07340e48351197a05bc65f491d87d6106c1f1c5bd19ad05ce0318cc901ba00f403987150f72397c0b98cc5059a07fc813825519b20d4424b849119aa33447f183d5039a072426a8cbd1f5e32fa0b9ccc901ba00f4039871f0faa1c543dc846f07c616d47888cd9092e124466a8cd1010a0f5426a84db197a05cc8dc8a7d06da32fc66581c712390f8e23780dd1d9e33442488cd90caa0f8c25051db81ce3f1c63c91d9807a474a8ebc03d1ee547560ad8cbc9ddf11fc7778cd4a3a7035c039427d887e33341f28cd91dd61944664827d209547461408cc8a337037432b84a09d5b3bac66b454185460bfa1f1c48110223b3c20f8ead19a215041f18cd4a09716e48e38fb1209617aa3e4c3eb104e1f247438fb0a25f01843998e4d0f9a004c2264d238106348a890cfad198d0ff681383fca15b004c677502781ba0b6c7b34fffa09e3332777c47908e63344669808d1ddd3fe628f8c0e9fa707f41019121198d18ae32985bb059a3d7c041800b198e384c12b82e905421db414d88070bda18aa7afc2cd00c2393472281fd04060a847108cc6917716ec43c88ba9e5b123403586530b760b347de8cc70e0e1db4403862b0bda40821fec27f18f1079632985bb01620b346698eeb199e01ac24683f51c020ff466581e51f7a331c383876d100e18ac2f6845887fb073c0e38cd50a3e32fa0f2ccd31dd6333c1fa848d00d600b463981e5197e06f40e281c9198232f466a84f90a3622a40b8815502b2006c88d859107f9079628f8cd5039a070c65e8cc10212063c05d802d03ca36ea27accd30b6a0b3443c802d00da0bcc639872908e611dc23a8ccf19b233540358e19198203cc7018ccb1b2213d465e48798002002c43c4e198b6a124c03585d3198a0b34016864b1ede032466980e718f23cb470c8cd09e5b021423887289c33039c63c85d3198a16d463986db199613d465e8e1906ae33348cb8f239ca63db227ac423084e00b42e485b500d613d41a891971cbe1c5403b807302ba00dc0aa810d22353b2603b8c789c330fb42e990b712ea17b430086db1c3113d60ad84f502163d4a1f1c4731e46204c743841b07c6004c1f28ec919993c8e168865508e618b2764c2d10caa11cc85690b70a3e17b465f81c7038a332c65e8ec9198a170c3158f2304ad3b261b681529d5b0034168865501ba11cc03187331d921f547564eeb8b72195406e84731e5a106c7438eea9e5b195406e84731e5a3bae3e98eea9e5b004c003865505a2037479682ff054216e423987191d2e01cc12b8c79198a09cc66182a3198e38742f68f5f0f8a1f3c7754f2d8b720b4432a84730efe1f143164f1199920b4406e8f67198a09c4664865508e60374661803d00e61c7c3ea8eeb9dd63ab629a84a09c5305e478841539c5233040a981710212056465f81c719960f447568e9381760efa714c1bd197e05e48924d7999de333a6a3c02d0ca2194c6698cc905c6206a6a0c5c307ca12042104ceb874238824a8c3a1013206ea276c617062a3a32272c4ed09ca1a4a279c4f309ee390249cc0d31d2524ce27d869288d73f546a0446788d6351c2338cd288d711ac22f8cd0923b0b3c763491b81ae33ac24f48fb82c6053247bc55719d11d7e39a875e917f015c208449f88be127a45dc2db0e51006600c82c490af35846bc8dae83eb15ac077817f03e9141630786ef10a218cc8cd903b0cce14fc2b5850490ab14ec29e8bd4909b42ac152c26d050500b6152802d10aa0e7c096819e854b0234044884d022a0dd47fc88bf11760a948c288570a7224ca45fc8fb0a7223da45dc8bf0a7222ea426c91d12a2213449c85351235254601681e710a924760438089123900b60168020926b37b47148de6925f021c04586171ffd247e043808b1ffd00860438089004224760d9885490af23dc8c2891c90ab215c42a4871884e409a432c08701163cb200cc019005621c2016c02d06eb247c49a852f123500b605b802d011202347598524805b21942b78029016e07ec1cd8fd306ea)))) (q (q (q (ReplayFast.packedGroup 6 0x33022eaccd9021232fc0e3814d198a018404080a90f761f2405a8e890fae3a1c2ea84d5181e333c2e188a30841303e26a8109197e13e466a88210a2214647008cd08bab042465f80810152071c0a68cc500c21f2439887e9181e33542ea8d5f8b76335a2eac0a90e1e17b42ea4c0f8f9200c47a28ccf181e05e40ac4c0f829a33142e18109197e020405481c71abd1f2608581090906120423e8cd5199e334470b88a88f771abc3dd45d5821232fc0e3814d198a0184054802f0ba91eee2da8cd9021232fc0e3814d198a0184086810b015200bc63986930b22175614f8cc704060e3c2ea82910bde33446918775806211bc22c45d5810202a407a87751cde3994395818b090211f42888ccf181e33420a6c367029917362408277082731e438085b919ad0536086810b005e31cc136814d199e0db62e685d50d250536639810d021600bc13685cb19b216d40848cbf0152104c0a6827918f21eec1b681c919aa123c2448cd119a6382478847bb890200bc06d8cd3090a12246688cd519ae0fac28c841b0f921eec66387c71d3f479c226436d98e6172c13c8c7919b212042da80810e010536639810d021600bc13685cb19b2008c01480c9029a31e413b80eb19a5053601480230192032c639810d021600bc13685cb19b212042da8109197e020405487010052008c06481bd19823f1c7388f1081530b240a6836d19b200bc0548e9f0c8209b2770ccd31f8e03ac6608c7902c601da74fc0a904ea3324167904a9c13333c136826f0b6a41dc66191d718f11ae6018802f1f32174c2fe833d0d710db61b680a88d731ae46dc4371804600a40758ef2829b02a40a68cd906db0b4475f42d586da053a0a6c0a9059203d4017814d092a125c2488ccf19aa334474f826d06a20b5465e84db1e260db670483d485ab00bc05482c91d3e09b4639810d06e20db46658f9105a93a7e324814d81520b240118029005e032414f8cc7059633246dd814d23d136ee190864c8b97172c8a040a9998a0b34664802905923a7c8f18c7905b2332c0118ee9198203247118cd305a6331c16d8cd9016602a4018802f18e60a7c71085ff062e0efc19e86b90db636ec3208cd5021a36e465e913d199d3a7e66282db19b20b4c66382c9005e191414f4e2385b633642458ee09b771b5c2ff869289e31b743438604898b11d429f8c731b760d9474f8cbf02b2042c26284d509de13c466786931c46334428c83d50f7e480e3eb854c9c473a7c018836502b236ec7118cc91e3a336416d8fe584ea331278ec4910bfa3f92711c2d1059633647118cc69da3073c0a983651995201e2dd82db04ae1db44038ed091f70b6c26d85c311f51e8623b848108fa334c6678cd1011a206a16eccc1037e0d4406580b7199201b40b180f306c6332c16e83c3076a1e8438c82711e390b5616a8cc6a403072c02f80db0e2a00243fa82d9059e3afc66251ff8b6a174c4088ccea3fb00f48fdc26f198547e61728ea09c8b020c1518e44a10f39444b040db81ae036c84351f7855e331a45dc2db117547d62c886010bb147ce66891df8c020a7a8e3c0d901aa421e660827d18f13c061688f00a0970d8c665500588ea3b1a800d1eb199d3ebe26d841e9e5b09e463c4ebf84ea332214ccc7919960f0c16780d304e2330c01e8ebf05420a8c66382131be6379414c8ccf0b6a18047b98cd09e3b3af46614f018ca60c02708c06b005a03247de82c905da0b8c6638cc51992080c70882570eda201c78e85ef1e5a3342768c2db08de18b26dcc4950859004616b8cd9059633240a68010893702cc05482c900d200b41f5849b0b6a37941368db9198e00bc66182cb007a332403987150f72106426a815b197a136c0088e0319a9126e0548f73007a47a216ec2cf05ba332466c80f109163b6a0f0c49b0a7a0782729c15d029206fc0bf8cc08ccb03b4332491d999a0f94825427784ee3ab4664427d84f209f421c8cce84fb331466b85bd087e33341f28f0119aa11fc20d87c11ca21c1c663827d04fe0a04661891d199109f666b84410872334c13e8cce8fdb330c8e387ec923b0bac04580e700ca4664669891d0191384601685bd0b76333c7688cd883330b9c663808305c233241778cd900be0b2406e84770caa0662436c8070c5909761c7818a801f072c02f835710da3a247488e97001e0972436c009001621b21fec65501ba0b2417682e9198a331c1fe8cc30e0e38442a04d1b8106080c68d499585920b841718cc51996080c1ab88fb84ba1cf44ca44f38caa400210bc4e919a9070665e817786da332a0a6c0830ba6333c0318cd7019602f405d80b7029a31e407580e723c6334c6608cc908e6195c16582a31c8a070c0bb8cd4829b080410f85d3199e335c2da80cb017a00f40398f730e2a1c5c6688e9b029a1d6c66482a31f6608bc2f69087238d05360788cd3029a11cc23b8ccf0ba633620a6c0ed198203c466980cb007a16d40418c73029a333c77284d503820b5416b8ccb19b2172c2e88217197a139626d836f8db6335210bc36d02b6085608590048383017441d87f5197a06f40e08cbf19960db47d7414d81e2334c01e91d30b6a087c38a871d1cbe1f640a68cc50ba6336466b86510bd610c48e3414d84020b4c12b40e99ca601ca008c0e918f200f40768cc101e2334c06580bb037e058c8f98cc50022) (ReplayFast.packedGroup 6 0x1d24148818b0bda17bc0eac51108ba33420c0c1d5199e060466280ef018e00c413384ef085907560c08cc503aa31e402e8109197e03bc1768ccb05ce331c8e381530176020405480f509021cc472d8787032e07641e083c31e7a33020ecd1c71e02335a0eac109197e03bc0c08cc505da332c1738cc7071e332c13e8cc10786471c3b88273198506068e38153021232fc040818119aa120c0ea8c791abe471c0ec41e5a38e170c0ecc7e323c907560a981c99176335a0c0d1c70152006c017818108ee12043e48cd3199e16d427c842f086e333463c8cd70ca63db43f687150e3a397c3c387d904b60bfc2f58351054216740ac83810499060603091c702a603bc0848cbf010202a439887871ca2060466581c918f209f466088290ca6335a0e4c153021232fc04080a901de031c01881c9199e170c0ea41c989f210b42da87288303031c05d82e9198e080c677814d199d054e07780c70176042465f80a9004600a405380b1039206f40e38cd51982332c701827d05da336463c8cc5029a3d9c667414d9c22335a077c0230052053466281530192060466c836519a211f466080ef0cca33240ec81e519ad0766014802302a6032423e8cc11f8e060466c86651992195423b80cb03b2332c0a68cc5021232fc04083011ebd11f61b28cd1030233640a6847d0f921dd4317c59115f911f60848cbf037a0c040c08cd90052008c0a980c9019605346628061010202a401786d686030c04667836519a216d427788a886030d94668818119b200a401181530192032c0a68cc500c2042465f8081021a02a401885c309021b5466081bd0e620c043f48d9d0bda18ba1b2c18119b200a401181530192032c0a68cc500c2042465f8081015200bc23e8365199e170c36a8cc1037a1b5e3988d230fd2331c8f3862e8dab032c294c27d1ece31e21b2c18119b211f40a981d919960534662810d021602a40188c7306ca10b42da86af0d26164466b8d470c5a204c74b8fd304ad0d960c08cd908fa00a401181530192032c0a68cc500c2042465f8081021602a426a8e1719aa072428c920301690c0604081d59cce0d4471441818052008c0a980c901960764665814d198a01840848cbf0102043408580a9006200bc63986d70db61a4c66a81c90302334423d8fe30a3202d439887330efe1f5c72887cd0a9a13540ea829f198e348c77185b506a219341df864f078238941808cc883ab17b42c8844d1b720fac66741818bfa36720a9c14d198a06040a98cc7040611bc0848cbf010202a40ea8ccf0926125466a8cd90392357c72641d5829a33140c08153198e11bc0308109197e020405480f503aa336424b849119aa33440e4851907d602d43998e650f9a062429e844883ab080c2378109197e02a467785c30eda348c3e181c90e1e33541f5848f19a106060ec8ccb029a042408680db0baa334c24484850a52060463c80d501a6332466083d31cf5060665f80db19a61214668848919aa14642438cd904fa06cc2ed827d1982331406d8cd3090e333c2e18a4303aa06044ea415383b2332c36a836502a51b56237814d198a01840848cbf010202a43988e890e66394474387cd04ba336436a848d199e170c856870f88de106a36ac109197e0204054846f029a331403087330f9a0974017829f19a2336423780810152018439987cd1d123a1c2f686d50a3233542498ccf0b860fac20d46d588de11341f583e7199e13ee2188ccc84bb11bc0178495092e12446678cd519a214641f58e9e83b305346628061021232fc04080a901ea00bc0e381d90baa1c3c732825d08de125424b84910e66333c66a8cd10f9a14645b183eb071e1eec226425d8e1e39940ec85d5021232fc0e3814d198a0204086810b015200bc639825d0b6a3d4c66785ff198e0a7c27d85ed0c023354668847f0a3244ba2ffc1c7015203d40188203071e348c383818b08f21d942888cd11cde11742f6829089f70a7c2ff87ca84bb1c3c73281d90baa042465f81c7029a3314086810b01ea00c4017881509f61b546688c0f053e3814663851104b91b5601881d909f617540848cbf038e0534662810b021a20543878e6501ea00bc36a829f198e0e3c28b818a8dab018463985ed0daa1a4c2ff893289f707642ea8109197e020405481c7029a331403080310216043440a87330f9a1c3c73280f5005e31cc66a8dfb19a214645b1838f198e0a7c2ff85ed0d2611341f58ccf09f636e26fdccbf1b3a303e03085ed0c0224ce6fd8cc6902b31cc40a8cd508fe11ec6678cd1114736e478e8932902b31cc3c28ccf102a11e46684815902a18cc85b478589f236e2387c1d90baa042465f81c7029a33140308081021a042c0548c73016a1c3c66a878508e611c46678cd109f23d4c4544785821604340ec8109197e071c04080a9029a331403085d5016a00a4011846f01921c3c66a87850ed200bc6398cd31f8e3bc46608cc907860c0432791eb199e11e466888150b6a1c1c8ef8cc6902b19342fe87cb8daa1a4a387c47508fe40022eac0230052032c06d80c90916334a0ecc109197e071c0a68cc5015203d40118029005e33642ea80cb01b603246698487091212146678cd519a2170c28c81d9102a1f2c38788270f7717b414f8cc683b3036c669848919aa12146688519015639943eb81890a92065c2b181d91c16)) (q (ReplayFast.packedGroup 6 0x14210814510390ece0778cbd016a33140a58ccf09020714054808100be1cc472885c304f633d466141f78296333c24080ef197a07140548081016a33142e18e6683ab052c6678481016a33142e180ef197a071404080a906a2399c0c0c14b199e03bc65e80f5004600a406580db0192334c244848519aa207c66840b58296333c0778cbd01ea008c014802f030202d406580db238e334c66482e11db647e4778826d090a336466a835119a2335c2dc881e816b06040ea80ef197a0714040814b199e02a405a8cd904f2104a05ac08101de32f40e280a900be060c0c081d5016a381c39887a50296333c07a802f05de09b41a8833d1d223c4c08984d519aa132424b85610db615bc6658cc1076a09d41e18cc883ab052c66780ef197a008c014802f08de120423f847319b2335466982ef22ba3bc413680c901d60b7463c4181830603bc0a581810766334c0c181d505da07dc0778cbd038a02040a58ccf00be02a401180290916032477087150fea0dbe23f836e8767060c0ea82ed03ee16d40778cbd038a02040a58ccf00be02a423985cd0e6633643e183719f5e0dba0fbc14b01de17540c041878296333c0778cbd0102071407a80a91d22136c66a8e6d02ba017c39887a50e561d240c3838f1dfe065c1d983c103ee33020eac1830296333c0778cbd004600a40c082ef0baa075423784730192334c7e38ee101e203ac6608715199231e439b8e8302c60d4414c41d581de052c0c1818105de17542da80ef197a0714040814b199e02a413c870118f1060683491cf0bae1a34089414b81de32f402f80a918e6052c2da81d5030233142e98cd919ae0dc465f8081038a173c39887e904ea3324329862c8b9f052c0c08cc504ce008c01480cb01b603242438cd286e3043c088836c83030dc463c814b0b6a06041a880ef197a0d5c2e78ccb014e06fc0a08cc107a23eb466387071cbe17fe38a80768b9f03bc65e818106ae332c054814b0b6a075424183510b9e3cdc66445cf86e231e40ea814b0b6a02a48e385c990f21ca2241c2e305d2332466391c71a450dc60c080ef197a120c23e814b03aa03bc65e827d198206fc2ff837119a6036c2da8c73050209fc6648cc319ae1f8c315808119b232fc2e785c91c5517fe2da82e304ce0ba46648cc5198e471c68d448399960d5c23ec279198911ee1e883be83ab11bc0c080ef197a10d4669847108ee11d46688cd919aa0754662842f86ae09ce36d8cca83b303bc65e8023005207620a5c14b23d5076679580f119963b6c1ab8cc4829700c40ec842d0296085a0e4c03f123625d4668414b81b603bc65e81cd08ea052c21c8c78829700c40ec842d09aa03bc65e80a901ea07240a582730f7907260c0835101de32f40b184311982333401f8291198a0d5c0e48ccb19b20f4476242918152379466380831d8d07660c0835101de32f401780c708de124c243849504da33546698cd9198a073406d81c98872072463c418181de32f402f80a9030211bc249848d090e125466a8cd119a633640e6808501b61ccc3ea8431199a335c328849e83030764703871b087231e41488cc50302332421883fb9eda33320eac0ef005e31cc23b847519b233547cc86b9067a3fe41fd8112830300a4639818105c23b6c40d87a103aa334a148c43918f20764703871b0e7e39440548365052233240558180852302a4148807286cb3dac148c00504a907660778cbd006231cc1b28ccb052202c40e681bf038a33546608cbf021e04440ec8cc509d210b42178f531f8e05360a68cd8885f060466480a9006231cc21685b51ea6096c66c876d0caa21b20ecc2ed03b10a461b28ccb01de32f405480f50062008c014814f0292135421c842d18f216d40b18431086a33046668cd319ae3ba401f80db1c3233241488657198a3b1c2e983630cd623ca1b2c0ef197a02a407a80310046072c4a3814909aa10b42da843918f2058c2188435198233346698cd71c3200fc06d81810522332466286570ba63b1c335826911e50a4643c8e66830303bc65e805f015203d4018829105c20b8c16f8cc51996331c0e5808303023a2406d91ea86031cf44b0429181de32f405480f5004600a406491e3019603b463c8cc102c606fc0a48e6d04e7381c000918283b300a401180c901de32f40188c73039a06fc0e28cd5198232fc0c8810f06da13a421641d588e2336466885d30d7236ea0c0c73b1d2e053c783896082a71d2c74b820302130d5c12a40ef815203d40188c730212042c0868cbf010203bc0a9818119b20b9417882eb05de33246658cc7198a471c1c7806103b20754667878519aa228c6688b6308f639720eac0ef030233641778cc503aa0bac663820301520f8c12b41d581de060466c82ef198a01840848cbf05e2332c1758cc7071e080c1728cc9238e054c0638081015203d401887651d2e39bc3a48e890522062c23c85ed03a90766077818119b20bbc66282eb198e080c1728cc9238e0bc466580c7021232fc086810b015231cc2da8f53199e17fc3b58256830303bc0c08cc905be0b846638cc503b21d9413985b50e0d09ce0ec876501de060466482e1198a0b7c66382031af203bc0c08cc902120b8c085861d018e00c42168e171ef107660848cbf01de060466482e319960b7c663838f05c233141018153018e02a407a80311cde) (ReplayFast.packedGroup 6 0x33140c08cd5016a32fc07a8023005207540df81cb028e3304665827d0ade1b6c63c834319b233442e183eb03f23dbc6699027102233243df8e7107a6381c729910c83f315bc05d80c70ac20eec0c681f883ab043c662814b199e0c0466581d505c60ba41788cc9198e33640418203213507560ea825d04ee33620eac10f198a07541a883011996052c66783e3021e33140778cbd00be02a40178d231c9a331c0ff8e211f5a330c15782a10782391c66441d58296333c08781d519890c060a58ccf01de32f40878cc506ae07560ea830119b209741f180a9021e399c6624301821e33140a58ccf0152170c73382778296333c0878cc50b8618740c08cd5016a32fc0188083010a24946638cd1091e147c22e86030bc107560878cc50302335405a8cbf0296333c01880c703aa020c0428cc719a20bac28f845d19b2180c2e185e1124907560878cc501de32f402f80a91d123a5c0ea8cd905d63b8c66341d58296333c05485c304b5043e0c08cd5021e0b9c66382ef19b2020c05482e11992471c0778cbd00be0bb466581cb0e661f340fb87f50ea61cc43d28e890e76031c07a81d519820f0c13b88191e5909de0e584d50ac2158c0f18145076907de05a8cbf0296333c288851f104e33420eac10f05ce331c04180a905c233248e380ef197a017c1768ccb03961ccc3e682ef19b2031c0c08cd5016a32fc0a58ccf03aa13542b783430ac23344288882683ab043c1708cc9238e03bc65e82ed1996072c1738cc701060bbc06380bb0302335405a8cbf015203d43de815d1d6615bc0c681fb1e5e1582087c18119aa02d465f8111021e03bc65e80a901ea00bc639818b03ee075466c85cb04ba09b41a88e91039609ca0eac1d504ee31e40a58ccf04ea3c420fbc1d5030233540c580b5197e052c66780ef197a02a426a81f702860c0466c827718f2058c660856f0686334404285cc860303bc65e81f70286075424c818119aa062c05a8cbf0222043c02f80a9004600a40178c730b96097424b826d0fea032438a86db0d664514661827504f2476c07941f783aa060466a818b016a32fc088810f01de32f405480f5005e31cc0fb8c7904fa33040df827719b2172c12e826d06a239b213bc14b04ee333a0fbc14b199e03bc65e84d503aa060466a818b016a32fc05480f5005e0c040fb81bf03963304665856f0686334436d8cd90296333c0ea818119aa062c0178cd706c63bac7048cc88687123c1a143018302335405a8cbf00620214668848f0523147c22b41f780be39b43998eb906a21f0c003826d0b6a20420eac18119aa062c05a8cbf01de32f402f80a9004600a46698f6f0912330406481bf01d631e40b181d509aa15ac2b0851f19a202143fa87151dc107560a58ccf01521cb20c5c0230052032c06d80c90912334a0c0c18b0296333c07a80ef197a3c4c3a087c3030233140e684db015209d46648419238e0034748418b830233140778cbd039a052c66784db01520d4413a8cc9238e09e41388c79198600f4039871f05223b1c3e185b510b106060ea8cc90296333c0fb8cd90b860c040778cbd031606041a883b28603052c66780ef197a03d416f82e3198e332c1ab83011e2507de0ea8cc901de32f40e6814b199e136c05480f505ca175412e8e9103ee0d441ab8cc11fba332a12ec02f010602148f98cc683ef075466482e50baa03bc65e81cd0296333c26d80a901ea1ef40b1828118f107962e1815283ab471c0c5c0ef197a07340a58ccf09b602a40c3c3e302a73ddc4528420816b054c0ea8cd9016a33140778cbd038a02040a58ccf015203d4011802905ca17540c380c923c603b40788c791982334c0b184730df639b42178cd4830f075466c80ef197a0714040814b199e017c054846f0922125c3998cd119aa1f0c0c3415383aa33640778cbd038a02040a58ccf00be02a466491c703161ccc3e181530922125c6688cd5030f0fac26d841882a733248e380ef197a0714054808100be062c39987eb016a33140c3835719960d440a981d519b21b6c66a814b199e03bc65e84db03aa33640e2803118e61b442a685110a32334422e85f9077e0f2c367418b81de32f405a8cc5030e0d5c66581d519b2052c1b78cce830f33240a980b5198a052c66780ef197a008c014818708de11cc77780c91f8e31e440b8cc0830f33240c38ccb238e075466c80ef197a0714040814b199e02a407a84e51d21061e0a991c703aa336405a8cc501de32f40e280810296333c02f80a9005e062c3958731104a061c3e387a509aa136c6638cd504ba0a7c2f6860119a20fac22685110ac215bc1da83c31981062e0a58ccf01de32f4011802908de11cc0648cd301d63f1c63c8d911981054e8e381d519b202d466280ef197a07140a58ccf015203d401880c705e20bac6658cc706ae0e3c0a98187031611e42888cd10c8e11720eac0b5198a03bc65e81c50296333c05485c3090207540f28cc9238e07dc1ab8483199507960ea80c70296333c05a8cc50b8603bc65e81c501ea0b7c1718cc71996080c4ca838f06ae23ec26a857703ee33543b280db0e92334c6cb818a83ab052c66780b5198a170c0778cbd03aa07948e3818119920ece1ab8f37199507960a58ccf090202d466285c301de32f40e2808100be02a439887331ca21f0c0fb83b3199207946778c790026))) (q (q (ReplayFast.packedGroup 6 0x330c74581770bda17bc3c18cd10e32413c1fd40c180d203046698e7319a205bc0a78cce82df03046698069090e05ba0a7c0c119a601a40a78cd5091205be01680c8829f0304669806919ae01d40758c79005a03242458cd90b720b440b9883e818301a403a82f301d631e466b802d019203040c08ccf1dd633640b78497092209b466a8cd106a205c48ee84db05aa0f5400187c30e3e474a060c0eb18f2335c03a91c7001e062c66785d3092612342158cd919aa3344134826302b6053c060418b8b6a11bc0758c7900ea195c8e38eeb19b2125c248864319aa334476787c11d0e1f0c3c387d30e3e466c41880770ac633040ae81fb07822a041818cc7054238720bbc2cb0a8105ce768814f839a32f203accc900ea335a077c49908ce246c1f391d30c3e1c543d8844a81d347bc66040db9e7e474a03acfe500ea00b42dd85bd19b2333c17282c080eb03ac63c807500ce01a40358cbd01de331466780db01d223bc1ab8ccb04f6330c0ff803d00e61c543dc8e5f029e095c66c80b306e103a603a80eb18f201a466280ef01d1036e0758c7900ea01a466280ef01b603a61a8827b1986096401e80e881b701d406d806b00d2176c6678067197a003c36d8cd508fe3ebc0b981cd0f7e1f5c48b854a81b703ac63c8069198a01ac667806701de32f40078ccb205a0b640e5885310ce11cc0ae91ef19a633041ed8e7c80eb3f9406d8cd9005a03ac63c82db02ee3b740648cc700ea1c1c72f87150316333c2408852831703ac63c8073007e13ea0bbc2db005a03ac63c80c708de05dc4298ccf1036334c32888070406331c15781ff198505de07580ef18f1036e01680eb18f202d41728cd30192036c24a8491199e334476787c11ca23dcc01e8cc304de331438391f682eb00d41f683f5199a127c66840eba3a209fc0ba8cd9005a01940bb8cd301d6062c24380c9198611f466b86530592471c13e8cc10b7607fc12b8e131d2e0a8c3c18cc710520ba46654175805a01940bb8cd301d6062c24380c9238e0bcc13e8cc1001e0bbc17582f1198a331c66583c304fe330c0ef877105120d441ab81751979062e0bb8cd301d600b413e8cc100ca333c0c581c119b2122c06482ef05d60bc46628cc719961c1c74b87831cea47920e0cccf02ee334c66b865304fe10f448e418b81d6335c01680650b7a16e46628cd905de3a820bbc47d19ae003c0c58cbd02ee070467b8cce83830b3423985bd23361f4c7438e971e3d062e16691c719ae09f466081bf0872333c239919482ef09f4660800f0aca3ad466a416f85e633642488cd1092e33541f5808503fa018c06d846f001e093c10582131986331c16582a302de39143988e891b2a195c3bb8e871f66106420d85f102e6136426b84db100232f41c6817682df031c0b8816e8303332432b91c7092a123466c8cd10302082c1098cc31f8a331a0c0c48d19a2124c66a849519b2471c007826d02e203047964171839a073c0e040c180ba0214168846f09e63b1c7ea803707da03020a9c43109d23334454803f19a2335c13a8cc90cae246a0a7ce5f0f7233bc0098fb0829712648e384f4821f063c65f40ef81a633040bf80db19a6034c6608e7d238e332406983db198101d68e38cc901b6334c17282e105be33646628cc70b761c1c3b687c300ea333c7d883e5014f10ec666407598f2471c66482e1198a0b9466c85bb05be331c38387690fae0b8c66580d3198201d40b8800f02aa3bec26a84f906a2335441087670a2203ba03ac0d31982471c66480db19a632f41ed807502ba39f203ad1c719920b8466282e319960d5c1728cd90b760b7c66387071cbe1c543b48e07014e0524001807481eb184c16340ef9c8632fa05ac0f123f100a66608c7902c600a413980ab016201a4054c867198900a6016802905ca3bc2014ccc118f23324014846f019202a466286db05ba31e40148163053102a66c8827280530bbc1788cc51b22332a007c0310296333c05a8cbf001e11bc23f8479029e3352007c00f030233540c581d5021e33140a58ccf01de32f40548029198206fc0c34029801e03d466c825d030233540c581d5021e33140a58ccf01de32f402f80a9004600a413e915318f2332476c81530f821f0c728871f06ca050403b41538296333c07a8cd9030233540ea8497016a32fc01883d5029f0a4466840f5801e060466a814b199e043c66285c3031607540778cbd0152054c0df85291981003e0ea810f198a052c66780ef197a02a40fb80f503f233642e1800f19960b8c1748cc9198e0ff43838cd30eda1f0c7f48d4119a237f466640f5818e07540878cc5030233540a58ccf01de32f407a80a701b6471c6698cc903b20b9416f814f19b2331c39f85c3210d07e60ea810f198a03bc65e80a901ea0bc41758ccb198e072c1ab8ee683ef07540878cc50302335405a8cbf01de32f405480f50a3e334404281f703f233641788ccb03963b4a0fcc1f7016a32fc0c08cd50a3e334428881d5021e33140a58ccf01de32f405485c3001e3b7c66585ef05d2331a0fbc0c703aa060466a80ef197a03d405380db238e334c66481d905ca0b7c0a78cd9198e1ce43e381f683ab043c662818119aa052c66784d503aa036c8e3818b19a63324063856b03b20b9416f856119b2331c2e18961118e07da0eac14b199e03bc65e84d5021e) (ReplayFast.packedGroup 6 0x52c38a8e5f00ae333c81391f080af01d40448cbd037e33047e381cd19aa071465f80bd017202dc0758c79001e31cc0c88057199a072432b8cd680af015c1f6803503fa084412b84f70b6a3c320a5c075019603ac764406f80de01d205fc089197a01d406580eb18f2020c0568cc70eba395a054c00d011232f403a80cb01d631e40768cc1037e395c1a883cf014e020c89040a7811232f403a80ed198206fc037c0cb01d631e402e87f50bfd00360448cbd00ea032c0758c791996072c0068cc901da33040b180a91d7e003603a80cb01d631e402e8089197a332c0e5800d1d123a5c3fa871500de33141ab836480df029c0448cbd1996072c0758c7900ba01d4065800d0fea1c540378ccd017e00dc01e8cc301d3082c03a80bb017202dc0758c79001e09b42da803507de0fb4668883f199d02fe0448cbd1996072c0758c7900ba01d4065800d0fea1c540ad406f81d631e401f806e801b029c6658089197a01d405c800f01060214000800b198e33440068cc3041a463c666806f0e2a397c0848271198901be03a80cb01d631e4007818100e23f1c074400d85e603ac10f828300ea332c053806f19823f1c0758c790106331c0068001019637942da8cd70cae01cc38a87b90f8a47fc3168cd880df03ac63c8081197e00040448cbd001e058c8f0806e814f022465e8ccb039601d406580b901d631e40078351014e331405f8083010a00246638cd10426052c666918f198605c47e38cc102c605320b8c08519a201d40408cbf001200041a88089197a03ac24c827501e6056c38a8737128e13542188ccf1e2633542b7834282b703ac63c814f80ea032c039414d8292395475e414b817e00240008351011232f40e58075019603ac63c814b199203b466081631fde01c20a5c0bf010232fc0418cc700120d440448cbd00ea03ac63c800f02963f1c66083c323c21d520a5c0750196052c38e878719ae195c17f82a11bf1052e075818118f102fe1a88089197a072c03a80cb01d631e402e87f51d121c543a9873b029602fc0c08ccc8297022465e81cb00ea03ac63c800f19a63f1c0788cc119923a0c1e18cbf23c224e205fc089197a072c0758c7900ea032c05c80b7001e31cc1b08369017e330c01e8ec6817f082c7db40a7811232f466581cb00ea032c0758c7910ce0d440448cbd1996072c03a80cb01d631e40b18cc11f8e03b466480a7199a10c4667814f0002002c7a38f6a814f00fc0c08ec70e2a002c72f8254811302fc7f280890382029c05f8fe50e2a01d405f80ed198203c4669808909aa032c0758c7909de13ac6678cd508e6070c03b80ef02ba0b642628cca817f02240e0814b0e2a02fc66280a7811213541f184eb014e33520a5c00f1ff6332405f8cc5011213541a8814b09d633520a5c2cd01d631e403a847f01de070c6608fc723a60d940038f4f0ed903be03a80cb030d02fe007817906ce3bea053c47f0f72107a044c00f1eb501d60538ccf033201d4249817319a901d60538ccf033201d465e81cb1996052c0e28cbf011201ac0e68cd51c06053203ac1d502e2334c0a580a7199e01ac03a80bf198a0b340758c79001e056c0aa835102ba076438a8e5f1dc6095412d8cc7000a16d404588a91e1a03246688ccd05d603bc66c41d981d631e403a91c700ed07560cc80a7199e075465e81cd042d075605381c189de333a0ccc1c1198e022c0a580a7199e01ac03a80bf198a0b340758c79238e01740cc8e89010a334424680c905d633640ea85b510f1075605f8cc51abe24920e0c14b00ea02fc66282cd01d631e48e3805d01063a240ccc0eb18f205c4669871903023334053818b8862333a0c0c03f23a505de0df8cc082e3029c0b7c435199d052e0538ccf0296335423a91ea8297029c66784e923d603ac63c80b1014e333c03a80bf198a11c4668814b1151029e007816f0162029c0b884d51eb505d61a8800f02ba05048ea416f81d631e403a91c7017e3314166816e8183057400784d5028603020b8c0a700ce05d423c817119a105d603a80bf198a0b348e3818682e305c46698e7300ea02fc66282cd01d631e48e38f6719b2335c17585bd198e1c1c3b68e5f0f861c5420e80071ed5029e0b88cd300ea02fc66282cd01d631e48e38cbd014e16d40ba8cd9005a214c41f847f19a23354014857102ee06046658e0307a20f7a0c0c357232e1da472f8e070e2a251c0018f6a82ef05c4669857109aa0d0c0fa817f03723aca0bac0eb18f201d405f8cc5059a471c7b340a7997a01d405f8cc5059a03ac63c91c700ba029c66c85c3090207944928e4d1cce1fd400281451b19029e65e817119a601d405f8cc5059a03ac63c8cd70b7a249476b883f107a334466a802902ea331c3838e5f0e2a3db40534175a332180401390b682e301d405f8cc5059a03ac63c91c708e605be1f18852829f01743fa8e891d8e3b6438a8e97000a01dc0a282548183055465e40bf81820bbc66c8075029e334c32a847705ce331c04182ed19960b2405f8069238e03ac63c800f02de330c1058ead199e05c466a81530b6a109c135815b197a072c0cc417181d631e402e800f039e40143fa80370f9e05d20b7c08300ba00f4151820100e61c5438e8e9b0f0e3ecc146817705fa0ea431087f4829f03041738cc705de336403a91c701d631e466b865304e2)) (q (ReplayFast.packedGroup 6 0x474c2398c9e832306dc02681b483170a1c84b4187820e40620c0c5f50f3e0e4204fc04d013d05e635886e90dbd05de30581758922339a0b9c60f0c260c920b8c6750b6105be31986de82b70e9c0eb915882a71ba418691b4829f2cb48398675112642920a6c6f50c2e0c64338414b8c6e3c920a4c39d222a0d3a087c5b10b661a3c366834e81df162485d40eb825e0d3a074c0a717a102b60eb8922814f1a7c0568e7f014e2b9435083771661029e0568e7f0d3e1a7462486a11662420462382690d361bac36f86dd12aa254c2ab83bd019201ec87180a70bd243ec6bb8a97043e0c4c14140cb874206d2060c427202902fe36181670e8620d2058c5930852175a057c4271a5502b605680b1015e18e40538bd10dd61924325869f0d4202fc4b4896718962cfc2aa8f41113a0e945df850313ae1b0c491883703a2075c3d78579148a0f1448182f9153902fe35080bf0182032c87f8b248197155444e8b92818302fc34f8bb10d3e1a841bc8b30817f187405f84991e06196205fc61d017e155434f86730d8620b4419880b0e1a17cc32c846117b902fe375869b1d4e15e41d280be815f02c4056869f0d3a1a8459e8c5718921bac2aa8f41113a0e941788bbd015e19342458579017f074449140af8d3a1a7c62485550dd6307c4b18965015e46f2058c69f0d3a00b405880a70c7218fc374863d18ae258c6248555183e0324057c4ad015d02c634f869d0d421a6c2f480b1017e311459c8c55084e09a469540bf8d3617a405f8d2d12bd02fe324864b0bd200b434f869b018202fc2aa86db188e1a5c2c4908b04d21a4c1bd91ad021a0552060c4ff21dd02fe6f886eb1f2613fc51d853d17b902c662b84ff189102b634e8641015a307a057c53b0af207ac52140ad8d3a02a629c8bec814f234c62d4089811a123c064407785a6348a03ac39d067204ac7ce40718d32457a037c61d0fed015e794852680530e0428740118afe3e5a007c329068a20b46f7400d8c3208fc474400b87363e52004c39b07c1001e23a80d108c614640c487511cca1f343928449000e024a001c003001a33140048ccb059e3afa004c00d198a09d40078351001a33140448cbd01d631e40058cc102c6000c05980750196332407982d10596002466c8cc7199e379424d85b50ba2334446c8d1d1ffd003e0068cc5011232f40758c79001633040b1800300ea032c007801119920b2c1678cc71996084c03b80290e2a398465f4011801a33140018089197a01d402b8cc7002247ea02bc057199600346628089197a03ac63c800b1982058c03a80cb001e084c0148cbf23fa3ada02bc07501e2334c0068cc5011232f40758c79001633040b18003016602bc06591fd00e21c5490087f08053063c4a88e20801b000c16c8ccb05b6336403a80b91c46334c0448cbd01d631e40058cc102c602cc05780cb001a330c01e8ebd0e361c7c3ab87d50db633542b2883103c233b2006c003059a09ec664400b800601d40768cc9059e332c1658cc705a233641668cc50166022465e8009199e002c38a84e523d9002e03a80ed1992000c1668cc523b647a2004c003059e332c1658cc705a233641668cc506c637ca001c0750172000c0048ccf00163f1c70c8475042d002e075800b00ea03cc001800902dd002e00180b1011232f403a80cb017603ac63c80f101da1e846698cc119b211d4005816319aa331436d88671995002e0048ccf01d631e423a847719aa33642e981528013022465e807501d611cc240847f19a63f1c66c802919a9000e0058cc5001a022465e8075017603ac63c800302c633041b1847a8007022465e800302ee000c0448cbd039a3354006800b198a0024053805706d601bc66780751f8e03ac63c8f1123e101be03a8fc7011232f40e68cd5038a32fc0758c7918e6054c0c8836c80af01d40018089197a071465f800d0016331400480a71992032c05d80eb18f2003c02b8cc71d8647a202bc18f03d23eb2001c00d0016331400480a71992022465e8075019603ac63c805d103a00dc001803f007a39b46668cc306a203a2004c089197a01d406580bb01d631e40078c730106020405680010012331c65f80710426063c38a8e211f821cdc309814912a20f34785400b801a022465e80eb18f2003c02b8cc300de1c6c3ab800b07820f4466081bf127220ec0cb8081021d002e0758c7900ae330c0ff8075019602ec006806f0e2a397c12a8351001602a46648ec32241002e0448cbd00ae330c0ff806f0e2a397c12a800d00ea032c0758c7900ba058c0ba8cc10fea0f44005406f80ae330c0758c79007a053a02bc089197a01d405c80eb18f2003c02b816319823f1c03787150302333405f876d1d2e1f0c0608083010a331c8df8cd0818303ac63c8075011232f40b18cc11f8e060466680cb00ba3a240608431199e3c548e940bf80ea022465e80eb18f2015c0b18cc11f8e01bc38a8181199a02fc12a8175028a03bc0c540bf81d631e400291d280df00340758c79011232f402b816319820f4403a80cb00ba31cc72f800b0fea05d40e682551dc633540fe8cc71c420ad415b86d28017020c0058cc70eba095202bc00d011232f403a80cb01d631e402b83c102961c6c1e88757198206fc49c853703c5015e0548cc9001a022465e807501d631e405f806f039a06fc66a8cc11f8e) (ReplayFast.packedGroup 6 0x19c01180170bca16f468881370682033c6b381ff0461020627f806b00ce360c03fc5c3082e42f44a9895d0083129c8a6400580d6019c03f400189b2131434e86c1106e1ebc35d848f032e13d403580670002001404082d3008201fe67085bd19c5010603f80411d8e0b641e242d380d6019c6b385bd1ad1020600280730e2e1c84247819709ea13140338023019e000c13d807f0122343417a8ec6800b13d40338023007a00e400180cf19b9000626c84c50d3a1b0441b87af105a1f743fc80810b8216f427d8001000a00f401f85a705a6136435d84f500ce016c7448ed91d2e09541a8838b1fd624f425984d289f7248427f84d90d3a1b0441587e100e61c543f284fb1d8e210c422852d0966152426f44fb89b2131434e86c1106e1ebc169c2d9059a0f12040c48f09ea030c05c806b00ce008c63a8d111172033c0d58d671aa600f40408ec7059a0b4c16d8d7b1aea36140e580d4835f1364262869d0d8220dc3d788350e8620cc386848f032e13d405c806b00ce016c00b816702d600ec0d78d5d03f639f42b785631afe360406b847523a61c5438b871f0e421f5425085e718de02441488ce1083a0abc6a941af89b2131434e86c1106a1d0c0b3816b007620dc3d7848f032e13d405c806b00ce019401380170b7a367c0fd8e7d07ba158c6c4844301ae11cc8e987170e3e1c843ea8411094206bc637809119c5123e24784ff124214dc24784ff22f62482247c48f09f6221a247c4f5091e14ec430448f817213d40f9891712421424262836900d601a403381d70a7625044a78931091e355c6ae85bd1ac1123e2628def106a1d0c1b489410d3a210c27a8023002e04cc05c81f300d601a40328145027e23841bb88bd1196177c2478c7f1a3e349420a8f568a530e0c28745278aa606da1b4c36909b3245c490850909dd0da61b487db00d201ac35785dd0af634b426c895909fe45bc49e44d980d201ac2ed861d09b2257427f897289b317a4361882d10661fe4386852686d301a403585db0c3a37bc41b87af10661c34416878d0ff21f6c3578d2d0bba15ec1b483a51e12136410f85290a4e241c1bb8ea911a114a648083771d52232226cc4c500d2019426c452780d601942f485a31fb2196226cc7a905050da6034806b0d5e34b426c87db0bb618742628def10661c3435d84f500ca40b41c5836910e621a480382f905e63f5c42543699bde20ac3f0869f09aa1aec27a806b00ca143c753853f0ad6154c22183ff0a4e24f44a283691295149e259852d09be051447345038a06252a28dc3a72266379a28cc69d0c3e0972281c539125113ee29c888089f31bac86244f790ba14f442344f58a1645c2279c87b0a7a236a06ac2b10649034e06980d5202d13be4a78539125913ae29c8cec89d30d5c7e540718c2e01c2272c61f0cb1136603580690b2219042f044d78afa178c2d144c5921a14e4485449f850a13b224dc69f0d422392175c6050c160bac891448f83b6405c06a816c822304445f4441b8c3e106c32c448d98d20a1c5c24487a01e0efa241c51b091e447a16ac4db05a902562388463093a1c9c04a444d889a28da240c617107111f625c8ba288bb11742b0447b8dd6459223cc69308ef132423b40cb83ce032a23bc4c70069117637586de889b2704225c53d17b10f4e07683d3064911266db8db50b8636ba217c6bf105a202c12e82a30be910ae34e861f2052104c450825d10661dc438680dd0cb10fe61fc86e28407080c169828e8853184c2cc82950c0d1086039830d0076000a1dac3b5144e14dc5fd41138992044a021c3431eea010a20fc08b1e9110760408eba8837117c2f94413a0163dfc84b440993d614e44f443fda05614ec51443fb8dd24622124c619049208e444943f5843e3aa2130c2950b3209821f7c6b30aa63a9a1f5c3bd22c9054619e815087cf14c4576436f89fe0dbc1d08a2e8097012c15e4249849216b21f1c52d148d092633a82490b650f7e11c90be879f155477c43cd8a62309218dc3c70f561eb43c6882f06350f2e8368a2c87872dcc2f38b6e86df0e841b743b58a6a14f452543b3874e3d421b7c4c10d961b1c2ad8af906e20dba1d4cde505790e3e1658e6a86e323b4290436f89823aac7ae901e86d71a3c345869104323f046ec85d886d317a47ed41f58b2207d2084c2d902110d9e1cd908286cb183c31a42c9805e0b221b0c39b1fcd0b061608796868b11e43c7434388e63c9a053c563014d05be374816e81631ad4058430d80723f32181c4851f490c0633e917285ff183c8c342ed80d246320e4c6eb03910b9e3088f3485c31ac42af42df873e446216ec39922950b4602f8db28593006c88e42c18fb6439a15ac6e921650abe0708d3a853307043cb429185ee189432d4289874e09aa05fc145017d09f630a91ae84ef1a5c42442738aba33a2137c3a11f4509ae1978e2e84bb3f3c35f4259822a436210bc143027e3962109c69712e108363ef917484170ef467241fd89a223120fcc0c90aba191480741f78ab2114c06441f58c823da430686131bf1042e085833e83d3129c28741e5a3860fda0f1c6411c590786176826c83bf0e9437241d9865e208a0eac2270ff21e3420485a48397198432f86ce83931abc2ab86490db9070e35187e10f4e19da0e0c2ed077d06fe097812b1c6506de77a86e08333))))) (q (q (q (ReplayFast.packedGroup 6 0x208c2df85b70b8202aa059c36922e213fc26284d91f12009a055d1110385024626284d906d245c427f8027106e1ebc04883c68127160c4114091898a1364002836922e213fc013882b105a1f7441a8743106e1ebc0098001028a01dc09183a5012214b4461409189ea136435d83ef071501de34f807702d9004e1b484d922e213fc013882d0f1a24c400988c1024602163cc88fc80ff0da426c84c522e213fc01388370f5e001400084f50046005c09b807f06ee1fbc472407f89b20da4000917109fe005c27a8023026e00e434e8115098a009c41a874302da20dc3d7882d0fba20ac0028145010a01de7c584b305b2081c26982551e460f2201cc95b06ee34da013c6c11bde1a744ad4013800a000426c84c506ee13a4472400788e61062002c00109b21aec27a84c5017201ac0348065000a24840fd81dd1b4e32740b08d1f000e36ac0098da5007e0f948b48198802713d405c81fb00d2019464e806b1b4e136435d802300aa36bc28780cf068213546d0803d23b23b940cc87170bca004c3ad8230800f13d405c81fb00d2019464e806b1b4e248426c8369087636bc6d2803f07ca001c38b87b50fe6179429a840a800f13d405c81fb00d210ec6d28065193a31dc062830d1eda33c46d181b10cc612ba002c00109b20da427a806b00d213fc0028e7d0ad6129c00381631b4e01fc6d6400780d601a40328cab196632c426d895b0bce2572002c001000a13fc2b184d906d21314035806900ca001c0e8815f03a6058c65580270a7e136c7fe895b126225741068076804f01940348001000e058c27a802302be320400b8137117232bc0be84c503b60744002848f0ac6031405c8027196215b43678039195a116422b86130a3e225a01cc06900d601946558039093a1f4c3e88e870f8e0f541a281450a5a02161bb88e081030bdc039c5e70a3100e605c806900ca009c00b845f08c632a47dd8c7a800f0004002848f0ac613641b484f5098a01a4011800700fe02040b080391b56347c6d68c7701ae22e4067856d0d9e368401e91d30e2a1c7c3dc87d5094202146d483d5028601ca042c0c5018602e40348027060211646d881730caa368a039c085211a3b1c34e85e705ee189412e40398ac6065c0628069004e15bc6e48d31034a06b46cd8cfb038a03ec01c830d19da1c54231874700e6370a040c06900ca32742b78cb080ff000400284ff0ac6131426c8369039a136c4ad89310d3a1b04416882b0fba1e5403b812311820ddc472835911f901de29685470fce3a1c7938419096e134a003c197018a01ac0348065004e36fc6558da702c215bc6978dc1034a06b40e68d9919f203ec18680070e2a36f43a3807388ae14440c4400580d601a4032800500e611cc23a8cab1b82058c2b78da680e701ac0348065195e36fc0b1847f1b5615bc6e4400589ea01ac0348e7d0ad600140b18da708fe36b2002c06b00d20194658847f19550006262806b00d2019c0008d6b00ee0774490800508fe11cc6b7856b1ad90016034806700ca000464684c500ee076c27a802303ba24840b28d09019e359401e80730e3e1f5426c800500fe35b425085e71ae101fe0348067094e35c42f3850280ef136426280050d3a1b0441b87af106a1d0c419870d00d2019c0328001191a01ac6b5848f032e13d405c805b002e355c0b381fb1cfa15bc01d85631ada35bc8e980d708e61c5438b871f0e421f5425085e718de02441488cdf083a0abc6a7400580d2019c0328001191a01ac6b5836909ea02e4002807f1aae20d40fd8e7d0e86158c6b68167128211cc01d84ea800b0da4034806700ca0004646806b1ad6131426c84f5004607740ed81d302ca248468484ff019e256c4a08d651bde1a7c259803d105614b403987e10e2a137c3f2916a8003131426c8369000201dc00281dd124213fc4ad89411bde1a7c259882b0fc2287423f84de800b01dc05580b3000a0da400084c509b201fc41a874302ce00ec03987151cbe096c7fa890480ff0da426c84f50172019c01180171bde37b44ad88ef09fe0ddc4a081fb026e23340918d0680ef001400084d909ea02e4035806700ee01fc0fd8d5d1dae356413d8d5503fe02046f78ded1d09020674a84c480ff0004002807706d2131426c84ff12b625046f7869f10561f8450e8ed7202d01de26284d906d207740ed81d31242172427f82d9059a256c3858dee800b000426284d906d201ac0338065192a01dc0ee892109fe256c4a08def0d3e12cc41b882b0e8a1f840b484df022a11fc002407789b20da427a80b900ce01940b58c8b0e8a07ec41b84ff1bde256a002c06700ca31c40358c950002123c26280c3017200940e881db03a6229c03b82d9059a0b6c6478c931922326c67581cb01aa06ea000c06b00ce01940008c950b7a3262000c4c5035e077449084ff03a6076c0e884d90d3a1b04419870d105a1fe427a806b00ce008c0b280010126001401e803f00fe34440678d6680ff13fc03385c10b7a105c03f85a71ad222b411f8958800b248427f84d9098a1a7436088330e1a123c0cb806700e61c5c390875b05a6020400282f509c611fc20b89530aa6362a271c4f500d6019c01180171a22033c09b8d6706823f8217ac0b9002e3a02049c69d0d8220ac3f0852d1262105c2a184e281030244049852f01010b4e26c84f500d6) (q (ReplayFast.packedGroup 6 0x2b9c0b189ce89c7047434f8def106e1ebc2ef83c7158513662858476898b14c462344c38a62274a25bc53b206d12861bc84a118a200b41bc8bcb08ee434c35984b6894312842f38c4f08ee130c62f86bb0a5e300a261c5e717921acc01684b78aa63a9c1d283bd091e37bc0e88f88894311dc016837703920f3c0e7850b091e419424184a10a5a029a250c49b0a5a2bb224dc0250a5a2df2247c1af2299120e29c89b688f314e45cb444f8aa21484727844f08a6409223bd0e921b9044e0c6811288eb192c32480c882771aec29a8c0280db37bc41a87430d3e43ac134802d03ba405c179828300da01e40b58231027646b2239c269214d11b6618853b1499061e0c3907088c71074179865c88bf38c4568441f88aa181220ec6f703da0022037c6e90c66183c037816e82870e9c0a14419850e435205cc5170bed01be05c806e8817377c36f41a38336068c49143fb850e17da1efc305062603221dcc3b923920a421eece4322c50f3e1de847a87930e9c0ee8d0b04d50b56892908e839b073407b82d4876f1bb41db914f04b50ede19186ed0362096c87a42df863a0b7a1c6c1f101910006000841e86d3000423c4355800211da124c00104910d2600083de83ef00040fb41f9800207e21a2c0011dd905c60008170829300040a44089800202220c3c001030d0cd60008f928617000471941bf800206fa0a5c00102950c260008e72860f00048c740b5800202d2180c0011d950bfe000911a85eb000433a42df80020c2a16dc0011b8d0b4e0008faa8577000489442af80020c1a148c00122a10976000915a84b700047c6414f8002053a12ac00105bd094e00090f284630004889421b800223d210ac00121d908360008e34840f0004449420580023ef20fac0011dd1077e0008308839f00047c341cb800239da0e1c0011ef906c60008e248193000406441af800237c201ac001006906b630b82c08333165c26141818aa61404884852482fb000435990f282e70f3c7a041678d320e7c7d341658c66154c03b80851d5e1acc7d682fe82c7075c08d856882c3060c7554143850e06020a0c1930a4904fe1be81b6824b12c433d81250a0104f626681d8826318740ef410980021abc0e48dc681af37a463780d58932250a067c29f1bb20ba436f40718dd201c2062c3a71225030e134862e81730ba410d8091213101be799806f05fd02ce000860f0c661ba4333806910a213c43028f2b0d0e05ba055c0010d5e1bac80981c91d4e187417890111f2502768d0862f012738040fa40918d12447c2418f38811f000423b8937006902162a9868d0d0e14842fe807680ff000477e40778aa63ed2037c5970cd901ae142806e80d3183c1fd40678c8222aa032c6130d9d010e26d8042807300040979116804f1bcc23640238202055200bc21502a9000600b83870001005e000801709ea008c013837f026d009e00080390736009c18880b9002e424c000803903da45c201cc03922f213fc490403d8bd243ea01cc4f509ee00e40008379093600f42798065111a4554460406580ca21dc007888680cb455429d88bc8073005c01184f5007a04c405c802700020c4404e88751162226446a811b0006023c496402789ea13bc000837900ca01a4141803d007201dc37b857509fe126c360882b0f2a019c45e893110c2238419491551c5e009c443406789fe126c01c8017007a008c09b821f000202e4035839b227e39a415d85730cfe019a035c6c1105a1e34465853b069221da033c4ff09361b0441687f90072129c000803d043e01ac034839b0ae61a0434b85dd00ce38e446488cd0f663ea203bc21f00020de44908533117a38e4470406791b623ac81188ee807300f401c405b8dea3e8201ec37f000100e6277800100720de445986a10d8220ac3f08385109e22f48b780010dee1a8427f88bd118212cc29d814510ee418426f4039807200041bc88e1000214cc29d852d124221ec47381ed229900e6277806900ca3a92013c3a5001100960918e3e802705040e78ff0800f060c1d940058c3e42f2000c00109ea349a000d17109fe0da4012895b000a123c26c84c5004e20b43c680130002057c498852d00720ddc472825306aa0d5c09e869d02c6074c0ed88370f5e1e6c0cb84f5018601ac032802311fa0efc6f38393190632dc1e28189019e170c2e085bd0e961d3c65388231d0e1e1c2a084b7000e364a01cc08511810096000801302be13640a28039004a461447c40398002051401e8539007100f626c84b306d245c427f8027105a1f74000801302be134c1ff816309ea01ac0328023002e04dc6428c870ad6110a01cc37711b5009647083771179004e1b484d922e213fc01388350e8620b43c680010026051401288e106ee22f401c811f02da00f41a44039800a13141b484d922e213fc01388370f5e00940008013028a23841bb88bd078e20b43c6820502121da43d1876507920b344218941027e050c34f805b0dfa12ec2c1882306560eda012c001002604fc0a284d90d3e01fc1b484c522e213fc01388370f5e20d43a1882d0fba20ac247800500d6019402d84b300ee0584091812101221a641cf80390166081c084876500ce02ac37e841519420f743678093018601ac0328025064e0e341a78cb5053e184c7ef40ab86ee2102033c1090eca0cd4035806700ca) (ReplayFast.packedGroup 6 0x1563508054818311e45d340798a722c6202ac329068d007e359801f0d2e00b402a858b0c223ca4173919f20e6091403c8031067a1a4c1b4810d228a388402940798c22162c34b82ea80ab0ddc02a82e10d66007c34b802d01821bac0798079043e08fc122823706f206cc1d283bd035e09945c983ed105a20dc3c687af078a0f1c0e885790aae1b6c22d827106be432422383c320ce3aa41838dc4888f0f6429c82f906590dee1ec89ca84cb154c03b83551ef614820d9c6b305c20dec06086eb1d4e154c00f80f300aa102c1328373005a01e41228447017608fc2b78e69036611321b9ca7d014b44e41b9407981820dec00f837900f2029473c802d0dd60ef40d78550814b0b8402a801f018203cc03c8379005a0ef40d780a5095e10fc19044af874a0bcc1e9914d095d029602a801f018201e41708379005a1bac1de81af074a1acc2d8837117260fb441b87af078a0f1c17981d1064215e403d80a486e31a342a9837100ed040629c852f151101e600f80c101e61bac02a86b30816099436f82e5050601e405d8ea70aa600b42b7843f0b6216cc73c81010d9a39a40dd844d9382419c2f3844c8aa310fc19083130192155c2bc81f30a870e8410944af97260f143d6882f07db37bc1f686c0888f1a5c7e181010209012e025832087db1a742a840c185c20302192c37b0a1d0bfe86b8a9a85a702848ce40f38dd61acc016851711ee150c06440a58aae0322036cdb91e8a1b7202ac377003e1acc1348d2b086200b4170805506f60de400f800d21021924375864b035e16243598697002e09a484591ad0db60cd41d280c900f642bc10f8245046e09ec052836901e607445c989c11bd6414202ac01f00aa08dc122802d0b121acc34b908b00d9015600f90810c961acc1348d2b001a00b416985890d2e23a485786cd07da10cc1bc80ef05fe0a0c1bd82b9064a03b402a81bb143d014e3fb8f1b0c8a115a027c04f00a606ea183cad1060e179c567844715dd0b8627f82e10ab212bc0b6432186c60a0a170c01f005a1ba41708517019209f6190827c8ab321c400f454d8d660dcc132840a8a973d844768af88a870d14256c4ad1f41145e1de863f218113de0c191aa89eb14e460444f1939613be29c89bc895f179c24dc4f109dd05b60b683f18a6642e2183cad315a2111c57842eb89060c1c1f882ea8907091411b803487b314b446b4055820e01521a4c61906910406347868705ea04041b9431b8176031c257417d873e3e6a0b1c3d90af104761648bd080db0da45e8401f805a01b40b1837909ea1acc47b854b07ce129c28583450cd6096c28b801f02fa154c27b869d06ee419482a849b0905007e03d84a70d661bcc00f80f303a215bc37083a50a860ddc08e831b13e9145e27a816300da152c016850b0a2e05f42a983770bca153429c90668aa3304c2968c488a9b17945f08bd513720c04567454b89fe13d2051c4b70a8d007e4478ef70146029422190e3003e36e22a3d0391461150e5098ba68a8314e44dc4519975214e45cc45178bca058c27d81630bca140e29d8539144513ee42a8a3289ef30c429c8bfe89eb13d486e84f502c6179427744f5a1d2058c2f284f089e72b3c29c8ade89e314cc8db44ef97ee14e461444eb9e8a110a274c01b1cd1138e0c88e6922c5136636691468957129425580c88943108c265836c89270ef4064448f820a0d3a240c52d0a662dea239d04720a1058e0b1806c87cf0c5424042cfa38225fa0fac4250bb5058e134802d0c7222d43cb83bd0bb6124c87180c88277437c4e140c186f645f2036c06d09fe058c06085e50bd231ac35d85351809030603684ff06ee058c2f481f502c617a4036837b018218742398591027605b6616853517b104ee0b185e900da05b409d8123059e14cc5c442cf8f3214b43c8853301d2200c6368af71ec104ee2f4813a82db17a4250813b8a66276a036c6bb00da058c2f485e51876046e29c8c0280db01b409d81630bd20ddc1f3406d86f201b40b1811b0a1617a426c89d08237058c036813b0bd2142c469848f0a7637bc4e58835106e046c0eb87430f5e177c80b83c702da08a411382cf119d04ee03681630276142c2f489d106ee2ba426cc8d3182e128609186c10bbe38f441685a10cf6356a09dc1630bd2128409d84d906ee27da26cc5e913060c0451b413b8276058c1bb85e9098b2b8c261c53915a504ee036813b02c5123e4d78bad060312cc091869f1bde20b43ee830082771a7c2f4802d1bde20b4415878d098607241e781cf005a0f3c2478b73184612e409d44c39bde20b43ee878d10561a7c2f484b302760c0409189a686030c042ef44a18a1601b209dcea90b3e45b2036c1630bca17a4036813b18d50f9e29d8ae286031684269406d86f60de403641f5a12a2bd2036c1630bd20ddc0fa89cb185a305c5718bad1bde20b441b8b730f1a1ebc7548e37043e0e9403641f583ea14cc57a41f58a6631345c489db0d3e00920f7c1ef0601058e0b184ff08ed058e0b184a1149e14ec61a41638bce058c2508a4d0d7614f4601416386f2136423b84a102c607d42628a3c83eb136423b84a102c607d4261837707cd130e34f84c322ae14c45be41f5948214bc510416384d20f3c0e486b7005a01dc2a9848f1d4e07440fa8301074a01ec1418377043e138c51e8bb316ee))) (q (q (ReplayFast.packedGroup 6 0x1bac35782a50aa622ac753864b077d04de29c905514a6264456381450966137c29f910b029e04dc3668be91562060c19791a88603142c11280110bce13cc1808c3909fe271c19489250d4238e44ab86c1008a20b441587950dfe304c08b81451c5e0d740ff82d904ae1d9437e85850976208a180c53900aa26e2112c191048600b42db839f069e04ac7b28171040e0ffc08a837f0702089413180af041b00b40b8840d0d2e140c106833509950896008811d09fe1a84360882b0f2a20b43ee85e7044a304c5d489c705120f0a112c53909a612cc5f04191805a16dc12183810d2e00442f384fb0b12168c47486cd069e04cc357810480230044112411f860e2cba008c50b044a06442d0811d003e004461a85e51876047c35a842706022b8208fc011023a064461a85e5187e15fc4e581df129225344698c17028a13bc57183291bde255c7cb8e391fe220ac08f81170976088c3ca86fd06ba1d9416c825689df04740088c170322272c0ef8def10561e54261c37f0b722eb2008c011032204742d0801f0d7614b429c8c0317e21ad421383018a9e15b2008c191023a007c2778301133627944ef89d10022265a180c4ef023a0644261801f155e2d1c1808b36898713bc08e84c2866b154c0e486eb2026192c19a44f192f23e044bb44ef823a06441bf851d09e213ba28ec11d003e0c1a278c11d0d7637b441587950a722f945ce82891c29046e08e86bb0235064608e819102d9089608e816c844314cc1a3419189fe16740c885b50bd6201400685ad003e047446984f1165e30fc4e5894d1292305c5718a931c7241d41108225022e1be42c284bb1f2d13c62d684f0832313fc00f811d11a616b40c886c110561e5427885ba832316b42d0801f0dee0642261c05509850a960f6839b0b121a5c35781c908f61dbc44d857901920c741f086db1d3a17642188271215d06460f6839b0d2e084c0c882a519fa04dc28e8237067d06461cd81ed0036091420781910b620dc472142a58736084c34b876f03da16f428e8137005e040c44b80bb063a01ec152451d83da0e6c89f8be91cd2039477b80e3017615e414183e10db209b428e8e408b7b0e6c10986970ede07b42d5913b15d639a40728ef7017a15e422186d9219116b62d0802d0b6e3d94121839f069e04ac0b883ff022a0dfc27f801f023a234c360882d10561f743ca85ad0b772cbc4e58bad182e16e61448b728b6f1a3c19b8339040e430a278c11d003e130c183811d00aa13c22d6c4d30a7212cc5f245a998a2179462945a793c6277a125c03108b103be12580ee886f10dc239459f8a7a11b6236859e886f10dc2d085e709f510de21b8a1f003e154428583290d42255c71c86c1043e20ac3ca85a70b5225fc85784ff086228ac0a2835d049e1abc69545a9824614e44be45a78d4214ec8aa82ce8b4b192c2ec45a3848a03ba2d0c11d05d513f619783948273156c27e81388b3f29442f28a4e8a8f27041e5853d0a622f3a281c43b215d12de00f8b470bca2d221f6c3ed209a28d21f6c53b0a7a2f5a1e5c9c107950bae17583ec88f7128c254829108f606ba236c5e70bd211b2252cf411f0a39fa21bc11d076f0edc2a385e907d90ede17585e9096d077e00f8b2f0bd22ca20e2c70706b607140ce80fb23161d9208ec11d076e0e8430b831503be02ec04c82c7058608cc14f41df823a0c5430b81df0dd219c20efc11d094a077a03ec07d1bca0afa1dbc11d07ce287a0efc6e90c2e00b40ef825b0cd10ad6252863d0cd509ce2c08d8e823b09cc30a82b5005a04741a28838823b09cc30a811d143d05e612d817884e709cc2818437094e13fc0d883b68abf416c83243b7803e13dc1db86c1105a1e6c257855f0a720cb458c8b9703663002257cb6d0a722d721dbc01f0bca12bc29c859e836300b41cd8e4f076e155c0d8866a8b3f2dbc61c8b2b175206cc547459997a215a62ad81b68a07028c13985028ac3157c5b645038bca13ee28184fa8abf2ca46198a8d1a6a2e9a1dbc6db076d13de34e84f6823b00b40a780310239112e220866a886f09cc24d85e508ed09ce00f86390f2e09cc253844b1f7e19aa139c02d17a21abc139801f0ae2157c31c8561068a0a643358569084610dc1648283043e085471c85828017185434b800a8b072b6c5654577960a14e45834573961a14e45854571a16243c22b6c4c1221641f22b5c6bb071502c605891cf00720d3a2b4c02d0bb619ac13384aa8abf157c00f8565143d0b86507853b0a722832132c26505c1157e1bf85692156087c2af45618c7215843cb4569803e15442b49051003e15442b58a31207a27aa2b5c01f0aa214f4196903d17a515a6350853b0a720cb45108a250b5227ba2b2c63b0f2d1586016831f077612ac335455f803e15442af85611c7227c22b0c53d1c722b122afc53b0a7238e44f745518aa21566588853d13f5154629d853913f102be35a80ae89ef1a7c3508b34895f301c58d847994fe2e640d98b5e86e31a1c1b8445b965614e458d444d9c7e1b0408a882d036a1e6c27b444b805a1abc47b86390f2e22d41dd81b1038619aa223ca9303662dca1f6c44b146d0d7e2938e42868f31b45e38b45154e06cc5c443078a722c7a175c53b0a72289a170cb270a6e27ea132c53b20850046259801083670a1c49a410d80f22ca2079c6eb02e5) (ReplayFast.packedGroup 6 0x7fc13c8299174e12cc0ec8b5285331af441987ff0b02187c2e380610e1a139403980dd0826071441587951bee10ac54183b104d509e65d68539173908b62c081bf0826187c03984e5040210bc06e82fd0f0208b20ffc581002226ac4d789ad096607fa133d17d0ad6099c30a82e102fb1a640be4267a2fa129c12b8519048e051458780110d7a20cc3ff81c5018200445878fdb1bee012435e88350e8605642b18d8908d22e3c67684d102d1095e5d085391721091e4d58539135101d612380750491085e30f889508c21962088c111155107fe0ec842a83af051405f816903a6076c76341c58b02189c20b85c4837f1604314917e830f1af441a874310561f840a280bf09c205a40ed83e500b905de54c8d3516f1055e4ee8c4f05122e2a056c1d7015a0d5c0b5413399e60cd208dc2e307a5046601882c880bf017c10b40fd81fa1a9a08bc1770c0d017602e8fb882273b5415d41118a362e32083c15705a9041602c856a81631bac08140598702016204fc2c7058a0c1414f405986fe01641bb84ff022e2f4202cc6bb0a1e0714058823b073a01641a786bb0a1e0ddc008809f020a1aec28786af023a0462082c6af0d3204ac0df81870d26177421184ca813f02c411d839d00b20d3c0ff86991f8209d413c887d009a0414099809f020e0db42214105816208ec1ce8059069e1aec28781110d5e07fc1bb8699002204ac0df81870d26128408d86c3106620ac3868795020a0f641bd8b2f0986305a02cc6bb0a1e02c435781ff06ee1a64008833706720dac1a581131e62108c21c811d06ea0ddc11d803500b2026c08c411386960ce435d850f039202c43578377073a0044133827510fa021c0898119042b1a447ae850082271bac1af811283ff1abc058823b073a003434c81ff069e0fcc33741ff8d5e02c400688910d76143c1bb811d1c860724218839d0d3200441b5834b239e3cc4325827510fa021c0898119972604642a84113839e06d2088c617125e0b02058c38106fe02c2077d14906e902de2aa81b6816302c435780b7038a1624861840d0b46090c47486cd0d3216dc24780ee816f02c42c490c3081a090c47486cd06ee16d4008811117a23fcc2db80b681630ddc1c0837f016103ae865853916322f7c0a289b6816302c42b280b10d7607fc28740b7873e044c34684c9042a03ac0774021816e07ec01041ff8c720a6421385da81630ddc05841c78afe3f6c266878882b701240ff40b182b602c410681df0a5a061c0e3420d868e14cc0efcbad165e111c61f41c798ca2f045a08b8103662a7a089c39f1fe61a643498593037e0d3c16a811304290716679837482b71bb41cb41398d7a040e41b87af10661c3417c91a3217902c61bb837f0702040c1cf8699016204e48be40b9865e34d4143839501722e8a0a7c2ff029e31641438480829f41ec1438b690a562daa058c427022e13fc05890a120dd02c6357859500221a8435e882d10661e6c405870d05fe02c42998c590a5a120469a8bb881630e7c7f9801120f6417c0a7821f0162187487240b1873e02c20a7c6a1002237dc83d410386fe040a09cc61b0edd045e3578427098204e2081c1170a161abc081413788fa2e8208ec6eb0a4d046e8e58442820700442a883ed05c21a8435f882d106620ac3cd870d0f2a046c30e90bd09fe040c89a411b80ee04661e589b302b6281208bc5b5002204461328a2f1422281c3508511074e0cbc35f9159105a20ac3cd87951bce0ecc0e2835881df00d410a80ee820b1a343448499086a40c432c410383660ecc1d3901d033a27b4135897a81df098c10e872f0bb102be0f6913f0206458a03cc693020a0442008c1190a1600442f38117003e116c00f8119015e045c27f80790a722aac4cc8b13024646145824079822e01e408c801f015e10dc0168b110a5e053c59240af803e045c00885e708b600b400f811700f2046407782430b6e02bc47485510d9a0d3c095820c8233007c08b857080f3007c00885e9022e047403c81de822f046c21b8197026e00442f4811721a21a84296853315e625b44b78c691c72255c3608045099e04644168f970f36161c2c287030df239943ac822f170a12348d58f19038e062208bc50b023604dc35080110bce17a4360882b054a24fc56e89c5127630cc1948e3912ae011408b81ff09fe30420ffc795028a38bc1ae81ff05b2095c3b286fd0b0a12ec3c442a5802217a409b8539136e14e400881370bd20154566411b823604dc00885e921a217a4112c5390a662fd208dc11b0a16004409b86a10bd20dfc360882b0f2a08945d389c509fe30441448b6c844b17a41bf801f20b6061e37586af0a4d046e09b80110bce17a4618811b026f061c15281370b06003450f85a30d421b044ab8e39105a045410f879b11d21b345f48183044a14cc29c8bf914f646ac5ad4225844a0c0685a8c2a844b089429a832d23562d52112ca8b23562daa0c8c5330a7226d20c3c2a5001a162401682430b6e430c474840d0d9a0d3c0c8803904c60874112829a815f16dc12188e90d9a0d3c2d185890d2e02bc1318186854b00442f3849b026f142c09b42258d5e169209bc225060204dc71c821f11d21b1400f8437005a1aec152838a826f007c1128437060213fc2d1800d0d4200b456886c1105a20ac3cd87e1026e2b142978ad9029f)) (q (ReplayFast.packedGroup 6 0x1c242898515220617dc1d982d70519005600a90e9007713fc61340158d421af44158795105a202c3c687f909aa15fc7c0889f1a32005427f8582802b012435083291c62088c7cb86ff01f20052009c03b00262c7201dc0130076018c60a403b802615ac008805909ee1af4415879500ba020401d801109ee018435e40818a722e6a02ec9c900ba2eaa031c53917c5018641587950512017e29c8b6080bb0a245b8403b8a7226ea009c03b0026154201dc03b00ba04142b580590026017c00884f70d7a20cc3868539163e297c0028b1a80bf15ac01d805d020a004402c801300ea13dc35e88330e1a1ffc416834100c212cc299853911ba2c7c45b8b191636020420984e510463f6c2018407038a082467684d1133220dc3d788350e86387c02f816880c313dc35e88330e1a1ffc41680d9166500ee00985510026017401d80130ad6016402e806309660e7c00884f70d7a20b42998539116e2c6458b852d104637dc2538b15064e087c08e834f229a154c8b3405d820a15ac02c80130ab22cac2c0801109ee1af4419870d105a202c02e8b2f000a298403a8b291622106c7ed405d89ee0e7c00886bd105a202c588805d14c215c4379827716523f6c23283fb160d01761f38535164d00ee29c8b128027004c0828ded10661c34416880b0ff200442b58059007601740568011020a37b441687f9101620cc38680130ad6016401d805d0f36018403a81770a722f840028a7680c30d046f688330e1a1ffc41686a10022018406cc80b1bee15fc7ed8539080e2f945f080050826187c44a82010b8a0f5405fc22b0ec21f0202ecc1718261604002841300e62a1c14282f31d1a2f3430c841b113e304201dc56b020a004c01d805d015b14ec29c8a1a80bb0174031c615048608b4896840f0d1a03bc12a405d80260174030c53917bd017600886a11bda14e44158b57065e071a01dcb67036624d424f8a86802704146f688330e1a20b440587f9002215ac02c80130076017403084b31bda20b43ee801100c6090c05683270b6e244443740ad873e12cc1a78f65022a04ac269853907fe217c0b840638a820d046f6882d0d4200442c0891103b20ccc19889a31bda20cc386882d10161a840088df71fb63e0429c8403080e018c4d380051309018e150822b10b63d3202ec9c713961604002841300e6262414282f31d1a26c430c841b113e271201dc03b00ba018629c853b12f901766f6882d0d420184437806300ba2772031c4b30afe07644d2406189661a846f6882d0b02076429c899c8077271c16788630076017630a82430b6e07fa01dc0110d4237b441987ff038a06fc2c0882d138a00ec0ec899e807f054c2558670807700443508fdb1bee01246f688370f5e20ac3ca882d0f3619ec25d899f074e0ecc80e893505160f141ad80d905a1004e2b58059020a37b44158795051202b429d80131412004c01d8105015a14ec6f6882b0f2a0a2400880611415004e01d81051bda20ac3f08145015a2874259856b00b200441cf805d124a018c12184f500260c9c1998331069e045401f40638022041402c892500c637b4415879502ad017601d80ad096615ac082801100c2244402e832706660cc4121834f022a00fc29c892a807f12cc0a28ded106a1d0c41687dd0d42134c0b4803f030d004e35081451bda20ac3f084df08fe1e54419870d105a38bc411835d00260eac2c285871a42229c17d865a80c712cc6f6882d0d4215fc7ed8407104613441998331030d01763508145020a37b441587e10966137c50e847f00c620cc3ff882d101600440df8061122210542788333066201740e981db03ba1ccc3f5852d0a9101760a28ded106a1d0c35080bf02d6048402e403b8d4205146f6882b0fc202b425984df0a7e287423f88350e86004401d40d38a72280201dc64f0d76143c0f486f3007502b60828ded10561e54144856b00b200440568b7300c22dba02ec0d300b902b635d8011020a15ac6f6882b0f2a0a2402c88370f5e20cc3ff882d0d42143c0f486f3015a18546518f551f4215ec343861d05e605f406d882306a613ea06dc4b9023a2da2056c6f30c9e05146f688350e8620ac3f086a1002202b427084df08fe14fc01dc563028a15e40e880bf02d6056401d8d891bea036a056c3411bda20ac3ca882d10161a84008867b097a1bfc0eb80a31bee3f6c7c0815b0d4205146f6882b0f2a19ec1ae825110661ffc0e28e2f07560eb437f84bb097a20d43a1882d101637dc7ed8f810252012405680d31cb1075e6f6882b0f2a19ec35086ff097a0a241a0882d101600440cb8b6d1bee3f6c7c0815b02531a840a28ded10561e5433d835d04a220cc3ff81c51c5e0eac37f84bb097a20d43a1882d101637dc7ed8f810092075c3818735025101860a28ded10561e5414488350e8620cc38687ff0d4216040df81c5000a104c30f807309ca171c17d806104a2365414681d30ee602fc0b587190076474a116c6151bfd0416082857283ff3d9412a4105820a2c3c00886bd10661c343ff882d1016099c8be856303fe2e845da8bb70b02187c44a807309ca171423883d501ba3a1c3e98539093907fe2b58267161e00440ff8519048e1604121859d06822c3c35e88330e1a1ffc0a282790c3e01cc11685c705e635a41278f21050610fc08741ff8a32004435e882d0b02) (ReplayFast.packedGroup 6 0x80a0cec2e105d60edc2a886c3105a1e6c0ce80d381a6280c29e8b5481a714ec069419d8d4240741d383b32146067420440ff8afa0762024c16d08ee0ddc2b886a10d8220dc3d7882b0f2a0dfc00385ed0702020402480ff126a0e9c1ac90a3101d03fe0e98535010714e45b540498d421b0441b87af10561e54416879b06fe0ddc00385ed0afa23147518049038a146c49a83b3065e07641ac82030106080407f86ff07d2383a0e2c38103a614d40e241d394ca2d6c766899c838f11a446241c5880a2daa0dfcc3d0a72302a0d9cbaf0a722e7a0c3c6131d1903d61ce80f482ef15d416941718bd2237a0a2cc41028a2dd20b5c631004d05a68d88c4282c3178c4f3415d800e0ff20adc4250b223f220acc9bf0a7227320abc60f0ce1053e233846b1a7d043e2d8810f0b1e163401c408d8c0e1824046807e828f07c412d4145850e2a5209bc1370a760f8a09bc3cd147104b6172864c8253410435f4121a0a627aa088c98b0a5e261a082d055184103f6359855300ee05042488459030202b6018818e80bf29a42968a6680bb1acc03b4059a202306a022c2ef0dbd001e02e8006804327fc2988b3880273aa4584400d843e35da003c571008a017c00686a10026004401086bf105a1e6c1f681e7025a0e7c02c8007036901160068ad1002201142ce802100b21a8435f882d0f1a40cc41b87af0f36146c0904045815a0112065caa50a662a42022c01302ba0034065810515a2004425f86a10d7e20dc3d7882d0f36044435080110d7e20b43cd882b0f2a0ca471d84bf008a1bfc87d8223115e29b41d383b31bce0d64835835b1a1e0b2c147880f0ee615f407e916c82431a8435f88370f5e20b43cd84bf065238ec02283a71bce0e3c1e240cb819600341f640cb801a04a4009805f020a1a8400886bf105a1e3409080cb0f36060c1d98b608253041435080110d7e20b4009805f001a1e3409080cb0d42004435f882d0f36060c1d9800d0a722dc2090c115025a117a02fc121001a017c29c8121801a0c02082c00d004102de04580870589006630b808b010e0064161407d8d6215a2006c0130702003201dc10314a9003602e8a1f032e048401d859d0d4202dc00886bf00260574006858302da12fc10f807d093623a435786c50206041429981278a7229ea03ec6a10d7e20b43c68e3110661c344158581000a40fc2678104801b0e8401d861902421aec006823f00fa0bcc24d807302d904860908a1e820b041453341218b0600ec05b8011097e087c85586a10d7e20b43c68e31032e1674415801302ba126c2c0903f099e04145b5811d8a6a2d52082c4bf0d421afc416878d1c620114194882b0f2a1e6c0d983a7076624d41ad80fb040208bc3af8126807700ec02ec50b002500ee02e89f300ba02dc008801302ba292451f803a80bb11dc0cb80b70022004c0ae858300771a846fb8fdb00921afc416880b1f0215fc41587950f361e341948e3104463e5c01d86ff00ba12ec25e8f0e81df0eb40a3835a81b712d409b40bf8aa6404a05cc3a10c321dba05bc0130a160202056c381002502068958ba50a722e5203ac4451e8500562a980aa8027004c0798571002600540798063860214e402fc53317f1016602f8b7080432e6c29c8baa802b00540408012802b004400980150042018c2b5805900ea1a8435e88330e1a20b43cd80f3041a02b429c8533016e06cc1d9816105fd02de0828478815b036c0ef8f43082611147b0814e80c7004435080210d7a20b400a80130ad6016403a86b100c61bac05b406390160184110853314e62f140c58b5080c329c45d68ba903162d32010c0150c2a15ac121912d0d1e05f401081fe802b02e40568015002602fc03080110a6603cc4ec8063170901865e5806100b22f247a184450a5a3d845dd40bf817202b400a8013017e37b4419870d105a00443508fdb0afe03bc02c84ff0a660d1c26681d9170e04160028a6a81df37b441680110d423f6c01d857f0a66133427f81d9156d02fe05c80ad002a1a8400980bf00b214cc2bf801121c213fc1a38bc514e6187c21740bf8d42004435e8533105a1e3427f80be815b004c3748173015903662998b94817f2b0481a8a728173004c27f80b9044a005205cc013002a00442b580591bda1a8401d8fdb1bee15fc419836f0542036405c84ff093502e66f688330e1a1ffc35084d5017213fc1f840b98092187c20984e50b8a080405f8342807737b441586a10075018600886a10d7a20b43c689ad21b62b0a01dc329038d005601d8ded105a1e6c2b08013002a016401d80610d4237b441688330e1a1e6c06d80111bee3f6c02484ff015a02e40ef40db951e34d45b740b9800a3d0c2728a8b0a561eda056c6b10dd21662030cba700221a8435e882d10161e6c5388b4d050e17dc03080b8810313fc50f403b8022005402c80ad002602044e2803b124e0e9c5b640819bda20cc38680590d42004c0088df71fb6012404084ff17a2418c0b685111e861edc2724081810220ca06cc3150c2e1ba483c87fa815b1a845d38ba90afe1af441688330ff2202c386889f171e020420d8bac810308ec1ce831509da185c3fd8de50c3a112c141406383660e9c4938aa280bb40d402e4061888a3d8200ac011002a004a02ec0491f0215fc35083291c62088c7cb86ff07d203e438287030eee)))) (q (q (q (ReplayFast.packedGroup 6 0x52401480b91e52016c03c90af000e002c0394079829200a405c8f2900b6001c0058119030a081c03c80738d421afc41688330f1a202c3868583206605b4031849b00e6104c0ad82a301b101e603c86af04c603d42ca80c908660c74141415b80e6104c10b815a82fb141c026414b97a202e602d86970172016c0a486a10d7a20b43c68f29000e052c0be818103da0e6c3508385033e38c422681ab0a5e06620d5cb69024626820cfc19d0a5e14b453a419d820229e20c0cf2902962fba0bec02920ba052e02d8f29000e06840f686f701d6052435086bd10661c344168029229a12640be81150296005432c861d00ee1a242808183194a20cc386882d0f362b442728ab914b213f20a5c79b0f1a38c40a5417d86e207b48a6913f220a16c20a5ca5b15a22aec19782870722052c1d2818301fe0602075c05b02fa0e6c07541998a5a2d520c4c6190b1e0bd404d82dc830f0a4c15f417d8c2a1a5c7cd41778c661fda03ac3a51e31016e07580752152185489b831f02a6016c21e884c80eb287c1758f2901d60fb42a3855300a213ec03a814082d700a4239415b854629ea0accbd90a76289a0a5cf83072a0cbc55741499e520042097c60f02d504ae3fb8f71052e031c673410f85ea0da204bc0970539042630a883881ff122c24486e281eb19240fa40f38c8e191406440d98a6a4642026c6b11ec2156c026409d8432033a03cc6ed0776459202bc6a1065e1c42028ccf308f60142018c031000d01462a9914d03e20422024c42302b500e6173801080530e0c1bb837f005203cc07f4029870600a2018c641234e13e414983be805303fc024839f00620ddc357837f0dd600a419c834b01e900a61bf802900620ddc024839f0dd6014411d8039069e0724357812b06be06047e8405186fe00c41bb85650dd601241cf86990ede1abc06a861b048642bc02b833906960d7c028405780920dfc01883770aca0e7c34c876f01aa186c12190af0b121abc1a78f6500f2015c06c403980621abc30986411106469c04e8f6923ea114c22a803881eb045c1af81b4811f124436e407f8c1618143238fde809b40842b64031870600a45ed837700623d041bf8e9880630ddc1c0838300520dfc0878031069a0134047839f06ee0dfc34c876f0c2601fc67980f5229a128c220818103560f7c1d48282811f0e0c014808f17b5043e0ac81b3185e14d40a540ff80522f6a047c04d006204ac097834b069a0e7c1bb838107060dfc34c86eb0ede01fc02b80f5229a05dc1af81e919e6154c3b7861b011e06bc12f80fe81eb154c37581a5029206da02bccf30aa61bac1bf810f00ae10ec8a64057834a06dc3448056806300a41c18bdb009a0e7c018823b069e0ddc1c1802906fe03d47e84031870214a4018804d073e0ddc1bf817d01ea0d3a0bec04d0062154c8858699073e1dbc0cf8381070608d4121824104f6023c30d81cb03d219aa07ac55322161a4434580f480630e0c0148bf3009a0e7c1bf817d0486090413f8be91c8600c420886eb030e06ec3b184eb0af1061e37585750ade110c2168db9018e0fe20bec04d073e0ddc375837f069e1a2c19c8e43022e06d20b9c1af0af1011613681e10089059e125818e82972ff45b28b2107922f9a0a4c6890a01045e2b781b6821b0efc20540ff8d124524343876f0aa6148404785fb043903d6375835f0a01025e14b8e21018e191c22e86e480ff0e0c0148fd080e3181c304859708ad01361c1804980520ff201cc03904ea03d201cc64108521644357869900720d2c0268368807319048d38149012e0bb2014c04900e203fc024837f06ee001c309891f04761a64014810d069604bc095819900fe00e480f82951a0a09d40c3410d805203fc02483770d320dfc0038613073a1dbc48f823b069e1a3c19c810d05020c1418981f70c26443c15881170c1638041818442821b012411d839d069e1a3c1bb837f000e184c48f82c7030e026404d829302920434064402980920ddc34c837f000e184c1ce876f0d7600a2086c4510c8a181207fca1f00920dfc1bb80070c260e7434c876e80930ddc024824306fe03ae794800681b30fcc391408d89220502045c14b0c0d00d6046808b00fe107c01a40a9a0ce14b4054406180c22eaa06bc3ef0aa601741de8f7b0281035635786410b2217642c886410d5e37e430381c12111030606c8b8e80930dfc1bb80490182001c3748167143d01be374863300de1b72060c37f06ee001c024860f02ca05f42a3404986ee0dfc1c0804901aa12bc375817301d60434060832f074e3fc206ac19d01fe15dc35089090d8220cc41b870d0f5e03545a58539169903562f486eb01ae2d54533852f1bd231bc06a8b6881af1bac296853914ca035c5ac40d58aa6035207fc6eb000e06245c985730aa605cc0339091105a20cc415870d0f2a09e435085e904ae03fc5c789ab175209ac46283a508d2458437140ff8a7212cc07f8b9883131bac00385ed0312234c360817310561e540de8539165e305c14489ca837b2c7c4de828917c906260cb85e90d8620b4419882b106e1e6c38687950f5e06f40c488e300b2298458880151bd2071c59541898d420e9c0c490a321ed06f63cd85e9032e1bac29685390312440452f80d78aa6035a0c4c6a1203a0cbc49a83a707660d647f890a301f706f407d81890e9a) (ReplayFast.packedGroup 6 0x940698089004a142c2f484c50bd201a408f400f804a1674044850b002217a427f80510b522bfc25b91b1001e169a044c02501a600942f4816c80d317a481e89571526048c4c640618112023a026c55d0c9222aa012c0ef004a0c441c286c3105a1e343cd882b0f2a032c03480610d8620b407786bb0ae21a840598bd1009a143a059c0d916aa2674296812316b2177c10f80b281b31e34754821f01662f42030c311073607b41c2841d074a01844ce8b05065238bc27f8b5680d3032c01286c3105a1e343cd882b0f2a14e4034831101de1aec06c8ea9043e2f44059817d070a143a059c39b0c26061c05940d98a6a2daa034c31101de0e6c0f68385083a0e940308b07133e0ca471784ff16cd01863cc825922ed0096361882d019607540308a7514ca297c3508025070a261a030c06901961b0c416853903aa03bc5498a6100c214d4545406186521a8429c81d514ce07b43cd878d07361e6408a8101036a45340c1849900c20e4a065c6c310561e5407780cb0b060c441c2841d074a03645558ab1132209ac27f8ac681b314e45568ab3132609ac27f8ad68197160c03486c301de06840658ac515a62aac3508ab110661c3441687f920aa0054567857d027a135a065c0ef034207b403486c30dda14e452a8ae3155a2acc35088330e1a20b43cd87f9065e04142a9914d002a126456f86590cba3ea430e82a3234a1b8a03dc0d9024e2a2a034c0690c2e05340a980f880d303bc18f80f5030a01a415a810f074a0a4403d85710d421af4416882b0ff21e542c181d5213a032c12791811a31043e35d831f030a0e1437a836702f2143a045c3850c2e0c6437a839b03da1074689868106ca022c1b080992275022e04580c881f347142554021897e008429b852b13f903be2ce80290096087c239810f08e603e4025821f01de17a40908e39163d0486092801081f3012c10f847301f2043e71c826481f3012c10f80f908e635dc2f48ea305d60f04003812f09f503d618f84a721fa136431f863d01ea043a07cc53d024200b400885e90bca052450b80f91429052606983b50022034c028846c82430484006c00d0095048629c89f081df012c10f8d7708e5028e37481568097012c05140938dd6024a075c36f074503063198e7e81271acc07986dd19ca155c249404b8052287c07780eb009603bc00f809308e60b8406085310a762f3c5aa83ef074a068a060c01f140228644e0805d0c82288c0fe819a809700a402580ef0a7a14bc29c8a1f01fa28b2025c0c10a7214bc29e80ef143e222c516805d07de154c07981410626180402540c1818203ba088cabd21f629c207cc60f058103be50f812101f203bc2f4815881df024c0b590fb01de00c408840f981de024c29e852f0a72001c5168641017d03be07780050d76300c014855108e613ec3508329192e231425f9029044608a42be84d1105a208c48c891507d203e470d40ef800a167c01480930a7214f4175855113e20b8427d88851112427c27f83291aee088c11488c5205215f4515840108d220b4419882b0cba208c386879505ee0bec25e865901de188c72c41478206295a092c60f0c66009a090c093000e05942a3408b8c1e0ba404540d380d20042049c093143d030600f80c08147001405140c1824211ca049c379018200141db80d280a3468431780510125048687d8111824214e482440d381a601442a340d3800a028c060802902221b0c416882b0f2a202c3cd82a105d611cc27d85511aee088c114869d0afa23144ab83290dfe3e5c25883e901f2151c2a985010a42034c0c18445024a0ebc7a58395112a336a088c1110182001436188330e1a151c2a9861d028e126432c82ea828f33cc37b914d07ae07c41e880f31d4e186c7f641118222154c2a341118dee1b8c1dd83d1030a05ca087c6f7238a0e341f040f58c7a1bdc36d91c9077209747c740c18a8e33cc06081470081030618f90fc81731bdc0b140ad815a4092059c61306c23834801867f03f102be817900e80d31bb405980690c66183c18783230612199a04fc64109f101ce0d0844f019101861d2846280b702e4057402ba3862602002c05b000a1adc2c490af04d21372002c0051cf2018407a840f00b61acc00283a11e5216bc346840d0c3200ac1188239013d001635d8061000a016c5e885b30b621b142a58324800b05240398061021e3ca4361882d1066202c386816d00c6126c10b80c1000a464a087c05b0d66103c03080f51e5244b489b868d0d1e027e5e8869702324524087406181ea1bac2a18f2902b601cc01481490d8620b4419880b0e1a142c0308b9317de02a446f869d042e00145298a6514ea0094088406180e603d4375854300b6056c79481490d8620b440583ef013e0e940e8892300c214e45ce814b1735056e07a805b0d66021c1ba86b311ee0d14084414b969629bc0c58b9881a31bac36e8f630af1027e02e83ef229a0ef47b1408799e6154c129402b8056021c04f409581a2025207ac05b1e5203ac50f40a5832a0292075c0fd0a8d02e672184e900f102be0f6839b09c502ae34b86ce80f307b405783dc80e70de402dc0730ae201cc02c805b1e52001c0d081ed01d601cc0a48b1d0aa6453424c86c310661c3408f80ab09ca116a039c0b917a201cc02d8f290232001c1d082130a1a06242d740738296)) (q (ReplayFast.packedGroup 6 0x374c6ea8d431afa07346e8402f803e30da00ec5530a421acc04383ef009a017400e84c70c3622fc15e401b8052016c2ba83ef00ba154c375802d03e6050407680e701c2021407e86010bf23b0436786830d2e034c017801b049a0c82042c5530dd6050410a802900ba1acc0168cf30d9603ac26c83a301b2260406b8d17057a021434984c90692022204cc37d00b7016c2a98f9f005a00a40bf838a80ef00a4039c50b0715016e0168ec50a16154c81d802d008300a41c5402d99e6154c3758041005a07b412e81f10282032475386e30c8e1a240b38500805b01042a986eb229a00b402d86e2805b00b4254914c805b01cc8a680410aa633cc16d86890a0201dc323802c80ef010467980c880e745342a986eb00ee107475386e305ca03c40394077a29a010402dc4a9077101060208553113a1bac06380bd00ee453424280ff0916016c0a040778dd6154c0f68141092202aa020c5530dd6010404c809b0a4201dc2428491229a02ae1e886e280ef154c37580410132026c2908cf3073202ac032867f0dc2013403b81f904ba180418b914d01ca3b0204cc55319e6393c04c83bb035d02ae2a980410136059c290409b8992063a020c5530dd6140429280af0d06131c248804108b10266375841d01fe0aba020c39900c900b60568192804f009c0168040810714ec61240278212185401386f304fa142413d8082811f145c0e1402d8de618542ba867104f600b437986150aea15bc3388697017202cc1be802d805a079c00283fc8107096c002896a805b1854379802d07b602ac07681f3035244b4346856f0a4602060028fd0805b00b437983d704ed00b630a86f30cd218f431f8081005a073a040c6f3095a07ca03eca7d2372139a02dc48700b601ce344807280f7142401a406f8d3a04a42e340698cf201ba031c04d039d01460db83bd0dc101362a9807705e23a9a022cf05061900ce0ba812a803b0a6c6ec86d1074200740198213082100fe01f91bb13c100fe2f28160806b01340318035008a020401f816d05f200a42c180510ae201a40624063806a0114040803f02da0be4028857100c64734026403f807e00a42c18045010201442b88329006a01f4003806300f62f6c026828710fe1e74377871308ee389c1798615206619a410f861d225a15ec0a1407d80fa14145ed4069806a0a8410f80691e5211da03ec03f0052160c0288571006a43ec25f8477043e3ca201fc0290b0601442b88035007e11dc03e903d17b501f602885710052160c01a803f08ee40d43c58e8f00f601f4282816c80fb01442b880290b0600d40228081007e11dc81a878b1d1e01ec2f4907f0bc62f6c1d281e3093501ee022808100fa00d201fc0290b0601442b8803f00f62f6a01fc035008a02040288571011e020c17c816d0c2a0bcc377802d007d023e0228081074e0132041c0290b06011404080510ae200d448983c5043e1eac794879b00fb018c69a804c80a3014400f807c80a300a42c1805100fb0df45ed4051806a1aec0284045806a011435d80290b0601f400f805180a2013487d882d08ee1e341fa800480fb00a42c18045001e15c423b807b8d5a001202bc2ab054e1dea022c38717b500d601a807b070e2f6c1bc800f010500d6026804500f6015c03e8051105a00d4031880b0f361e345e88bdb00521acc2c18ea9043e001423b808f1d563d842ad8183088a45dc0989102811f0114192805680a31b0c5ed40358c262f4450f83a10f1a1e6c01a80290b063aa43cc821f022a02dc028808f058a06e4142901a811f184c1d0809b0132069c1aa908f01e6023a01ac78d0c262f4450f83a10052160c7548799043e045405b81b5037625440c6809b00a203cc01a405797a21444040804517b601ec03e8a1f032e001c2b885ed0d421afc416882b0f361e5402683a700ae379c1d9835901f6456204ecf170ace0aa203ecbdb00fa020e08b847680fb00b42f285e9093606b40b6404580f62f4408f8044809b03e40418b5a808b0e240268a1f093605b41d086e7042611dc2f1812100c6187c1be85710d4a00a42c18329023201f43548511020e433410f8229013a032c15e8099208a07ec86381b7021a147c18d80cf04be0112067c0290b060a0c21f843901be033c6998d151a9a0d5c1788d3c819f0644067815f0275037e42b80df0891033e6c38d890f6e35f204ec5810d521b9c34a8285212e203440484b10139032e35486e7009a04841be830502190136090837d0052287c1d086950d561b9c1c4804d02321b3c88380cf0196049c1ef82bc824f00a411e823306160cfc1b440cb943e0e8488386ab01360264185847501961762067c2b705663f04067828308721652090ca1f07421a543738064823f01ec1378a1e80030814000845c80df01bc57d411d80b6151a08bc23f0009044e10f8004821f07241e780c88217083c08541058c2a1ba40828eaf0c66199c0898668820b403422c90b709223922080c2cd1aa103e6299811c81eb37346b984db1b9503661fb806c81a715bc0c785228197070471640b38de21aa408b408f82a200d2045cad516ca302c5428c0d065609ca011c195004606d2044c8bf0885005e00b859b02a9014619d805080df2c0c2f18b0080d3160c113807a80a308cc13040258d6601ba007c029004a004401680ef01120144045800e80a3) (ReplayFast.packedGroup 6 0x2405e811c80130de40c2800f006a009c002801d0d2e013437680290012097401084a50a8e0e6c3b78079009e16ac77b80a1088607940364021801e16240048035000a007402682450a8e01e405082711c9e1b6c2ec4009806a01340048546803b008400e800f000a00d434b804d07361dbc02788f101420ae472786d9083900860268546803b00d402681ed0a8d005637084970dbd003e0268379001e157a004c1ed03421bb420e80090aae016a004c009238a0b7a008c2e1006a00445d6801b00422ebc01b88330e1a007c00e802d1752243c37583eb002a00c60e4821a803b006c1be801d174e00445d68a71175e00f4023401d803600845d78037105a1e345a68029003a0012016c01b005a0df45d7402d805a2e9c089801b006e20b43c68029157a3aa45a6402d80360d440088bad0afa178c0148abd00422ebc01b8ea3007a20cc386802d00de401c32c80dd02020b34731402d80522af400d8021175e00dc415869d0afa18745a6916d006a000c73f80da80430df400d401d87ea2af200dc01b00f62eba00dc01b161a001410f80291c722af200dc07b175e2e9c0088bad0bd22c3435086bf105600d4014800309fe2af406d8329007a1e24538857d00622ea2008c03507ce009c0088509175d00460148ba700222ea42f28110802300a403d8baf006a009c5d38abd025e001c0088037105a07541f38a70802740cc009852d160d00360018fd080170034010801b003a0104005801b003a00b45174041809200b625381b100ae009c520853b1839006e00e801b06f2003c6308005170200a4578821f1d521e4c41b80a70d81007646f8029003a00b45768027159100b600e802d16fa009c898402d803a00b4013855e805b0074016821f000a0172016c01d1d521e2c3c98e8f106e01040748c550d7e00b400840419d521e2c747801d065601040168c5c80830044804401d803a00a40208ab511fe2d6487d8a69035a2dfc462840516d1010601a801d00c243ec05386bf105a1e34754821f00960494003819d0d66145c43288f70435007600881250069006e8428c5a801b006c01081170019004e8198012801b01ec00d8021003a018401a806300aa087c01480a700c6003428583a10bd21afc41b87af0dd6193c88384ff00821acc0328093021e01a406384a30aae102c2bc83a503a20f1c5c94069805200341d0910700ca043c04986b30dd6193c0648051077a082c000812d05de0afc1b986c9002e00fc033c33d0ade431a032c0bb017a086a031cbeb0a723072006c5e90019012602b805c803b018400e8379070a003c59d804913a5015e1bc800e804301ec7e8401b8036008201ccf3b2139008603d80610072008202ac5e91aed00860108aa118c62e0c5e1822706560be406280570ffa2d0c63380c3037d00e603d80610042067401e855e8043020410f802115422e0c5e182f900ae00cc6334021843e00e40108a68807300e40198b4f05f2004400386b3013a03a401a80b10d7d00e610f80219d521e4c41b823700721b0a00dc06100f6006c0108fd1000a087c11b8033007212fc031806500aa0de4531406586f22c22031c379167d0156002821f046e00e425f8033053a0e6c34b86ed050e1b3c2d58dcf1d521e441bc877d055a2c52010c0210106291a019c2370c22162c01982e68043006c002821f046e008401cc011007218442c58033806601fa010c37900aa1e4c41b8021014e1afa02acea9097e2c2200dc01b18c60de402a89d30a16017202acb3b0093015460e401b86f2003c5a183291542089c37690350ffa1e443c581bf10063a3c357804918ce006c5c140498c8218bc8d08df900910186014905c806300c401a405d98aa14d45f5405b8dc602d42bc404d800600d2023c029157901160b491b3186d010e1d08064807f02ec1de80930a9900566798014806f007c361402f9bc601ac85e402d8c6605dc7b8828500ea041200ec69718f9006e20c886b224d000e00e801b0aa61bac0018067005a03f40ae401d800633cc09980bf0c9606ba00dc5530d5200b4375813e8007000c35486b3005200b40394003800645340268cf3035d000e67985530dd6000c00d81eb034a14042928689009a0184031401b800600a40bd81348007016c00183ef00ba154c67981e7011a07ba001c0990052016c2ba83ef00ba154c37586b306a233cc2b185110036065c8858063010e11bc2488645092a1494290807d0352069c34184c70d9e007408d824905420acc001802f008610fc2088037008900be00f8069005e00fc0df40458136011c0228cff1a0207346714047997232640e68cba808b03347588420800715d41a885630006053c60180428007000c1a8843f06c6011c69c8d33008a3222023cc030a7200ba00ec5530a421a0c37586cf098e1a4429281831eb201f43598087221600a41f7805d0c3a33cc00e85431c9602140458047029e450c103408589060012023c02d0052154c04580470a7205145d78c1918860be407a4047931e29740918a94803b154c292807d0d66021c01483510ac6144400e861b0542010c00f8069180600bc0df814f007f048c01f4043810a010c6a28dd71bb633fc0238094808702240018d151a96010c6a44089808e026c0448d871b120254671408981ee022204dcddd1a0602546f0408989b63c4c6b18544810b))) (q (q (ReplayFast.packedGroup 4 0x93c1d28038804b000400181710d7e00b4416401d950e305c56b803d18210066000800311bd001600e8019006e20b43c6801f00021bac0018009001e00145c988df043e040c754805e803b00dc00f80010dd6000c004800f0052131400e852d028e2afa00ec00f005200ec0084019803e00dc4168029000600b482e905b003a35da000c021001e000401b882d004a145c00788f7004e000c01483a10032086a000c8f70dd6000c0048007018218cc0b7860f0dba01c47498000804b000c01783750a2e007c3fc800f11ee009c01080030052094c0e780c9011e009482e905920b6007468c40258146009407186cb11e100be00f8027000600b6014905d0abe075487c402b8dba014432640218006151a00ed0570abd001e0048006801f00d4001800b0a5a00d4354800d003a00143598009000e003c01a80030065004e35f882d10661de43c6870d00423aa4009402194aa00bc262400f803a045c35480350dd600742a1800e803b00d400186a91fa200d40019065006a1bac3598009000e03bc33f80430052000c34d801d00161afc416878d0a5e41748678058803b00d435786a9024a0112007c003026d00260078117003a003c34b804d0dda00a40028379001218442c5807f012200ac70082110d26014c336810b1a52025a004c035009a) (ReplayFast.packedGroup 3 0x8a00ac50b000a0084375800100520e840098019003613fc005801f000e150c004800f002e007406380150aae0e94008c0d103a214b44918010803b001401480210742004c00180190002019400d800b0dd60024007802b0192082c1de82ef007e0294033401b8dd6000c1f580308033002435d807680273fdc883400b800601940494005800a001e001800a800b13fc00c8005000e000c00480250a5a007400985e701aa02a2009c0050012006c01480070002000c0898012804b001434f86a10a5a2c8a00ec005000e00043758009001e00a400d801d0d3e00945948a8d186a2b7417c81390d760004022862f013e)) (q (ReplayFast.packedGroup 1 0x8400080050742004c0038019003e002c00d80150d0a142c0328017074a0ef406485570021005e01483a1002613fc00586eb0006003c370854d0ade) (ReplayFast.packedGroup 0 0xd4284800d006a002400780290006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27448 : (runProg 6 (evenMask 217) (s27448,get4 s27448 0) p27448).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1.H4 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h64 h79 h84 h92 h93 h100 h102 h106 h108 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s27448 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3786,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z817 1),(R (R Z4968 u93 93) u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1718,(R Z5739 u102 102),Z1718,Z1718⟩,Z2761⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4078 u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R Z5264 u102 102),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R u7 Z1996 7),Z6735,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u65 Z415 65),(R Z4398 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1207 u20 20),Z5410,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u108 Z2274 108),(R Z7025 u116 116),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3322⟩,⟨⟨(R u108 (R u92 Z592 92) 108),Z4745,(R u108 (R u92 Z592 92) 108),(R u108 (R u92 Z592 92) 108)⟩,⟨(R u92 (R u84 Z1434 84) 92),(R Z5563 u93 93),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R u57 Z2518 57),Z7275,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3833,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z869,(R Z5006 u102 102),Z869,Z869⟩,⟨Z1791,(R Z5764 u106 106),Z1791,Z1791⟩,Z2828⟩,⟨⟨(R Z296 u102 102),(R Z4200 u93 93),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1076,Z5290,Z1076,Z1076⟩,⟨(R Z2055 u36 36),Z6786,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u57 Z3022 57)⟩,⟨⟨Z455,(R Z4526 u102 102),Z455,Z455⟩,⟨(R u84 Z1227 84),(R Z5462 u102 102),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7070,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3373⟩,⟨⟨Z663,(R Z4818 u93 93),Z663,Z663⟩,⟨(R u126 Z1546 126),(R Z5608 u106 106),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2576,Z7398,Z2576,Z2576⟩,Z3609⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3915,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z904 84),Z5030,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z5784 u106 106),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,(R u127 Z2862 127)⟩,⟨⟨(R u71 Z326 71),Z4278,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1125,Z5345,Z1125,Z1125⟩,⟨(R u121 Z2121 121),Z6886,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z499,(R Z4570 u106 106),Z499,Z499⟩,⟨Z1288,Z5485,Z1288,Z1288⟩,⟨Z2408,Z7147,Z2408,Z2408⟩,Z3430⟩,⟨⟨(R u7 Z713 7),(R Z4860 u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1606,Z5629,Z1606,Z1606⟩,⟨Z2629,Z7615,Z2629,Z2629⟩,Z3649⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4010 u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z945 84),(R Z5212 u106 106),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u46 Z1926 46),Z5825,(R u46 Z1926 46),(R u46 Z1926 46)⟩,Z2913⟩,⟨⟨(R u71 Z362 71),(R Z4330 u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1161 71),(R Z5378 u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2213 u44 44),Z6910,(R Z2213 u44 44),(R Z2213 u44 44)⟩,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨Z548,Z4628,Z548,Z548⟩,⟨(R u92 Z1369 92),(R (R Z5538 u93 93) u102 102),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R Z2449 u79 79),(R Z7200 u116 116),(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3495⟩,⟨⟨Z780,Z4892,Z780,Z780⟩,⟨Z1656,(R Z5720 u102 102),Z1656,Z1656⟩,⟨Z2665,(R Z7846 u116 116),Z2665,Z2665⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3800,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z828 1),(R Z4974 u93 93),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1734 u36 36),(R Z5744 u102 102),(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R Z2769 u125 125)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4083 u106 106),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1038,(R Z5269 u106 106),Z1038,Z1038⟩,⟨(R u71 Z2012 71),(R Z6746 u116 116),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u65 Z424 65),(R Z4412 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1212,(R Z5423 u93 93),Z1212,Z1212⟩,⟨(R u108 (R u100 Z2285 100) 108),Z7040,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,Z3327⟩,⟨⟨Z621,(R Z4774 u106 106),Z621,Z621⟩,⟨(R u92 (R u84 Z1440 84) 92),(R Z5569 u93 93),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R u121 Z2535 121),(R Z7285 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3854,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z884,(R Z5010 u102 102),Z884,Z884⟩,⟨Z1805,(R Z5769 u106 106),Z1805,Z1805⟩,Z2838⟩,⟨⟨(R u7 Z305 7),(R Z4212 u102 102),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1088,Z5299,Z1088,Z1088⟩,⟨(R u100 Z2074 100),Z6810,(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨Z465,(R Z4542 u102 102),Z465,Z465⟩,⟨(R u57 Z1239 57),(R Z5467 u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2347 u125 125),(R Z7080 u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3382⟩,⟨⟨Z681,(R Z4827 u102 102),Z681,Z681⟩,⟨Z1556,(R Z5612 u106 106),Z1556,Z1556⟩,⟨(R (R Z2585 u54 54) u58 58),Z7417,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3976,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z909,Z5036,Z909,Z909⟩,⟨Z1893,Z5791,Z1893,Z1893⟩,(R u127 Z2868 127)⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4290,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1129,(R Z5365 u102 102),Z1129,Z1129⟩,⟨(R u121 Z2128 121),Z6890,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3204 126)⟩,⟨⟨Z514,(R Z4577 u106 106),Z514,Z514⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5500,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2425 u63 63),(R Z7165 u116 116),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3443⟩,⟨⟨(R u7 Z720 7),(R Z4864 u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5638,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2651,Z7624,Z2651,Z2651⟩,Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4026,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z952 84),(R Z5227 u93 93),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u46 Z1935 46),Z5839,(R u46 Z1935 46),(R u46 Z1935 46)⟩,(R Z2926 u116 116)⟩,⟨⟨(R u71 Z366 71),Z4342,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1169 71),Z5387,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 Z2220 108),Z6919,(R u108 Z2220 108),(R u108 Z2220 108)⟩,(R u127 (R u126 Z3292 126) 127)⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4636,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u92 Z1376 92),(R (R Z5543 u93 93) u106 106),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z7213 u116 116),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3503⟩,⟨⟨Z798,(R Z4926 u102 102),Z798,Z798⟩,⟨(R u1 Z1668 1),(R Z5725 u102 102),(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2677,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3818,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z847 65),Z4984,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5755 u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,(R u126 Z2803 126)⟩,⟨⟨Z268,Z4092,Z268,Z268⟩,⟨Z1049,(R Z5273 u106 106),Z1049,Z1049⟩,⟨(R u71 Z2019 71),Z6753,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u65 Z431 65),Z4434,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1219 84),(R (R Z5454 u102 102) u106 106),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2295,Z7046,Z2295,Z2295⟩,Z3339⟩,⟨⟨(R Z647 u79 79),(R Z4788 u102 102),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5599 u102 102),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2544 121),Z7296,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3861,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z888 u20 20),(R Z5015 u106 106),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z5774 u106 106),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,Z2852⟩,⟨⟨(R u7 Z315 7),Z4246,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1105,(R (R Z5329 u93 93) u102 102),Z1105,Z1105⟩,⟨Z2083,Z6815,Z2083,Z2083⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨Z487,(R Z4554 u106 106),Z487,Z487⟩,⟨(R u57 Z1250 57),Z5473,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z7104,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3388⟩,⟨⟨Z695,(R (R Z4849 u102 102) u106 106),Z695,Z695⟩,⟨Z1565,Z5617,Z1565,Z1565⟩,⟨(R Z2610 u116 116),Z7422,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3988,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z932,Z5048,Z932,Z932⟩,⟨Z1909,Z5804,Z1909,Z1909⟩,Z2884⟩,⟨⟨(R u7 Z338 7),Z4302,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1139 7),(R Z5369 u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u46 Z2154 46),Z6895,(R u46 Z2154 46),(R u46 Z2154 46)⟩,(R u127 Z3246 127)⟩,⟨⟨Z522,(R Z4584 u106 106),Z522,Z522⟩,⟨Z1341,(R Z5514 u93 93),Z1341,Z1341⟩,⟨Z2429,Z7176,Z2429,Z2429⟩,Z3449⟩,⟨⟨Z758,Z4873,Z758,Z758⟩,⟨(R u92 Z1638 92),(R (R Z5710 u102 102) u106 106),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨Z2657,(R Z7801 u116 116),Z2657,Z2657⟩,Z3690⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4036,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u92 (R u84 Z998 84) 92),(R Z5237 u106 106),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R u7 Z1981 7),Z5962,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R Z2930 u116 116)⟩,⟨⟨(R u71 Z370 71),Z4356,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1175 71),Z5394,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 Z2225 108),Z6933,(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u92 Z578 92),Z4654,(R u92 Z578 92),(R u92 Z578 92)⟩,⟨Z1387,(R (R Z5547 u93 93) u106 106),Z1387,Z1387⟩,⟨Z2489,(R Z7225 u116 116),Z2489,Z2489⟩,Z3519⟩,⟨⟨Z804,(R Z4942 u106 106),Z804,Z804⟩,⟨(R u65 Z1694 65),(R Z5729 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2738,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3824,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z854 65),(R (R Z5002 u102 102) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1787 u36 36),(R Z5759 u106 106),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u126 Z2816 126)⟩,⟨⟨Z287,Z4114,Z287,Z287⟩,⟨Z1072,Z5282,Z1072,Z1072⟩,⟨Z2030,(R Z6762 u116 116),Z2030,Z2030⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z450,(R (R Z4515 u102 102) u106 106),Z450,Z450⟩,⟨Z1223,(R Z5458 u102 102),Z1223,Z1223⟩,⟨Z2310,Z7056,Z2310,Z2310⟩,Z3353⟩,⟨⟨Z653,(R Z4802 u102 102),Z653,Z653⟩,⟨(R u126 Z1541 126),(R Z5603 u102 102),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2551 121),Z7325,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3866,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z897,(R Z5019 u106 106),Z897,Z897⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z5779 u106 106),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,(R u127 Z2856 127)⟩,⟨⟨(R u71 Z319 71),Z4262,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1118,(R Z5335 u93 93),Z1118,Z1118⟩,⟨(R u57 Z2095 57),(R Z6867 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z3060 121)⟩,⟨⟨(R Z492 u106 106),(R Z4564 u106 106),(R Z492 u106 106),(R Z492 u106 106)⟩,⟨(R u121 Z1271 121),Z5481,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z7116 u116 116),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3424⟩,⟨⟨(R Z703 u110 110),(R Z4854 u102 102),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u127 Z1586 127),Z5625,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2619,Z7503,Z2619,Z2619⟩,Z3642⟩⟩,⟨⟨⟨Z87,Z3998,Z87,Z87⟩,⟨(R Z941 u20 20),Z5203,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1920 u102 102),Z5819,(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨(R u7 Z342 7),Z4318,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1146 7),(R Z5374 u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2206,Z6900,Z2206,Z2206⟩,(R u127 Z3256 127)⟩,⟨⟨(R Z544 u79 79),Z4598,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R Z1363 u28 28),(R (R Z5534 u93 93) u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2438,Z7191,Z2438,Z2438⟩,Z3488⟩,⟨⟨Z773,Z4883,Z773,Z773⟩,⟨Z1646,(R (R Z5714 u102 102) u106 106),Z1646,Z1646⟩,⟨(R Z2661 u116 116),Z7822,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3706⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4060,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R Z5260 u102 102),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R u7 Z1990 7),Z6713,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u1 Z396 1),(R (R Z4382 u93 93) u106 106),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1197,Z5405,Z1197,Z1197⟩,⟨Z2233,Z6964,Z2233,Z2233⟩,Z3317⟩,⟨⟨(R u108 (R u92 Z582 92) 108),Z4711,(R u108 (R u92 Z582 92) 108),(R u108 (R u92 Z582 92) 108)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R Z5556 u93 93),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R Z2504 u110 110),Z7235,(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3528⟩,⟨⟨(R Z808 u79 79),(R Z4955 u102 102),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨(R u65 Z1701 65),(R Z5734 u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2748,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3789,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z823 1),(R (R Z4969 u93 93) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1720,(R Z5740 u102 102),Z1720,Z1720⟩,Z2764⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4080 u102 102),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5265 u102 102),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1997 7),Z6739,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u65 Z418 65),(R Z4400 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1208 u20 20),Z5415,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u108 Z2275 108),(R Z7034 u116 116),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3323⟩,⟨⟨Z599,Z4748,Z599,Z599⟩,⟨(R u92 (R u84 Z1435 84) 92),(R Z5564 u93 93),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R u57 Z2521 57),(R Z7276 u116 116),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3835,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z873,(R Z5007 u102 102),Z873,Z873⟩,⟨(R u100 Z1794 100),(R Z5765 u106 106),(R u100 Z1794 100),(R u100 Z1794 100)⟩,Z2831⟩,⟨⟨(R Z297 u102 102),(R Z4209 u102 102),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1077,Z5292,Z1077,Z1077⟩,⟨(R u100 Z2061 100),Z6790,(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R u57 Z3032 57)⟩,⟨⟨Z456,(R Z4528 u102 102),Z456,Z456⟩,⟨Z1228,(R Z5464 u106 106),Z1228,Z1228⟩,⟨(R (R Z2344 u110 110) u125 125),Z7073,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3375⟩,⟨⟨(R u46 Z665 46),(R Z4820 u93 93),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R Z1547 u93 93),(R Z5609 u106 106),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7412,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3610⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3935 u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z905 84),Z5031,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z5786 u106 106),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,Z2863⟩,⟨⟨(R u71 Z328 71),Z4282,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1126,Z5346,Z1126,Z1126⟩,⟨(R u121 Z2123 121),Z6887,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z500,(R Z4571 u106 106),Z500,Z500⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5486,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2412,(R Z7150 u116 116),Z2412,Z2412⟩,Z3437⟩,⟨⟨(R u7 Z714 7),(R Z4861 u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1614,Z5630,Z1614,Z1614⟩,⟨Z2632,Z7620,Z2632,Z2632⟩,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4012 u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z947 84),Z5214,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1928,Z5826,Z1928,Z1928⟩,Z2920⟩,⟨⟨(R u71 Z363 71),(R Z4332 u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1163 71),(R Z5379 u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2214 u44 44),(R Z6915 u116 116),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨Z551,Z4630,Z551,Z551⟩,⟨(R u92 Z1372 92),(R (R Z5539 u93 93) u102 102),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨Z2454,Z7201,Z2454,Z2454⟩,Z3498⟩,⟨⟨Z783,Z4895,Z783,Z783⟩,⟨Z1659,(R Z5721 u102 102),Z1659,Z1659⟩,Z2667,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3803,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z840 65),(R Z4976 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1735 u36 36),(R Z5745 u102 102),(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R Z2770 u125 125)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4084 u106 106),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1041,(R Z5270 u106 106),Z1041,Z1041⟩,⟨(R u71 Z2013 71),Z6749,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u65 Z427 65),(R Z4426 u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1213 84),(R Z5432 u102 102),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u108 (R u100 Z2286 100) 108),Z7041,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,Z3333⟩,⟨⟨Z625,Z4776,Z625,Z625⟩,⟨(R u92 Z1443 92),(R Z5572 u93 93),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u121 Z2538 121),(R Z7290 u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3858,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z885 u20 20),(R Z5012 u106 106),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1808,(R Z5770 u106 106),Z1808,Z1808⟩,Z2848⟩,⟨⟨(R u7 Z306 7),(R Z4216 u106 106),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5316 u102 102),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u100 Z2075 100),Z6811,(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R u121 Z3046 121)⟩,⟨⟨Z472,(R Z4543 u102 102),Z472,Z472⟩,⟨(R u57 Z1242 57),(R Z5468 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z7083,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3384⟩,⟨⟨Z683,(R Z4828 u106 106),Z683,Z683⟩,⟨Z1558,(R Z5613 u106 106),Z1558,Z1558⟩,⟨Z2605,Z7418,Z2605,Z2605⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3982,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z910,Z5039,Z910,Z910⟩,⟨Z1894,Z5792,Z1894,Z1894⟩,(R u127 Z2869 127)⟩,⟨⟨Z334,Z4292,Z334,Z334⟩,⟨(R u7 Z1132 7),(R Z5366 u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2131 u106 106),Z6892,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u126 Z3206 126)⟩,⟨⟨Z515,(R Z4578 u106 106),Z515,Z515⟩,⟨(R u92 Z1317 92),(R (R Z5510 u93 93) u102 102),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R Z2426 u63 63),(R Z7170 u116 116),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3445⟩,⟨⟨(R u7 Z722 7),(R Z4865 u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u92 Z1633 92),Z5640,(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨Z2652,Z7636,Z2652,Z2652⟩,Z3666⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4028,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z961,(R Z5228 u93 93),Z961,Z961⟩,⟨Z1937,Z5844,Z1937,Z1937⟩,(R Z2927 u116 116)⟩,⟨⟨(R u71 Z367 71),Z4346,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1171 71),Z5390,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 Z2222 108),Z6920,(R u108 Z2222 108),(R u108 Z2222 108)⟩,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4644,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1378,(R (R Z5544 u93 93) u106 106),Z1378,Z1378⟩,⟨(R u108 Z2485 108),Z7220,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3505⟩,⟨⟨Z799,(R Z4927 u106 106),Z799,Z799⟩,⟨(R u1 Z1672 1),(R Z5726 u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2689 u20 20) u36 36),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3821,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z849 65),Z4985,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1765,(R Z5756 u106 106),Z1765,Z1765⟩,(R u126 Z2807 126)⟩,⟨⟨Z269,Z4096,Z269,Z269⟩,⟨Z1053,(R Z5274 u106 106),Z1053,Z1053⟩,⟨(R u71 Z2021 71),Z6755,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z436,Z4450,Z436,Z436⟩,⟨(R u84 Z1220 84),(R Z5455 u102 102),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u46 Z2300 46),Z7048,(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3341⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R Z4789 u106 106),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5600 u102 102),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2547 121),Z7308,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3862,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z891 84),(R Z5016 u106 106),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u100 Z1848 100),(R Z5775 u106 106),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u127 Z2853 127)⟩,⟨⟨(R u7 Z316 7),Z4254,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1106,(R (R Z5330 u93 93) u106 106),Z1106,Z1106⟩,⟨(R u57 Z2086 57),(R Z6816 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R Z488 u106 106),(R Z4556 u106 106),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R u57 Z1251 57),Z5475,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z7105 u116 116),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3390⟩,⟨⟨(R Z700 u110 110),(R Z4851 u102 102),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1574,Z5619,Z1574,Z1574⟩,⟨(R Z2612 u116 116),(R Z7459 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3990,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z935,(R Z5197 u102 102),Z935,Z935⟩,⟨Z1911,Z5808,Z1911,Z1911⟩,Z2885⟩,⟨⟨(R u7 Z339 7),Z4304,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1141 7),(R Z5370 u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2160 u44 44) u58 58),Z6896,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,(R u127 Z3247 127)⟩,⟨⟨(R Z540 u79 79),Z4590,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1352,(R Z5515 u93 93),Z1352,Z1352⟩,⟨(R u127 Z2430 127),Z7181,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3469⟩,⟨⟨Z764,Z4877,Z764,Z764⟩,⟨Z1640,(R (R Z5711 u102 102) u106 106),Z1640,Z1640⟩,⟨Z2658,(R Z7806 u116 116),Z2658,Z2658⟩,Z3691⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4038,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z999 84),Z5240,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1984 7),Z6030,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z2939 57)⟩,⟨⟨Z386,Z4359,Z386,Z386⟩,⟨Z1182,Z5397,Z1182,Z1182⟩,⟨Z2226,Z6934,Z2226,Z2226⟩,(R u126 Z3304 126)⟩,⟨⟨(R u108 Z579 108),Z4662,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1393,(R (R Z5548 u93 93) u106 106),Z1393,Z1393⟩,⟨(R u108 Z2497 108),Z7227,(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3521⟩,⟨⟨(R Z805 u79 79),Z4945,(R Z805 u79 79),(R Z805 u79 79)⟩,⟨(R u65 Z1695 65),(R Z5730 u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2740 u54 54) u61 61),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3825,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z856 65),(R Z5003 u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1788 u36 36),(R Z5761 u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R Z2821 u102 102)⟩,⟨⟨Z290,Z4116,Z290,Z290⟩,⟨(R Z1073 u93 93),Z5285,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2044,Z6763,Z2044,Z2044⟩,Z3018⟩,⟨⟨Z452,(R (R Z4516 u102 102) u106 106),Z452,Z452⟩,⟨Z1224,(R Z5459 u102 102),Z1224,Z1224⟩,⟨Z2332,Z7057,Z2332,Z2332⟩,Z3355⟩,⟨⟨Z654,Z4810,Z654,Z654⟩,⟨(R u126 Z1542 126),(R Z5604 u102 102),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2556,Z7329,Z2556,Z2556⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3868,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z901 84),Z5021,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u108 (R u100 Z1855 100) 108),(R Z5780 u106 106),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,Z2858⟩,⟨⟨(R u71 Z321 71),(R Z4272 u102 102),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1121,(R Z5337 u93 93),Z1121,Z1121⟩,⟨(R u57 Z2097 57),(R Z6872 u116 116),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3071⟩,⟨⟨Z493,(R Z4565 u106 106),Z493,Z493⟩,⟨(R u121 Z1276 121),Z5482,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z7119,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3425⟩,⟨⟨(R Z704 u110 110),(R Z4855 u102 102),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u127 Z1588 127),Z5626,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2620,Z7513,Z2620,Z2620⟩,Z3644⟩⟩,⟨⟨⟨Z88,(R Z4005 u102 102),Z88,Z88⟩,⟨(R Z942 u20 20),Z5205,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1921 u102 102),Z5820,(R Z1921 u102 102),(R Z1921 u102 102)⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨(R u7 Z343 7),(R Z4326 u102 102),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1148 7),(R Z5375 u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2207,Z6901,Z2207,Z2207⟩,(R u127 Z3257 127)⟩,⟨⟨(R Z545 u79 79),Z4602,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R Z1364 u28 28),(R (R Z5535 u93 93) u102 102),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u127 Z2439 127),Z7193,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3489⟩,⟨⟨Z775,Z4886,Z775,Z775⟩,⟨(R u92 Z1649 92),(R (R Z5715 u102 102) u106 106),(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨(R Z2662 u116 116),(R Z7825 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3707⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z4062,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u92 (R u84 Z1007 84) 92),(R Z5261 u102 102),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R u7 Z1992 7),Z6718,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u1 Z398 1),(R (R Z4384 u93 93) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1202,Z5406,Z1202,Z1202⟩,⟨Z2235,Z6968,Z2235,Z2235⟩,Z3318⟩,⟨⟨(R u108 Z585 108),Z4734,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R u92 (R u84 Z1428 84) 92),(R Z5559 u93 93),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨Z2507,Z7241,Z2507,Z2507⟩,Z3530⟩,⟨⟨(R Z809 u79 79),(R Z4956 u106 106),(R Z809 u79 79),(R Z809 u79 79)⟩,⟨(R u65 Z1703 65),(R Z5735 u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2755,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3793,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z825 1),(R Z4971 u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1729,(R Z5741 u102 102),Z1729,Z1729⟩,(R Z2766 u125 125)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4081 u106 106),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1023,(R Z5266 u102 102),Z1023,Z1023⟩,⟨(R u71 Z2007 71),Z6741,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u65 Z421 65),(R Z4402 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1209 84),(R (R Z5420 u93 93) u102 102),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u108 (R u100 Z2276 100) 108),Z7037,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,Z3325⟩,⟨⟨Z609,(R Z4770 u93 93),Z609,Z609⟩,⟨(R u92 (R u84 Z1437 84) 92),(R Z5566 u93 93),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R u57 Z2524 57),Z7277,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3837,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z881,(R Z5008 u102 102),Z881,Z881⟩,⟨(R u100 Z1797 100),(R Z5766 u106 106),(R u100 Z1797 100),(R u100 Z1797 100)⟩,Z2832⟩,⟨⟨(R Z298 u102 102),(R Z4210 u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1079,Z5294,Z1079,Z1079⟩,⟨(R u100 Z2062 100),(R Z6791 u116 116),(R u100 Z2062 100),(R u100 Z2062 100)⟩,(R u57 Z3033 57)⟩,⟨⟨Z459,(R Z4535 u102 102),Z459,Z459⟩,⟨Z1232,(R Z5465 u106 106),Z1232,Z1232⟩,⟨(R (R Z2345 u110 110) u125 125),Z7075,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3376⟩,⟨⟨Z679,(R Z4821 u93 93),Z679,Z679⟩,⟨Z1553,(R Z5610 u106 106),Z1553,Z1553⟩,⟨(R (R Z2582 u54 54) u58 58),Z7415,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3611⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3939,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z906 84),Z5032,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1871,Z5789,Z1871,Z1871⟩,(R u127 Z2865 127)⟩,⟨⟨(R u71 Z329 71),Z4284,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1127,(R (R Z5363 u102 102) u106 106),Z1127,Z1127⟩,⟨(R u121 Z2125 121),Z6888,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u126 Z3201 126)⟩,⟨⟨Z503,(R Z4574 u106 106),Z503,Z503⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5491,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2422 u63 63),(R Z7156 u116 116),(R Z2422 u63 63),(R Z2422 u63 63)⟩,Z3439⟩,⟨⟨(R u7 Z716 7),(R Z4862 u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5633,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2634,(R Z7621 u116 116),Z2634,Z2634⟩,Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4020,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z948 84),(R (R Z5224 u93 93) u102 102),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u46 Z1929 46),Z5832,(R u46 Z1929 46),(R u46 Z1929 46)⟩,Z2924⟩,⟨⟨(R u71 Z364 71),Z4334,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1165 71),Z5382,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 Z2217 108),Z6917,(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z557,Z4632,Z557,Z557⟩,⟨(R u92 Z1373 92),(R (R Z5540 u93 93) u102 102),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z2463,Z7202,Z2463,Z2463⟩,Z3500⟩,⟨⟨Z795,Z4898,Z795,Z795⟩,⟨(R u1 Z1663 1),(R Z5722 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2668,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3805,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z843 65),(R Z4980 u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1741 100),(R Z5748 u102 102),(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R Z2771 u125 125)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4086,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1044,(R Z5271 u106 106),Z1044,Z1044⟩,⟨(R u71 Z2016 71),Z6751,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u65 Z428 65),(R Z4430 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1215 84),(R Z5433 u106 106),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u108 (R u100 Z2288 100) 108),Z7042,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,Z3335⟩,⟨⟨Z632,Z4781,Z632,Z632⟩,⟨Z1458,(R Z5573 u93 93),Z1458,Z1458⟩,⟨(R u121 Z2541 121),Z7293,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3859,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z886 u20 20),(R Z5013 u106 106),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1817,(R Z5771 u106 106),Z1817,Z1817⟩,(R Z2850 u63 63)⟩,⟨⟨(R u7 Z308 7),Z4218,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5317 u106 106),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2076,Z6812,Z2076,Z2076⟩,(R u121 Z3047 121)⟩,⟨⟨Z478,(R Z4546 u102 102),Z478,Z478⟩,⟨(R u57 Z1244 57),(R Z5469 u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z7095,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3385⟩,⟨⟨Z689,Z4832,Z689,Z689⟩,⟨Z1559,(R Z5614 u106 106),Z1559,Z1559⟩,⟨(R Z2607 u116 116),Z7420,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3984,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z915,Z5042,Z915,Z915⟩,⟨Z1897,Z5799,Z1897,Z1897⟩,Z2874⟩,⟨⟨(R u7 Z335 7),Z4294,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1135 7),(R Z5367 u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u46 Z2141 46),Z6893,(R u46 Z2141 46),(R u46 Z2141 46)⟩,(R u126 Z3208 126)⟩,⟨⟨Z518,(R Z4579 u106 106),Z518,Z518⟩,⟨(R u92 Z1328 92),(R (R Z5511 u93 93) u106 106),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R Z2427 u63 63),(R Z7172 u116 116),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3446⟩,⟨⟨(R u7 Z723 7),(R Z4866 u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1635,(R (R Z5708 u102 102) u106 106),Z1635,Z1635⟩,⟨Z2655,Z7640,Z2655,Z2655⟩,Z3670⟩⟩,⟨⟨⟨Z141,Z4030,Z141,Z141⟩,⟨Z969,(R Z5231 u93 93),Z969,Z969⟩,⟨(R u46 Z1942 46),Z5847,(R u46 Z1942 46),(R u46 Z1942 46)⟩,Z2928⟩,⟨⟨(R u71 Z368 71),Z4348,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1172 71),Z5391,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 Z2223 108),Z6921,(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4649,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1384,(R (R Z5545 u93 93) u106 106),Z1384,Z1384⟩,⟨(R u108 Z2486 108),Z7222,(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3506⟩,⟨⟨Z800,Z4928,Z800,Z800⟩,⟨(R u65 Z1689 65),(R Z5727 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2719,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3822,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z851 65),Z4986,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1779,(R Z5757 u106 106),Z1779,Z1779⟩,(R u126 Z2809 126)⟩,⟨⟨Z270,Z4100,Z270,Z270⟩,⟨Z1056,(R Z5275 u106 106),Z1056,Z1056⟩,⟨(R u71 Z2022 71),Z6757,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z440,(R (R Z4513 u102 102) u106 106),Z440,Z440⟩,⟨(R u84 Z1221 84),(R Z5456 u102 102),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u46 Z2302 46),(R Z7051 u116 116),(R u46 Z2302 46),(R u46 Z2302 46)⟩,Z3351⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z4793,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5601 u102 102),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2548 121),Z7309,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3863,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z892 84),(R Z5017 u106 106),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u108 (R u100 Z1849 100) 108),(R Z5776 u106 106),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,Z2854⟩,⟨⟨(R u7 Z317 7),Z4256,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1107,(R Z5332 u93 93),Z1107,Z1107⟩,⟨(R u57 Z2089 57),Z6822,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z3058 121)⟩,⟨⟨(R Z489 u106 106),(R Z4560 u106 106),(R Z489 u106 106),(R Z489 u106 106)⟩,⟨Z1256,Z5476,Z1256,Z1256⟩,⟨(R u62 (R u46 Z2362 46) 62),Z7107,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3417⟩,⟨⟨(R Z701 u110 110),(R Z4852 u102 102),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R Z1578 u63 63),Z5620,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2613,(R Z7472 u116 116),Z2613,Z2613⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3992,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z938 u20 20),(R Z5198 u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1914,Z5817,Z1914,Z1914⟩,Z2888⟩,⟨⟨(R u7 Z340 7),Z4306,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1143 7),(R Z5371 u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2189,Z6898,Z2189,Z2189⟩,(R u127 Z3254 127)⟩,⟨⟨(R Z541 u79 79),Z4592,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1355,(R (R (R Z5532 u93 93) u102 102) u106 106),Z1355,Z1355⟩,⟨(R u127 Z2433 127),Z7188,(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3471⟩,⟨⟨Z769,Z4878,Z769,Z769⟩,⟨Z1642,(R (R Z5712 u102 102) u106 106),Z1642,Z1642⟩,⟨Z2659,(R Z7815 u116 116),Z2659,Z2659⟩,Z3696⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4042,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u92 (R u84 Z1001 84) 92),(R (R Z5258 u102 102) u106 106),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R u7 Z1986 7),Z6206,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z2941 57)⟩,⟨⟨Z387,Z4360,Z387,Z387⟩,⟨Z1184,Z5400,Z1184,Z1184⟩,⟨Z2230,Z6937,Z2230,Z2230⟩,(R u126 Z3305 126)⟩,⟨⟨(R u92 Z580 92),Z4668,(R u92 Z580 92),(R u92 Z580 92)⟩,⟨(R u92 Z1421 92),(R (R Z5549 u93 93) u106 106),(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨(R u108 Z2498 108),Z7231,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3522⟩,⟨⟨(R Z806 u79 79),Z4946,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R u65 Z1698 65),(R Z5732 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2741 u54 54) u61 61),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3829,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z859,(R Z5004 u102 102),Z859,Z859⟩,⟨(R Z1789 u36 36),(R Z5762 u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2825⟩,⟨⟨Z294,Z4192,Z294,Z294⟩,⟨(R Z1074 u93 93),Z5288,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R Z2052 u36 36),Z6780,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u57 Z3020 57)⟩,⟨⟨Z453,(R Z4520 u102 102),Z453,Z453⟩,⟨(R u84 Z1225 84),(R Z5460 u102 102),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2334,Z7068,Z2334,Z2334⟩,Z3357⟩,⟨⟨(R u46 Z656 46),(R (R Z4815 u93 93) u102 102),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u126 Z1544 126),(R Z5605 u102 102),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2560,Z7332,Z2560,Z2560⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3875,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z902 84),Z5023,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u100 Z1857 100),(R Z5781 u106 106),(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u127 Z2859 127)⟩,⟨⟨(R u71 Z322 71),(R Z4274 u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1123,(R Z5342 u106 106),Z1123,Z1123⟩,⟨(R u57 Z2099 57),Z6884,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,⟨⟨Z496,(R Z4566 u106 106),Z496,Z496⟩,⟨(R u121 Z1277 121),Z5483,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z7143 u116 116),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3427⟩,⟨⟨(R u7 Z707 7),(R Z4856 u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u127 Z1597 127),Z5627,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2623,Z7612,Z2623,Z2623⟩,Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4006 u102 102),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z943,Z5206,Z943,Z943⟩,⟨Z1923,Z5821,Z1923,Z1923⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨(R u7 Z344 7),(R Z4327 u102 102),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1149 7),(R Z5376 u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2210 u44 44),Z6903,(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨Z546,Z4610,Z546,Z546⟩,⟨(R Z1365 u28 28),(R (R Z5536 u93 93) u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u127 Z2441 127),Z7195,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3491⟩,⟨⟨Z777,Z4889,Z777,Z777⟩,⟨(R u92 Z1651 92),(R Z5717 u102 102),(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨(R Z2663 u116 116),(R Z7840 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3708⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z4064,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u84 Z1008 84),(R Z5262 u102 102),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1993 7),Z6731,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u1 Z402 1),(R Z4386 u93 93),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1203 u20 20),Z5408,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2241,Z6971,Z2241,Z2241⟩,Z3319⟩,⟨⟨(R u108 (R u92 Z588 92) 108),(R Z4740 u102 102),(R u108 (R u92 Z588 92) 108),(R u108 (R u92 Z588 92) 108)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z5560 u93 93),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R u57 Z2509 57),(R Z7270 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3531⟩,⟨⟨Z811,Z4958,Z811,Z811⟩,⟨(R u65 Z1704 65),(R Z5736 u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2757,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3799,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z827 1),(R Z4972 u93 93),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1732,(R Z5743 u102 102),Z1732,Z1732⟩,(R Z2767 u125 125)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4082 u106 106),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1032,(R Z5268 u106 106),Z1032,Z1032⟩,⟨(R u71 Z2010 71),Z6745,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u65 Z422 65),(R Z4410 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1210,(R (R Z5421 u93 93) u106 106),Z1210,Z1210⟩,⟨(R u108 (R u100 Z2277 100) 108),Z7038,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,Z3326⟩,⟨⟨Z620,(R Z4773 u102 102),Z620,Z620⟩,⟨(R u92 (R u84 Z1438 84) 92),(R Z5567 u93 93),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R u57 Z2525 57),(R Z7281 u116 116),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3840,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z882,(R Z5009 u102 102),Z882,Z882⟩,⟨(R u100 Z1799 100),(R Z5768 u106 106),(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z2837⟩,⟨⟨(R u7 Z304 7),(R Z4211 u102 102),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1082,Z5295,Z1082,Z1082⟩,⟨(R u100 Z2073 100),Z6797,(R u100 Z2073 100),(R u100 Z2073 100)⟩,(R u57 Z3034 57)⟩,⟨⟨Z462,(R Z4540 u102 102),Z462,Z462⟩,⟨Z1235,(R Z5466 u106 106),Z1235,Z1235⟩,⟨(R (R Z2346 u110 110) u125 125),Z7079,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3380⟩,⟨⟨Z680,(R Z4823 u93 93),Z680,Z680⟩,⟨Z1554,(R Z5611 u106 106),Z1554,Z1554⟩,⟨(R Z2584 u58 58),Z7416,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3974,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z908,Z5034,Z908,Z908⟩,⟨Z1879,Z5790,Z1879,Z1879⟩,(R u127 Z2866 127)⟩,⟨⟨(R u71 Z332 71),Z4286,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1128,(R Z5364 u102 102),Z1128,Z1128⟩,⟨(R u121 Z2126 121),Z6889,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3203 126)⟩,⟨⟨Z512,(R Z4576 u106 106),Z512,Z512⟩,⟨(R (R Z1312 u28 28) u58 58),Z5496,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2423,Z7158,Z2423,Z2423⟩,Z3441⟩,⟨⟨(R u7 Z719 7),(R Z4863 u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5635,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2635,Z7622,Z2635,Z2635⟩,Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4022,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z950 84),(R (R Z5225 u93 93) u106 106),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1931,Z5833,Z1931,Z1931⟩,(R Z2925 u116 116)⟩,⟨⟨(R u71 Z365 71),Z4338,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1167 71),Z5384,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 Z2219 108),Z6918,(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4634,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u92 Z1375 92),(R (R Z5542 u93 93) u106 106),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u46 Z2469 46),Z7208,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3501⟩,⟨⟨Z797,Z4901,Z797,Z797⟩,⟨(R u1 Z1666 1),(R Z5723 u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2671,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3806,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z845 65),(R Z4981 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1754 100),(R Z5750 u102 102),(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u126 Z2800 126)⟩,⟨⟨Z267,Z4088,Z267,Z267⟩,⟨Z1046,(R Z5272 u106 106),Z1046,Z1046⟩,⟨(R u71 Z2018 71),Z6752,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u65 Z430 65),(R Z4432 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1217,Z5434,Z1217,Z1217⟩,⟨(R u108 (R Z2291 u106 106) 108),Z7044,(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,Z3337⟩,⟨⟨(R (R Z646 u79 79) u93 93),Z4782,(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨Z1461,(R (R Z5598 u102 102) u106 106),Z1461,Z1461⟩,⟨(R u121 Z2542 121),Z7295,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3860,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z887 u20 20),(R Z5014 u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u100 Z1845 100),(R Z5772 u106 106),(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R Z2851 u63 63)⟩,⟨⟨(R u7 Z314 7),Z4239,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1103,Z5324,Z1103,Z1103⟩,⟨(R Z2080 u102 102),Z6813,(R Z2080 u102 102),(R Z2080 u102 102)⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨Z483,(R Z4548 u102 102),Z483,Z483⟩,⟨(R u57 Z1248 57),(R Z5470 u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z7100,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3386⟩,⟨⟨Z692,Z4835,Z692,Z692⟩,⟨Z1564,(R Z5615 u106 106),Z1564,Z1564⟩,⟨(R Z2608 u116 116),(R Z7421 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3986,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z917,Z5044,Z917,Z917⟩,⟨Z1908,Z5802,Z1908,Z1908⟩,Z2878⟩,⟨⟨(R u7 Z337 7),Z4300,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1137 7),(R Z5368 u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u46 Z2143 46),Z6894,(R u46 Z2143 46),(R u46 Z2143 46)⟩,(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩,⟨⟨Z519,(R Z4582 u106 106),Z519,Z519⟩,⟨Z1339,(R Z5513 u93 93),Z1339,Z1339⟩,⟨Z2428,Z7175,Z2428,Z2428⟩,Z3447⟩,⟨⟨(R u7 Z725 7),Z4870,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u92 Z1637 92),(R (R Z5709 u102 102) u106 106),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨Z2656,(R Z7665 u116 116),Z2656,Z2656⟩,Z3689⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4032,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z997 84),(R Z5236 u102 102),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1977,Z5958,Z1977,Z1977⟩,(R Z2929 u116 116)⟩,⟨⟨(R u71 Z369 71),Z4350,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1174 71),Z5392,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 Z2224 108),Z6923,(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R u126 Z3301 126)⟩,⟨⟨Z577,Z4651,Z577,Z577⟩,⟨Z1385,(R (R Z5546 u93 93) u106 106),Z1385,Z1385⟩,⟨(R u108 Z2487 108),Z7224,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3517⟩,⟨⟨Z802,(R Z4941 u102 102),Z802,Z802⟩,⟨(R u65 Z1692 65),(R Z5728 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2735,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3823,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z853 65),Z4988,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1782,(R Z5758 u106 106),Z1782,Z1782⟩,(R u126 Z2813 126)⟩,⟨⟨Z285,Z4108,Z285,Z285⟩,⟨(R Z1070 u93 93),Z5277,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2023 71),Z6761,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z443,(R (R Z4514 u102 102) u106 106),Z443,Z443⟩,⟨Z1222,(R Z5457 u102 102),Z1222,Z1222⟩,⟨(R u46 Z2304 46),Z7054,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3352⟩,⟨⟨Z652,Z4796,Z652,Z652⟩,⟨(R u126 Z1539 126),(R Z5602 u102 102),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u121 Z2550 121),Z7320,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3579⟩⟩,⟨⟨⟨Z35,Z3864,Z35,Z35⟩,⟨(R u84 Z894 84),(R Z5018 u106 106),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u100 Z1851 100),(R Z5777 u106 106),(R u100 Z1851 100),(R u100 Z1851 100)⟩,Z2855⟩,⟨⟨(R u71 Z318 71),(R Z4260 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1109,(R Z5333 u93 93),Z1109,Z1109⟩,⟨(R u57 Z2091 57),Z6849,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u121 Z3059 121)⟩,⟨⟨(R Z490 u106 106),(R Z4562 u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u121 Z1270 121),Z5478,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z7109,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3422⟩,⟨⟨(R Z702 u110 110),(R Z4853 u102 102),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R Z1579 u63 63),Z5622,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2617,(R Z7488 u116 116),Z2617,Z2617⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3996 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z940 u20 20),Z5200,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1919 u102 102),Z5818,(R Z1919 u102 102),(R Z1919 u102 102)⟩,Z2897⟩,⟨⟨(R u7 Z341 7),(R Z4316 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1145 7),(R Z5373 u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2200,(R Z6899 u116 116),Z2200,Z2200⟩,(R u127 Z3255 127)⟩,⟨⟨Z543,Z4594,Z543,Z543⟩,⟨Z1358,(R (R Z5533 u93 93) u102 102),Z1358,Z1358⟩,⟨(R u127 Z2435 127),Z7189,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3472⟩,⟨⟨Z770,Z4879,Z770,Z770⟩,⟨(R u92 Z1644 92),(R (R Z5713 u102 102) u106 106),(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R Z2660 u116 116),(R Z7821 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3703⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4058,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z1002 84),(R Z5259 u102 102),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1987 7),Z6298,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u1 Z389 1),(R (R Z4380 u93 93) u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1191,Z5403,Z1191,Z1191⟩,⟨Z2232,Z6950,Z2232,Z2232⟩,(R u126 Z3306 126)⟩,⟨⟨(R u108 Z581 108),Z4683,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u92 (R u84 Z1422 84) 92),(R Z5553 u93 93),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R u108 Z2499 108),Z7232,(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3524⟩,⟨⟨(R Z807 u79 79),Z4949,(R Z807 u79 79),(R Z807 u79 79)⟩,⟨(R u65 Z1700 65),(R Z5733 u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R Z2744 u54 54) u61 61),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z864,(R Z5005 u102 102),Z864,Z864⟩,⟨(R Z1790 u36 36),(R Z5763 u106 106),(R Z1790 u36 36),(R Z1790 u36 36)⟩,Z2826⟩,⟨⟨(R Z295 u102 102),Z4196,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1075 u93 93),Z5289,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R Z2053 u36 36),Z6784,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u57 Z3021 57)⟩,⟨⟨Z454,(R Z4524 u102 102),Z454,Z454⟩,⟨(R u84 Z1226 84),(R Z5461 u102 102),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2336,Z7069,Z2336,Z2336⟩,Z3359⟩,⟨⟨Z657,(R (R Z4816 u93 93) u106 106),Z657,Z657⟩,⟨(R u126 Z1545 126),(R Z5606 u102 102),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2564,Z7334,Z2564,Z2564⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3881,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z903 84),Z5029,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z5783 u106 106),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,(R u127 Z2860 127)⟩,⟨⟨(R u71 Z325 71),(R Z4276 u106 106),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1124,Z5344,Z1124,Z1124⟩,⟨Z2105,Z6885,Z2105,Z2105⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨Z497,(R Z4567 u106 106),Z497,Z497⟩,⟨(R Z1282 u93 93),Z5484,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2401,Z7146,Z2401,Z2401⟩,Z3428⟩,⟨⟨(R u7 Z710 7),(R Z4857 u102 102),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1600 u79 79) u93 93),Z5628,(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨Z2626,Z7613,Z2626,Z2626⟩,Z3647⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4008 u102 102),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z944 84),(R Z5211 u102 102),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1925,Z5823,Z1925,Z1925⟩,Z2908⟩,⟨⟨(R u71 Z361 71),(R Z4328 u102 102),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1158 71),(R Z5377 u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2212 u44 44),Z6904,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨Z547,Z4626,Z547,Z547⟩,⟨(R u92 Z1368 92),(R (R Z5537 u93 93) u102 102),(R u92 Z1368 92),(R u92 Z1368 92)⟩,⟨(R u127 Z2444 127),Z7199,(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3493⟩,⟨⟨Z779,Z4891,Z779,Z779⟩,⟨Z1652,(R Z5719 u102 102),Z1652,Z1652⟩,⟨(R Z2664 u116 116),(R Z7842 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4068 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u92 (R u84 Z1010 84) 92),(R Z5263 u102 102),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R u7 Z1995 7),Z6733,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u1 Z405 1),(R Z4392 u93 93),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1205 u20 20),Z5409,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z7020 u116 116),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,Z3321⟩,⟨⟨(R u108 (R u92 Z591 92) 108),(R Z4741 u106 106),(R u108 (R u92 Z591 92) 108),(R u108 (R u92 Z591 92) 108)⟩,⟨(R u92 (R u84 Z1431 84) 92),(R Z5561 u93 93),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R u57 Z2512 57),Z7273,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3545⟩,⟨⟨(R u1 Z814 1),Z4959,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1712,(R Z5738 u102 102),Z1712,Z1712⟩,Z2758,Z3784⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27448 ok27448)
