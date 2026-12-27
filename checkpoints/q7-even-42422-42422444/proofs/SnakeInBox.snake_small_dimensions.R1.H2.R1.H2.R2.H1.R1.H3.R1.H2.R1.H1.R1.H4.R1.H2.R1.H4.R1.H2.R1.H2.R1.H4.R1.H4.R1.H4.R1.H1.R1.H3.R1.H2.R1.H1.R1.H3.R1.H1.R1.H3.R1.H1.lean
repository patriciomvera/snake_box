import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s35846 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359063) (lf 90117) (lf 90117)) (node (lf 30239724199971) (lf 14362001480) (lf 30239724199971) (lf 30239724199971)) (node (lf 1035945575395639430) (lf 112157702848584) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 56631493189671) (lf 972859988789870612) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 9195012228) (lf 12886040640) (lf 9195012228) (lf 9195012228)) (node (lf 1062944631225090188) (lf 864776895194464284) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5302214727) (lf 1026943867859796064) (lf 5302214727) (lf 5302214727)) (node (lf 131407411994799) (lf 6789149499130388987926) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14026940553) (lf 136348770959432) (lf 14026940553) (lf 14026940553)) (node (lf 34638441930791) (lf 819749697698054188) (lf 34638441930791) (lf 34638441930791)) (node (lf 1761367) (lf 5903651732698609958920) (lf 1761367) (lf 1761367)) (node (lf 925793) (lf 6494001601647080685604) (lf 925793) (lf 925793))) (node (node (lf 2214846487) (lf 98967589650476) (lf 2214846487) (lf 2214846487)) (node (lf 35738356162593) (lf 8264979114614571089974) (lf 35738356162593) (lf 35738356162593)) (node (lf 14832853149) (lf 720652908340871180) (lf 14832853149) (lf 14832853149)) (node (lf 3457321) (lf 7969822198936891752496) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1597573) (lf 3539301) (lf 1597573) (lf 1597573)) (node (lf 22542605918217) (lf 117661971955796) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 123152819290184) (lf 1663051) (lf 1663051)) (node (lf 131407143526567) (lf 891800691847462932) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 81000834017446539126980612) (lf 15704580202) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11745452199) (lf 1008900880973791272) (lf 11745452199) (lf 11745452199)) (node (lf 62127843434569) (lf 134703328296980) (lf 62127843434569) (lf 62127843434569)) (node (lf 1666396739890462770) (lf 7969930271034297679894) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 945853788618670227) (lf 1053965467436007520) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 828762948696850582) (lf 8043744281021662281772) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 14430134423) (lf 7969714090555602108424) (lf 14430134423) (lf 14430134423)) (node (lf 3260681) (lf 7305739405685070168100) (lf 3260681) (lf 3260681))) (node (node (lf 123708011454609) (lf 102266661453876) (lf 123708011454609) (lf 123708011454609)) (node (lf 13356277955) (lf 963870383332311094) (lf 13356277955) (lf 13356277955)) (node (lf 123159933796558) (lf 6051225687487578062860) (lf 123159933796558) (lf 123159933796558)) (node (lf 3391797) (lf 7674737348549831868472) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1409392645) (lf 3441009) (lf 1409392645) (lf 1409392645)) (node (lf 129204361732267) (lf 126458467762266) (lf 129204361732267) (lf 129204361732267)) (node (lf 44535388921869) (lf 9150593979034708475980) (lf 44535388921869) (lf 44535388921869)) (node (lf 1630363545429098570) (lf 936839987327189012) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 253963) (lf 102263909990440) (lf 253963) (lf 253963)) (node (lf 864788446912544912) (lf 105557948629032) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123159329734800) (lf 5903588682303826657288) (lf 123159329734800) (lf 123159329734800)) (node (lf 2023543) (lf 7674674281662374150170) (lf 2023543) (lf 2023543))) (node (node (lf 1269787) (lf 10469310492) (lf 1269787) (lf 1269787)) (node (lf 11511056563710617616424) (lf 837768494254080052) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 66526963769417) (lf 7674593206973476683784) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195157) (lf 7453277330577507614758) (lf 3195157) (lf 3195157))) (node (node (lf 11476983971) (lf 112162400469046) (lf 11476983971) (lf 11476983971)) (node (lf 55531042086981) (lf 918836586081779770) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859683) (lf 7674566187574735667212) (lf 1859683) (lf 1859683)) (node (lf 3547567) (lf 7969903274725300846660) (lf 3547567) (lf 3547567)))) (node (node (node (lf 581639) (lf 3416479) (lf 581639) (lf 581639)) (node (lf 1351106279510458404) (lf 16643981424) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 130306155323589) (lf 981902374027870294) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726061) (lf 936856480001851412) (lf 15906726061) (lf 15906726061))) (node (node (lf 1140957193) (lf 98965375549492) (lf 1140957193) (lf 1140957193)) (node (lf 12282388643) (lf 1008922871206674472) (lf 12282388643) (lf 12282388643)) (node (lf 8043744303020015894674) (lf 882780298318872584) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577650871) (lf 7305676353091263610912) (lf 16577650871) (lf 16577650871))) (node (node (lf 18143888236565) (lf 11543085096) (lf 18143888236565) (lf 18143888236565)) (node (lf 12550815898) (lf 8265105214304626065460) (lf 12550815898) (lf 12550815898)) (node (lf 190221619183642) (lf 7674674271766769500168) (lf 190221619183642) (lf 190221619183642)) (node (lf 3440925) (lf 7969885243834116915238) (lf 3440925) (lf 3440925))) (node (node (lf 99517413499043) (lf 125356808634426) (lf 99517413499043) (lf 99517413499043)) (node (lf 1026937276964839556) (lf 8634031095177303195712) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 195719848542276) (lf 7969786150348663422988) (lf 195719848542276) (lf 195719848542276)) (lf 3293515)))) (node (node (node (node (lf 155655) (lf 3359067) (lf 155655) (lf 155655)) (node (lf 88859811120685952352403462) (lf 15435874376) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166964805) (lf 116555749425224) (lf 48933166964805) (lf 48933166964805)) (node (lf 13208400242012121219110) (lf 828746997589819412) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 106507) (lf 13691347020) (lf 106507) (lf 106507)) (node (lf 3288719399) (lf 7896161312436369653788) (lf 3288719399) (lf 3288719399)) (node (lf 14027448519) (lf 1053965465624068192) (lf 14027448519) (lf 14027448519)) (node (lf 16040911023) (lf 7674638250666331865110) (lf 16040911023) (lf 16040911023))) (node (node (lf 7674638256168252833928) (lf 1117004867103031372) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 30239992635415) (lf 7822284272944942678060) (lf 30239992635415) (lf 30239992635415)) (node (lf 12618104419557713788998) (lf 6789095448238279049224) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3187075) (lf 7674593222366639472676) (lf 3187075) (lf 3187075))) (node (node (lf 4228112407) (lf 11543314476) (lf 4228112407) (lf 4228112407)) (node (lf 106115288670369) (lf 8043645207327418089526) (lf 106115288670369) (lf 106115288670369)) (node (lf 14832804045) (lf 792710503452540940) (lf 14832804045) (lf 14832804045)) (node (lf 3244331) (lf 7969876242132420296752) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1204363) (lf 3457383) (lf 1204363) (lf 1204363)) (node (lf 31339370061861) (lf 126458065109076) (lf 31339370061861) (lf 31339370061861)) (node (lf 99740291179273090748661770) (lf 126451354222664) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407143297191) (lf 765702099425329172) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112710479126669) (lf 16644104312) (lf 112710479126669) (lf 112710479126669)) (node (lf 1450033) (lf 864790088797028392) (lf 1450033) (lf 1450033)) (node (lf 62128917192781) (lf 1103490771363348516) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007219) (lf 6789122479731647971354) (lf 2007219) (lf 2007219))) (node (node (lf 10182981059645083369476) (lf 1117015862219309152) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1107986125593821334) (lf 9150566939844758159404) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16577650839) (lf 6789140484234552836104) (lf 16577650839) (lf 16577650839)) (node (lf 3195149) (lf 7674728330355460833316) (lf 3195149) (lf 3195149))) (node (node (lf 1008911880453062800) (lf 116560312827956) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 13624729795) (lf 1008906379606097974) (lf 13624729795) (lf 13624729795)) (node (lf 6510223393) (lf 693631312589963276) (lf 6510223393) (lf 6510223393)) (node (lf 3522869) (lf 7969930289725995352120) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630683653) (lf 3391859) (lf 4630683653) (lf 4630683653)) (node (lf 129205167055019) (lf 125359358771296) (lf 129205167055019) (lf 129205167055019)) (node (lf 1495239061920104460) (lf 8265105231896812109908) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 131407546245323) (lf 972870983906312212) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 81605370723245044590002182) (lf 119856096297000) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105564995944592) (lf 112155286896680) (lf 105564995944592) (lf 105564995944592)) (node (lf 6107619411) (lf 7231754255613330292744) (lf 6107619411) (lf 6107619411)) (node (lf 7986798679) (lf 7674737332057157451802) (lf 7986798679) (lf 7986798679))) (node (node (lf 85232590831888008332066826) (lf 105563585773596) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 136902151184567) (lf 8633941016587685855284) (lf 136902151184567) (lf 136902151184567)) (node (lf 123709622509781) (lf 7305676339897124077576) (lf 123709622509781) (lf 123709622509781)) (node (lf 3162391) (lf 7231952430489609371686) (lf 3162391) (lf 3162391))) (node (node (lf 15235113123) (lf 123157516910646) (lf 15235113123) (lf 15235113123)) (node (lf 117111747289283) (lf 1035930176393625658) (lf 117111747289283) (lf 117111747289283)) (node (lf 6913024035) (lf 7969732107153134878732) (lf 6913024035) (lf 6913024035)) (lf 3162439))) (node (node (node (lf 1630343) (lf 117656804573195) (lf 1630343) (lf 1630343)) (node (lf 97318390292621) (lf 1026906483658653724) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793800333) (lf 9150593984532266614870) (lf 121509793800333) (lf 121509793800333)) (node (lf 1067481769849749676) (lf 936859778536783892) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 2214731785) (lf 100064618741814) (lf 2214731785) (lf 2214731785)) (node (lf 6863008549520194945170) (lf 1117010363385823272) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1531272257522516036) (lf 972852292208459784) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 136905775325369) (lf 7305739403486046912544) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1279038238836817932) (lf 12885426216) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 35738356244535) (lf 8486484157588052852788) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832853195) (lf 972852292208803848) (lf 14832853195) (lf 14832853195)) (node (lf 3244321) (lf 6789194546121779052586) (lf 3244321) (lf 3244321))) (node (node (lf 125906229502117) (lf 12885491776) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630151028807) (lf 9150548936441364922432) (lf 56630151028807) (lf 56630151028807)) (node (lf 195719848296484) (lf 7674674273965792755724) (lf 195719848296484) (lf 195719848296484)) (lf 3457357)))) (node (node (node (node (lf 286739) (lf 3490139) (lf 286739) (lf 286739)) (node (lf 127005875364007) (lf 116561923440716) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933166964745) (lf 1035945568885194824) (lf 48933166964745) (lf 48933166964745)) (node (lf 15504007335) (lf 936833390257324052) (lf 15504007335) (lf 15504007335))) (node (node (lf 1155211) (lf 14362435670) (lf 1155211) (lf 1155211)) (node (lf 4228243499) (lf 1008892085954936860) (lf 4228243499) (lf 4228243499)) (node (lf 1695947) (lf 1117021358502314090) (lf 1695947) (lf 1695947)) (node (lf 62129856716849) (lf 7674674279463350894614) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1812127763) (lf 117656804786262) (lf 1812127763) (lf 1812127763)) (node (lf 93696104730989123407855654) (lf 963864884029227052) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441748119) (lf 7969687068957837836296) (lf 119311441748119) (lf 119311441748119)) (node (lf 3260675) (lf 7969759141945038684196) (lf 3260675) (lf 3260675))) (node (node (lf 10625612834976808796176) (lf 119858310889516) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115221553312) (lf 1008906378532159542) (lf 106115221553312) (lf 106115221553312)) (node (lf 15101288663) (lf 891789696731086860) (lf 15101288663) (lf 15101288663)) (node (lf 3457325) (lf 7969930285327948841008) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597587) (lf 3457387) (lf 1597587) (lf 1597587)) (node (lf 10920724719606218145828) (lf 123159664394326) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 129206509461699) (lf 954875278705459276) (lf 129206509461699) (lf 129206509461699)) (node (lf 16644882660) (lf 891802890870751252) (lf 16644882660) (lf 16644882660))) (node (node (lf 112711552966797) (lf 963856091493089308) (lf 112711552966797) (lf 112711552966797)) (node (lf 62126769446957) (lf 98963563118632) (lf 62126769446957) (lf 62126769446957)) (node (lf 101553901350691461298454544) (lf 1103490772705525816) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1859795) (lf 7674566195271317061658) (lf 1859795) (lf 1859795))) (node (node (lf 10256777044238822162438) (lf 126451354222603) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 66524279136309) (lf 1026915280557473836) (lf 66524279136309) (lf 66524279136309)) (node (lf 48934106603593) (lf 7674584199774221926408) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326221) (lf 7969885242734605287460) (lf 3326221) (lf 3326221))) (node (node (lf 2885984291) (lf 125356405981236) (lf 2885984291) (lf 2885984291)) (node (lf 15235375299) (lf 1116992771199991862) (lf 15235375299) (lf 15235375299)) (node (lf 15101272273) (lf 7969687071156861091852) (lf 15101272273) (lf 15101272273)) (node (lf 3391803) (lf 936856480001851454) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074117765) (lf 3252619) (lf 11074117765) (lf 11074117765)) (node (lf 8633913991695816810634) (lf 136354475212896) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 130306155323595) (lf 981901274516242516) (lf 130306155323595) (lf 130306155323595)) (node (lf 129207851638955) (lf 882806686598234132) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1695889) (lf 128652189450280) (lf 1695889) (lf 1695889)) (node (lf 3557187619) (lf 125351037042728) (lf 3557187619) (lf 3557187619)) (node (lf 14698586323) (lf 675614712372822024) (lf 14698586323) (lf 14698586323)) (node (lf 16712130791) (lf 6125057710773940551712) (lf 16712130791) (lf 16712130791))) (node (node (lf 120409073885339) (lf 117658213859356) (lf 120409073885339) (lf 120409073885339)) (node (lf 136352328261814) (lf 963869282075738164) (lf 136352328261814) (lf 136352328261814)) (node (lf 1117015867454570708) (lf 7231916385199915925512) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3293463) (lf 7969822193439333613606) (lf 3293463) (lf 3293463))) (node (node (lf 29140078338083) (lf 136351656640566) (lf 29140078338083) (lf 29140078338083)) (node (lf 117111747289221) (lf 1008911876090298432) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369789603) (lf 6789167508031340363788) (lf 15369789603) (lf 15369789603)) (lf 3293511))) (node (node (node (lf 9740061023700435124228) (lf 1105960) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 130303739125901) (lf 7822194192156302082076) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707800064226900869260) (lf 1117010363386036310) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856897071) (lf 6051225692985136201750) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 5436088337) (lf 102263910432826) (lf 5436088337) (lf 5436088337)) (node (lf 1387137825643986964) (lf 1026943867054456872) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 119311307530437) (lf 6124994647185017716744) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007261) (lf 936836688792502304) (lf 2007261) (lf 2007261))) (node (node (lf 121506572230797) (lf 14362001448) (lf 121506572230797) (lf 121506572230797)) (node (lf 34638576148511) (lf 8486511179185817124916) (lf 34638576148511) (lf 34638576148511)) (node (lf 14698569931) (lf 7453376393276635529224) (lf 14698569931) (lf 14698569931)) (node (lf 3309861) (lf 7453313361573549899818) (lf 3309861) (lf 3309861))) (node (node (lf 1026919682631049378) (lf 123158187999296) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 98531217821732469624815622) (lf 8412724209487914467392) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 130307497681061) (lf 7969876222341210996748) (lf 130307497681061) (lf 130307497681061)) (lf 3244369)))) (node (node (node (node (lf 1106053) (lf 3391845) (lf 1106053) (lf 1106053)) (node (lf 1035927981531652230) (lf 126457528238156) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 48933703852041) (lf 119854284357704) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577781959) (lf 765699900402040852) (lf 16577781959) (lf 16577781959))) (node (node (lf 1155085) (lf 15301927012) (lf 1155085) (lf 1155085)) (node (lf 7449600047) (lf 837764092583575592) (lf 7449600047) (lf 7449600047)) (node (lf 1958095) (lf 1103500665089097736) (lf 1958095) (lf 1958095)) (node (lf 974899) (lf 7969876227838769135638) (lf 974899) (lf 974899))) (node (node (lf 12013723795) (lf 119856096477274) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669479) (lf 9150503889449974857772) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415303) (lf 6789122469836043321352) (lf 135804250415303) (lf 135804250415303)) (node (lf 3383707) (lf 7453277329477995986980) (lf 3383707) (lf 3383707))) (node (node (lf 10625756967207516209168) (lf 128654404042796) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 5033730115) (lf 9150503894947532996662) (lf 5033730115) (lf 5033730115)) (node (lf 1843407) (lf 1071933684510261260) (lf 1843407) (lf 1843407)) (node (lf 3244337) (lf 7305793459875714990136) (lf 3244337) (lf 3244337)))) (node (node (node (lf 872488965) (lf 3285391) (lf 872488965) (lf 872488965)) (node (lf 90067113590792198824411146) (lf 14362214486) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8634058123378647646346) (lf 981896876469731404) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2031846) (lf 792724797103849492) (lf 2031846) (lf 2031846))) (node (node (lf 7527046286980976582794) (lf 1116978478823964700) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 91882494649641645491191824) (lf 100063074762792) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1008921229322190992) (lf 1103496271203270726) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2040053) (lf 7305658335394219212826) (lf 2040053) (lf 2040053))) (node (node (lf 100065692762246) (lf 128652189499498) (lf 100065692762246) (lf 100065692762246)) (node (lf 35737953542185) (lf 8043600170231632674868) (lf 35737953542185) (lf 35737953542185)) (node (lf 66526426882121) (lf 6789149491433807593480) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260687) (lf 7969759143044550311974) (lf 3260687) (lf 3260687))) (node (node (lf 11208532131) (lf 136351522422836) (lf 11208532131) (lf 11208532131)) (node (lf 55531042021443) (lf 981886979388538938) (lf 55531042021443) (lf 55531042021443)) (node (lf 123709890961569) (lf 6789122472035066576908) (lf 123709890961569) (lf 123709890961569)) (node (lf 3244351) (lf 972891874627551294) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1105927) (lf 3473785) (lf 1105927) (lf 1105927)) (node (lf 26941055131685) (lf 15435956326) (lf 26941055131685) (lf 26941055131685)) (node (lf 112713566560397) (lf 1053958868554301524) (lf 112713566560397) (lf 112713566560397)) (node (lf 1062978719843958954) (lf 114354578505748) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1695879) (lf 94567329038380) (lf 1695879) (lf 1695879)) (node (lf 12550840499) (lf 1008918473160097832) (lf 12550840499) (lf 12550840499)) (node (lf 14430134467) (lf 747672307484491784) (lf 14430134467) (lf 14430134467)) (node (lf 2023639) (lf 6494001599448057430048) (lf 2023639) (lf 2023639))) (node (node (lf 981886983818403978) (lf 126454307012636) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1414164371814629402) (lf 918833287546896436) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 136354476007636) (lf 7969786148149640167432) (lf 136354476007636) (lf 136354476007636)) (node (lf 3244315) (lf 7674728331454972461094) (lf 3244315) (lf 3244315))) (node (node (lf 55528894308389) (lf 116560715481146) (lf 55528894308389) (lf 55528894308389)) (node (lf 954875284410613892) (lf 918839884616663104) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15772442819) (lf 7969759128750899150860) (lf 15772442819) (lf 15772442819)) (lf 3490121))) (node (node (node (lf 9740205152083120300038) (lf 12080734260) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 130303739076749) (lf 8633850931400998748188) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695823) (lf 1035947768579670106) (lf 1695823) (lf 1695823)) (node (lf 13503521126143398363182) (lf 6125057705276382412822) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 11879456909) (lf 116557561364552) (lf 11879456909) (lf 11879456909)) (node (lf 134152768102578) (lf 8264952087519248678956) (lf 134152768102578) (lf 134152768102578)) (node (lf 1098999269854716114) (lf 7231799291609604079624) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 2015470) (lf 7674737335355692335136) (lf 2015470) (lf 2015470))) (node (node (lf 990879889489084556) (lf 15435874344) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11732412989545260630046) (lf 1035926877858742324) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 990912328639266970) (lf 7969930263337716285448) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3260711) (lf 8781587021274110623786) (lf 3260711) (lf 3260711))) (node (node (lf 1026919682631049348) (lf 12885819456) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 127008023044291) (lf 1026926275673751616) (lf 127008023044291) (lf 127008023044291)) (node (lf 15369543845) (lf 8781587004781436207116) (lf 15369543845) (lf 15369543845)) (lf 3424597))))) (node (node (node (node (node (lf 155653) (lf 3424599) (lf 155653) (lf 155653)) (node (lf 88858040197222780681601030) (lf 14630469704) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1035945575865442438) (lf 1117004865827602504) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 61029808136231) (lf 738675003700232212) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 9664798854) (lf 1105992) (lf 9664798854) (lf 9664798854)) (node (lf 1062946280693858444) (lf 8043645193033766928412) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449731147) (lf 9150612004428334268512) (lf 7449731147) (lf 7449731147)) (node (lf 16040943823) (lf 7305658333195195957270) (lf 16040943823) (lf 16040943823))) (node (node (lf 11879587985) (lf 981896878281670732) (lf 11879587985) (lf 11879587985)) (node (lf 31339772698647) (lf 9150404810258172526636) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106488855) (lf 6125012661583527231496) (lf 48934106488855) (lf 48934106488855)) (node (lf 925761) (lf 6789149506826970382372) (lf 925761) (lf 925761))) (node (node (lf 4228128799) (lf 100067101294636) (lf 4228128799) (lf 4228128799)) (node (lf 4362592289) (lf 837769593765707830) (lf 4362592289) (lf 4362592289)) (node (lf 15101305045) (lf 738667307118788620) (lf 15101305045) (lf 15101305045)) (node (lf 3522857) (lf 891809487940730928) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1204359) (lf 3359079) (lf 1204359) (lf 1204359)) (node (lf 31339370061863) (lf 119860995244116) (lf 31339370061863) (lf 31339370061863)) (node (lf 58829174317131) (lf 1117015860944044104) (lf 58829174317131) (lf 58829174317131)) (node (lf 127008828350631) (lf 936836688792256532) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 81000834017453136196747268) (lf 15704612970) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16040452267) (lf 1053936877918584872) (lf 16040452267) (lf 16040452267)) (node (lf 62128917192783) (lf 1103490770423824406) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023669) (lf 6051252716781923729434) (lf 2023669) (lf 2023669))) (node (node (lf 46732801187861) (lf 123154362925152) (lf 46732801187861) (lf 46732801187861)) (node (lf 1107986675685277862) (lf 8265105209906579554348) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 118211661586583) (lf 6125057697579801018376) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293449) (lf 7674674287159932289060) (lf 3293449) (lf 3293449))) (node (node (lf 105563922071696) (lf 105565196386356) (lf 105563922071696) (lf 105563922071696)) (node (lf 13624713411) (lf 8265123229802647207990) (lf 13624713411) (lf 13624713411)) (node (lf 1843297) (lf 6125012663782550487052) (lf 1843297) (lf 1843297)) (node (lf 3424565) (lf 7969885253729721565240) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483134469) (lf 3457393) (lf 2483134469) (lf 2483134469)) (node (lf 102815948431523) (lf 128657491050586) (lf 102815948431523) (lf 102815948431523)) (node (lf 42336231399437) (lf 1035940071998275660) (lf 42336231399437) (lf 42336231399437)) (node (lf 1630363545429098538) (lf 972868784883023892) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 385055) (lf 9328721960) (lf 385055) (lf 385055)) (node (lf 105564995961004) (lf 981890277923356712) (lf 105564995961004) (lf 105564995961004)) (node (lf 1728595) (lf 6051162634893771505672) (lf 1728595) (lf 1728595)) (node (lf 8121147495) (lf 7969822186842263846938) (lf 8121147495) (lf 8121147495))) (node (node (lf 50031738724379) (lf 94568469331996) (lf 50031738724379) (lf 50031738724379)) (node (lf 11511308769138242388008) (lf 864790089333997620) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 103972048137830297584173128) (lf 7969741112153366380552) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 3227925) (lf 7674638259462424887334) (lf 3227925) (lf 3227925))) (node (node (lf 12013854883) (lf 116560447045686) (lf 12013854883) (lf 12013854883)) (node (lf 55531042021381) (lf 954865383100809274) (lf 55531042021381) (lf 55531042021381)) (node (lf 6913040483) (lf 7969714092754625363980) (lf 6913040483) (lf 6913040483)) (node (lf 3195205) (lf 7969930296323065118788) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1122439) (lf 3383707) (lf 1122439) (lf 1122439)) (node (lf 1351104630041640972) (lf 774704900767809564) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 114912724033677) (lf 9150566962934502342742) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906676941) (lf 972885277557686292) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214731789) (lf 1116991671687872519) (lf 2214731789) (lf 2214731789)) (node (lf 12282388627) (lf 1026937269984591912) (lf 12282388627) (lf 12282388627)) (node (lf 1744981) (lf 891787497707831304) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 6789194540624220913696) (lf 2039929) (lf 2039929))) (node (node (lf 18143888236557) (lf 12080021544) (lf 18143888236557) (lf 18143888236557)) (node (lf 12550750362) (lf 963869283820683316) (lf 12550750362) (lf 12550750362)) (node (lf 190221619118106) (lf 7969822176946659196936) (lf 190221619118106) (lf 190221619118106)) (node (lf 3490077) (lf 8781541983078813581350) (lf 3490077) (lf 3490077))) (node (node (lf 125905692565667) (lf 126456320278586) (lf 125905692565667) (lf 125905692565667)) (node (lf 1630279) (lf 9150539929242110165056) (lf 1630279) (lf 1630279)) (node (lf 195719848542244) (lf 7231952416195958210572) (lf 195719848542244) (lf 195719848542244)) (lf 3342667)))) (node (node (node (node (lf 155659) (lf 3391835) (lf 155659) (lf 155659)) (node (lf 100617059360931) (lf 15704342600) (lf 100617059360931) (lf 100617059360931)) (node (lf 40136939708425) (lf 1117009263874179144) (lf 40136939708425) (lf 40136939708425)) (node (lf 13208400242012120989734) (lf 84666556301332) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 221195) (lf 14228185172) (lf 221195) (lf 221195)) (node (lf 4228259887) (lf 8043735265026314502172) (lf 4228259887) (lf 4228259887)) (node (lf 1712335) (lf 9150639026026098540640) (lf 1712335) (lf 1712335)) (node (lf 1076488969238724782) (lf 7969786155846221561878) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1204243) (lf 963886877550231636) (lf 1204243) (lf 1204243)) (node (lf 34638307581975) (lf 7896071249239915102252) (lf 34638307581975) (lf 34638307581975)) (node (lf 12618104419557713788950) (lf 693629113566707720) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3195139) (lf 7969741127546529169444) (lf 3195139) (lf 3195139))) (node (node (lf 1318945) (lf 112161729380396) (lf 1318945) (lf 1318945)) (node (lf 12953518256) (lf 864791191529979958) (lf 12953518256) (lf 12953518256)) (node (lf 14832803997) (lf 828739301008375820) (lf 14832803997) (lf 14832803997)) (node (lf 3260715) (lf 7674737344151785357360) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1335435) (lf 3359083) (lf 1335435) (lf 1335435)) (node (lf 26940786647049) (lf 128657088397396) (lf 26940786647049) (lf 26940786647049)) (node (lf 99740291233317385788735498) (lf 128650377510984) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 135805189808295) (lf 792723697592205332) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 112711552868493) (lf 16644137080) (lf 112711552868493) (lf 112711552868493)) (node (lf 62126769446959) (lf 98960878764072) (lf 62126769446959) (lf 62126769446959)) (node (lf 62128917192777) (lf 1103483074916057126) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023651) (lf 720660606935629850) (lf 2023651) (lf 2023651))) (node (node (lf 47832446984211) (lf 125353654616164) (lf 47832446984211) (lf 47832446984211)) (node (lf 1515577) (lf 8412724198492798189612) (lf 1515577) (lf 1515577)) (node (lf 9076770979996205891734) (lf 7231862342004387381256) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3244301) (lf 7969876235535350530084) (lf 3244301) (lf 3244301))) (node (node (lf 123158188531856) (lf 117659824472116) (lf 123158188531856) (lf 123158188531856)) (node (lf 14161600707) (lf 9150593966940080570422) (lf 14161600707) (lf 14161600707)) (node (lf 15101305049) (lf 7231817308207136849932) (lf 15101305049) (lf 15101305049)) (node (lf 3408183) (lf 8781587028970692018232) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9463472261) (lf 3424627) (lf 9463472261) (lf 9463472261)) (node (lf 129205167022243) (lf 126458870415456) (lf 129205167022243) (lf 129205167022243)) (node (lf 1495237412451287052) (lf 963886876006727764) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 131407411962059) (lf 828759092217905172) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1187979) (lf 123154362794024) (lf 1187979) (lf 1187979)) (node (lf 1466419) (lf 116553870278696) (lf 1466419) (lf 1466419)) (node (lf 5839151171) (lf 7305541231908302716936) (lf 5839151171) (lf 5839151171)) (node (lf 7986798647) (lf 7969885237237047148570) (lf 7986798647) (lf 7986798647))) (node (node (lf 85232590957989897410068490) (lf 10469572636) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 136902151184565) (lf 864790092018352180) (lf 136902151184565) (lf 136902151184565)) (node (lf 136903762043093) (lf 7969759126551875895304) (lf 136903762043093) (lf 136903762043093)) (node (lf 3211543) (lf 7305739406784581795878) (lf 3211543) (lf 3211543))) (node (node (lf 8338730055520019054755) (lf 125356540198966) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907840311491) (lf 918839882200711232) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504023779) (lf 6789149493632830849036) (lf 15504023779) (lf 15504023779)) (lf 3211591))) (node (node (node (lf 1122313) (lf 123154362793995) (lf 1122313) (lf 1122313)) (node (lf 130304007577771) (lf 6641602571436743295004) (lf 130304007577771) (lf 130304007577771)) (node (lf 130305886822541) (lf 1026938370301657174) (lf 130305886822541) (lf 130305886822541)) (node (lf 1957999) (lf 972888576092618772) (lf 1957999) (lf 1957999))) (node (node (lf 3288473609) (lf 100064887177270) (lf 3288473609) (lf 3288473609)) (node (lf 1482805) (lf 1008926169741606952) (lf 1482805) (lf 1482805)) (node (lf 1531272257522515988) (lf 1071931485487005704) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16711884985) (lf 7674674284960909033504) (lf 16711884985) (lf 16711884985))) (node (node (lf 1279039888305586188) (lf 589864) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 35738356244511) (lf 981883682330198068) (lf 35738356244511) (lf 35738356244511)) (node (lf 14832853147) (lf 7305793433487435923464) (lf 14832853147) (lf 14832853147)) (node (lf 3277089) (lf 7674638261661448142890) (lf 3277089) (lf 3277089))) (node (node (lf 125905692565637) (lf 116561118134336) (lf 125905692565637) (lf 125905692565637)) (node (lf 56630687899719) (lf 8634058116775067467840) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906676963) (lf 891789696731430924) (lf 15906676963) (lf 15906676963)) (lf 3490125)))) (node (node (node (node (lf 548883) (lf 3318163) (lf 548883) (lf 548883)) (node (lf 819750800901554310) (lf 117661435084876) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933703852101) (lf 117655261069384) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577847527) (lf 972862187813158932) (lf 16577847527) (lf 16577847527))) (node (node (lf 1269899) (lf 14630871130) (lf 1269899) (lf 1269899)) (node (lf 7449468971) (lf 9150593952646429409308) (lf 7449468971) (lf 7449468971)) (node (lf 16040714443) (lf 134699301371912) (lf 16040714443) (lf 16040714443)) (node (lf 1657386792661942320) (lf 7969822184643240591382) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 3422740499) (lf 117657073221718) (lf 3422740499) (lf 3422740499)) (node (lf 101717107957927) (lf 981879282807144492) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564384967) (lf 6051252706886319079432) (lf 14564384967) (lf 14564384967)) (node (lf 3318163) (lf 6789194542823244169252) (lf 3318163) (lf 3318163))) (node (node (lf 10625756950164884652048) (lf 123156845821996) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 106115221553312) (lf 100063074910262) (lf 106115221553312) (lf 106115221553312)) (node (lf 1843419) (lf 909804095509004300) (lf 1843419) (lf 1843419)) (node (lf 3522861) (lf 8781587024572645507120) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597603) (lf 3506539) (lf 1597603) (lf 1597603)) (node (lf 10920724719606218129416) (lf 125358687682646) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 8043708269824413548682) (lf 963882477960216652) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16644882660) (lf 909817289648668692) (lf 16644882660) (lf 16644882660))) (node (node (lf 6346382602072256233604) (lf 981870490002604060) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 62126769446953) (lf 864791188308672552) (lf 62126769446953) (lf 62126769446953)) (node (lf 123709085573325) (lf 1103496270263746616) (lf 123709085573325) (lf 123709085573325)) (node (lf 1859763) (lf 7969714100451206758426) (lf 1859763) (lf 1859763))) (node (node (lf 10256777044239291965446) (lf 126453166243942) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 35737953558569) (lf 1053936878321745964) (lf 35737953558569) (lf 35737953558569)) (node (lf 66526426882133) (lf 7969732104954111623176) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162383) (lf 7969930278730879074340) (lf 3162383) (lf 3162383))) (node (node (lf 2886000675) (lf 126455917625396) (lf 2886000675) (lf 2886000675)) (node (lf 8338874188302428700867) (lf 8043645209526441345082) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101272225) (lf 6051252709085342334988) (lf 15101272225) (lf 15101272225)) (node (lf 3440955) (lf 972885277557686334) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221601413) (lf 3375481) (lf 13221601413) (lf 13221601413)) (node (lf 8633913990596238000266) (lf 128658162139236) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912724082829) (lf 9150566961834990714964) (lf 114912724082829) (lf 114912724082829)) (node (lf 1071986469458690250) (lf 891813885987192852) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1433739) (lf 9060614184) (lf 1433739) (lf 1433739)) (node (lf 3959873587) (lf 128649974579240) (lf 3959873587) (lf 3959873587)) (node (lf 14295916739) (lf 693629111150739464) (lf 14295916739) (lf 14295916739)) (node (lf 16712130775) (lf 6493992592248802672672) (lf 16712130775) (lf 16712130775))) (node (node (lf 120409073868947) (lf 119857237147676) (lf 120409073868947) (lf 120409073868947)) (node (lf 136352328261812) (lf 1008905279020531764) (lf 136352328261812) (lf 136352328261812)) (node (lf 123159866687700) (lf 7305703361494888349704) (lf 123159866687700) (lf 123159866687700)) (node (lf 3326231) (lf 8781478932684030279718) (lf 3326231) (lf 3326231))) (node (node (lf 55528894275619) (lf 105565599039546) (lf 55528894275619) (lf 55528894275619)) (node (lf 125907840311429) (lf 1053947873035092032) (lf 125907840311429) (lf 125907840311429)) (node (lf 15772475619) (lf 7231889365801174908940) (lf 15772475619) (lf 15772475619)) (lf 3342663))) (node (node (node (lf 9740205138888510980100) (lf 327691) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 97318390243469) (lf 8264916049926136627228) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898132620) (lf 8486511200076538052698) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 61030076833839) (lf 6125012669280108625942) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 5436219409) (lf 105557948629003) (lf 5436219409) (lf 5436219409)) (node (lf 1387139475112755220) (lf 123152819290152) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 121510330785989) (lf 6272568599774962565128) (lf 121510330785989) (lf 121510330785989)) (node (lf 1941725) (lf 7305793446681575456800) (lf 1941725) (lf 1941725))) (node (node (lf 121506840682637) (lf 14630469672) (lf 121506840682637) (lf 121506840682637)) (node (lf 96111964126363120197550110) (lf 1008905280094470196) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14698569883) (lf 7674737322161552801800) (lf 14698569883) (lf 14698569883)) (node (lf 3162407) (lf 7674674290458467172394) (lf 3162407) (lf 3162407))) (node (node (lf 1026915284114751620) (lf 125357211287616) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98531217821735768226848774) (lf 8634085138372831739968) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 125909316706469) (lf 7674737324360576057356) (lf 125909316706469) (lf 125909316706469)) (lf 3342673)))) (node (node (node (node (lf 1138821) (lf 3424613) (lf 1138821) (lf 1138821)) (node (lf 8486322024707295297670) (lf 128656551526476) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12101460473106039095364) (lf 1117012562409111624) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16577781927) (lf 828750296124751892) (lf 16577781927) (lf 16577781927))) (node (node (lf 42334217805837) (lf 15301959780) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702699) (lf 864785690750451752) (lf 11879702699) (lf 11879702699)) (node (lf 1712209) (lf 134699569807372) (lf 1712209) (lf 1712209)) (node (lf 811091) (lf 7453376400973216923670) (lf 811091) (lf 811091))) (node (node (lf 14161207443) (lf 1117012563684425818) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669463) (lf 8265096202707324796972) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441649815) (lf 7231844327605877866504) (lf 119311441649815) (lf 119311441649815)) (node (lf 3178761) (lf 7674638258362913259556) (lf 3178761) (lf 3178761))) (node (node (lf 106113677893777) (lf 11543642156) (lf 106113677893777) (lf 106113677893777)) (node (lf 5033746499) (lf 954863184077553718) (lf 5033746499) (lf 5033746499)) (node (lf 1794263) (lf 5682272791614206427148) (lf 1794263) (lf 1794263)) (node (lf 3309873) (lf 7453367412465659838520) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1409359877) (lf 3309935) (lf 1409359877) (lf 1409359877)) (node (lf 90068884478223274941366282) (lf 136353804124246) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8634058124478159274122) (lf 9150566957436944203852) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2031844) (lf 828753594659684372) (lf 2031844) (lf 2031844))) (node (node (lf 7527046286980775231620) (lf 94567328481320) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 91882494649641645491159056) (lf 864793387331960872) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 114912791199888) (lf 1103500669249847366) (lf 114912791199888) (lf 114912791199888)) (node (lf 2007269) (lf 7969741122048971030554) (lf 2007269) (lf 2007269))) (node (node (lf 117657878806662) (lf 1117021359777448042) (lf 117657878806662) (lf 117657878806662)) (node (lf 66524816023605) (lf 8264961099116549947444) (lf 66524816023605) (lf 66524816023605)) (node (lf 53332287332425) (lf 7231871349203642138632) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293455) (lf 6789194543922755797030) (lf 3293455) (lf 3293455))) (node (node (lf 11476967587) (lf 102266795671606) (lf 11476967587) (lf 11476967587)) (node (lf 46734412161093) (lf 1026922976333332538) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709890896033) (lf 720652910354235404) (lf 123709890896033) (lf 123709890896033)) (node (lf 3277119) (lf 7674737355146901635140) (lf 3277119) (lf 3277119)))) (node (node (node (lf 73735) (lf 3539321) (lf 73735) (lf 73735)) (node (lf 26941055131661) (lf 136354877866086) (lf 26941055131661) (lf 26941055131661)) (node (lf 121509793849485) (lf 9150639019429028773972) (lf 121509793849485) (lf 121509793849485)) (node (lf 1071985919098699946) (lf 118753161887764) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1695919) (lf 1116987274916986924) (lf 1695919) (lf 1695919)) (node (lf 12148170915) (lf 1026932871938015272) (lf 12148170915) (lf 12148170915)) (node (lf 14430134419) (lf 792708304429285384) (lf 14430134419) (lf 14430134419)) (node (lf 2023607) (lf 6789149504627947126816) (lf 2023607) (lf 2023607))) (node (node (lf 8043618171440365453450) (lf 128653330300956) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1414162721943142426) (lf 9150503893848021368884) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1794139) (lf 828737102388068360) (lf 1794139) (lf 1794139)) (node (lf 3277083) (lf 7969876236634862157862) (lf 3277083) (lf 3277083))) (node (node (lf 55528894341157) (lf 117660227125306) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026932878448541828) (lf 9150503900445091135552) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15772442787) (lf 6789194529629104635916) (lf 15772442787) (lf 15772442787)) (lf 3162443))) (node (node (node (lf 79174032212100) (lf 12214919222) (lf 79174032212100) (lf 79174032212100)) (node (lf 792728653582860428) (lf 774704905331245084) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436465227) (lf 1053962167089184858) (lf 5436465227) (lf 5436465227)) (node (lf 13503516619794991923246) (lf 6493992586751244533782) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14026940557) (lf 117657073008712) (lf 14026940557) (lf 14026940557)) (node (lf 134152566751396) (lf 810742498443296812) (lf 134152566751396) (lf 134152566751396)) (node (lf 1098997070630109380) (lf 7305586267904576503816) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 991345) (lf 7969885240535582031904) (lf 991345) (lf 991345))) (node (node (lf 120956816408716) (lf 15704342568) (lf 120956816408716) (lf 120956816408716)) (node (lf 1581121) (lf 1053941276368257076) (lf 1581121) (lf 1581121)) (node (lf 15101305051) (lf 8781587002582412951560) (lf 15101305051) (lf 15101305051)) (node (lf 3309863) (lf 7231952435987167510576) (lf 3309863) (lf 3309863))) (node (node (lf 1368103) (lf 136352327729216) (lf 1368103) (lf 1368103)) (node (lf 127008023109831) (lf 1053947873438023744) (lf 127008023109831) (lf 127008023109831)) (node (lf 130307497435301) (lf 693636807732150292) (lf 130307497435301) (lf 130307497435301)) (lf 3473749))))) (node (node (node (node (node (lf 286725) (lf 3178841) (lf 286725) (lf 286725)) (node (lf 88859811084653856798556166) (lf 15033172040) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466157489704943750) (lf 963886874261880904) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 65427854647335) (lf 747682203089190932) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 9664798852) (lf 1138760) (lf 9664798852) (lf 9664798852)) (node (lf 1433647) (lf 954848888547246108) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 1035951067114553440) (lf 7449731143) (lf 7449731143)) (node (lf 16040943791) (lf 7453250300183650320406) (lf 16040943791) (lf 16040943791))) (node (node (lf 14027071633) (lf 1035940071326973963) (lf 14027071633) (lf 14027071633)) (node (lf 34638307680295) (lf 837764096207568940) (lf 34638307680295) (lf 34638307680295)) (node (lf 47834326425623) (lf 6272586614173472079880) (lf 47834326425623) (lf 47834326425623)) (node (lf 794689) (lf 7305658340891777351716) (lf 794689) (lf 794689))) (node (node (lf 2080595991) (lf 102266124582956) (lf 2080595991) (lf 2080595991)) (node (lf 35737953509409) (lf 864791188845625398) (lf 35737953509409) (lf 35737953509409)) (node (lf 15101305037) (lf 747674506507747340) (lf 15101305037) (lf 15101305037)) (node (lf 3162411) (lf 7305793455477668479024) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1335431) (lf 3408231) (lf 1335431) (lf 1335431)) (node (lf 26940786663433) (lf 123159530176596) (lf 26940786663433) (lf 26940786663433)) (node (lf 58829979623499) (lf 125351842578504) (lf 58829979623499) (lf 58829979623499)) (node (lf 135805726941383) (lf 972865486348091412) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 86321394720901) (lf 1106032) (lf 86321394720901) (lf 86321394720901)) (node (lf 16040452263) (lf 94565516541992) (lf 16040452263) (lf 16040452263)) (node (lf 53331750395977) (lf 1103490770692259866) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007267) (lf 6125039693076896153626) (lf 2007267) (lf 2007267))) (node (node (lf 10182836931262867980292) (lf 123154631360608) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1107986675685277846) (lf 963864885774172204) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 16577650887) (lf 6272631650169745866760) (lf 16577650887) (lf 16577650887)) (node (lf 3326217) (lf 891802890870964260) (lf 3326217) (lf 3326217))) (node (node (lf 123156108116112) (lf 12080185396) (lf 123156108116112) (lf 123156108116112)) (node (lf 14161584323) (lf 981884781841825846) (lf 14161584323) (lf 14161584323)) (node (lf 53332287299617) (lf 6272586616372495335436) (lf 53332287299617) (lf 53332287299617)) (node (lf 3473717) (lf 7674755362948341383224) (lf 3473717) (lf 3473717)))) (node (node (node (lf 4630618117) (lf 3482023) (lf 4630618117) (lf 4630618117)) (node (lf 129205167038635) (lf 14630649946) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535388872717) (lf 9150639015030982262860) (lf 44535388872717) (lf 44535388872717)) (node (lf 1630363545428901930) (lf 792726996127137812) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 647199) (lf 112159246352424) (lf 647199) (lf 647199)) (node (lf 97318457409680) (lf 105560632983592) (lf 97318457409680) (lf 97318457409680)) (node (lf 5839167571) (lf 6272523563778688778248) (lf 5839167571) (lf 5839167571)) (node (lf 8121147479) (lf 7305793443383040573466) (lf 8121147479) (lf 8121147479))) (node (node (lf 50031738740763) (lf 98966515908636) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115288719541) (lf 7822284277342989189172) (lf 106115288719541) (lf 106115288719541)) (node (lf 12691792317210438565960) (lf 6494019600652427411464) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3277077) (lf 7969786164642314584102) (lf 3277077) (lf 3277077))) (node (node (lf 15235080355) (lf 117659958689846) (lf 15235080355) (lf 15235080355)) (node (lf 97926090784102505085681668) (lf 963872582355566650) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7181475939) (lf 6493992581253686394892) (lf 7181475939) (lf 7181475939)) (node (lf 3227973) (lf 7969930297422576746566) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1237127) (lf 1105931) (lf 1237127) (lf 1237127)) (node (lf 1351106279510409228) (lf 810733698323644444) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 121510062301325) (lf 8634085150467459645526) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906676909) (lf 936857579513495572) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288473613) (lf 1116991671687872523) (lf 3288473613) (lf 3288473613)) (node (lf 12550824099) (lf 1117009263874179112) (lf 12550824099) (lf 12550824099)) (node (lf 46734814781461) (lf 909801896485748744) (lf 46734814781461) (lf 46734814781461)) (node (lf 1693419988264353848) (lf 7305703374689027883040) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 15944730714125) (lf 12214255656) (lf 15944730714125) (lf 15944730714125)) (node (lf 102816283967642) (lf 9150548929844295155764) (lf 102816283967642) (lf 102816283967642)) (node (lf 1558295504352788506) (lf 882780298319216648) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178785) (lf 7969930279830390702118) (lf 3178785) (lf 3178785))) (node (node (lf 125906229436579) (lf 12483166266) (lf 125906229436579) (lf 125906229436579)) (node (lf 47833655337027) (lf 8043744292016778559552) (lf 47833655337027) (lf 47833655337027)) (node (lf 1603336999258325028) (lf 7305739392490930634764) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3375437)))) (node (node (node (node (lf 286731) (lf 3440987) (lf 286731) (lf 286731)) (node (lf 127005338427555) (lf 917576) (lf 127005338427555) (lf 127005338427555)) (node (lf 48933703852103) (lf 1008923970718318664) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040911075) (lf 882790193923571732) (lf 16040911075) (lf 16040911075))) (node (node (lf 352267) (lf 14228217940) (lf 352267) (lf 352267)) (node (lf 7449485359) (lf 8043744272225569259548) (lf 7449485359) (lf 7449485359)) (node (lf 16040730831) (lf 1117015860944175200) (lf 16040730831) (lf 16040730831)) (node (lf 7584211025) (lf 7231952421693516349462) (lf 7584211025) (lf 7584211025))) (node (node (lf 1543675923) (lf 116557561593940) (lf 1543675923) (lf 1543675923)) (node (lf 65425170161703) (lf 8043645201829859950636) (lf 65425170161703) (lf 65425170161703)) (node (lf 14564384979) (lf 7305604282303086018568) (lf 14564384979) (lf 14564384979)) (node (lf 3227907) (lf 6789167521225479897124) (lf 3227907) (lf 3227907))) (node (node (lf 35736342749213) (lf 116559775957036) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953518240) (lf 9150449851752004452406) (lf 12953518240) (lf 12953518240)) (node (lf 14832738461) (lf 76969974857740) (lf 14832738461) (lf 14832738461)) (node (lf 3309867) (lf 7969885249331675054128) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597579) (lf 3391851) (lf 1597579) (lf 1597579)) (node (lf 31338833158153) (lf 14227996756) (lf 31338833158153) (lf 31338833158153)) (node (lf 129206509478091) (lf 1117021358502264904) (lf 129206509478091) (lf 129206509478091)) (node (lf 9076870067985174806694) (lf 828752495148040212) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112710479093893) (lf 85771235426332) (lf 112710479093893) (lf 112710479093893)) (node (lf 35737416605737) (lf 981883680853491752) (lf 35737416605737) (lf 35737416605737)) (node (lf 101553310987325458780586000) (lf 1103490771497566246) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023635) (lf 7231844337501482516506) (lf 2023635) (lf 2023635))) (node (node (lf 10256632915856606773254) (lf 1117018060974129252) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 35737953558581) (lf 1008900882047959084) (lf 35737953558581) (lf 35737953558581)) (node (lf 1777753) (lf 7305649318299359805448) (lf 1777753) (lf 1777753)) (node (lf 3260685) (lf 8781532974780047196196) (lf 3260685) (lf 3260685))) (node (node (lf 1335331) (lf 119858847760436) (lf 1335331) (lf 1335331)) (node (lf 15235342531) (lf 1053942375879884854) (lf 15235342531) (lf 15235342531)) (node (lf 15101305041) (lf 7305604284502109274124) (lf 15101305041) (lf 15101305041)) (node (lf 3277113) (lf 8781623057767711047736) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11074084997) (lf 3506547) (lf 11074084997) (lf 11074084997)) (node (lf 6862972516324592599178) (lf 128657893703776) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724082885) (lf 9150548947436481200212) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407411962027) (lf 909823886718533652) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1187975) (lf 125353654517800) (lf 1187975) (lf 1187975)) (node (lf 3691421747) (lf 117653516124200) (lf 3691421747) (lf 3691421747)) (node (lf 5839151123) (lf 7674476113383164837896) (lf 5839151123) (lf 5839151123)) (node (lf 7986667575) (lf 7969930273233320935450) (lf 7986667575) (lf 7986667575))) (node (node (lf 102814874558611) (lf 112160655638556) (lf 102814874558611) (lf 102814874558611)) (node (lf 105565532897460) (lf 9150449850652492824628) (lf 105565532897460) (lf 105565532897460)) (node (lf 136904298930391) (lf 6789194527430081380360) (lf 136904298930391) (lf 136904298930391)) (node (lf 3227927) (lf 7453313359374526644262) (lf 3227927) (lf 3227927))) (node (node (lf 1351717) (lf 126456051843126) (lf 1351717) (lf 1351717)) (node (lf 125908377182403) (lf 954868679756546112) (lf 125908377182403) (lf 125908377182403)) (node (lf 15772459235) (lf 7305658327697637818380) (lf 15772459235) (lf 15772459235)) (lf 3227975))) (node (node (node (lf 40134925950981) (lf 10470088732) (lf 40134925950981) (lf 40134925950981)) (node (lf 95119232770189) (lf 774704902646890524) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132676) (lf 1035945569556414550) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129856929895) (lf 972891874627551252) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 5435957257) (lf 1116992772475125814) (lf 5435957257) (lf 5435957257)) (node (lf 1387139475112869924) (lf 119854284357672) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1531270608053633044) (lf 5682272789415183171592) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1121531563521802424) (lf 7969822190140798730272) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 88521223397517) (lf 13690830888) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356211759) (lf 9150566944242804670516) (lf 35738356211759) (lf 35738356211759)) (node (lf 121510733439131) (lf 7674728314962298044424) (lf 121510733439131) (lf 121510733439131)) (node (lf 3195173) (lf 7969786166841337839658) (lf 3195173) (lf 3195173))) (node (node (lf 125906229436549) (lf 117660629778496) (lf 125906229436549) (lf 125906229436549)) (node (lf 98530627489893313900199942) (lf 981890279399964736) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15369789637) (lf 7305793435686459179020) (lf 15369789637) (lf 15369789637)) (lf 3178833)))) (node (node (node (node (lf 548899) (lf 3514795) (lf 548899) (lf 548899)) (node (lf 1035923583015338118) (lf 123158993305676) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535120437257) (lf 1117010363385823304) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911047) (lf 738678302235164692) (lf 16040911047) (lf 16040911047))) (node (node (lf 1400971) (lf 15033491552) (lf 1400971) (lf 1400971)) (node (lf 4228243495) (lf 1116978477548830748) (lf 4228243495) (lf 4228243495)) (node (lf 1695943) (lf 1103464381204840456) (lf 1695943) (lf 1695943)) (node (lf 974947) (lf 7305793441184017317910) (lf 974947) (lf 974947))) (node (node (lf 5570224147) (lf 1117010364392734806) (lf 5570224147) (lf 5570224147)) (node (lf 101717107957911) (lf 1008900880974020652) (lf 101717107957911) (lf 101717107957911)) (node (lf 16577667287) (lf 6125039683181291503624) (lf 16577667287) (lf 16577667287)) (node (lf 3350935) (lf 7231916400593078714404) (lf 3350935) (lf 3350935))) (node (node (lf 87046201075363972919820304) (lf 125355869110316) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1597507) (lf 8265060179407863906358) (lf 1597507) (lf 1597507)) (node (lf 15101255887) (lf 936825693675880460) (lf 15101255887) (lf 15101255887)) (node (lf 3178801) (lf 936849882932035640) (lf 3178801) (lf 3178801)))) (node (node (node (lf 7158066364012550996100) (lf 3162479) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 126458199326806) (lf 1400875) (lf 1400875)) (node (lf 8634004080183119200394) (lf 9150548943038434689100) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1884388) (lf 936838887815544852) (lf 1884388) (lf 1884388))) (node (node (lf 7526974222789667537028) (lf 1008892087766876188) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 91880723694654925561987088) (lf 1008906378532012072) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 123709085556881) (lf 1103490773510832196) (lf 123709085556881) (lf 123709085556881)) (node (lf 1728691) (lf 6272640667264605274138) (lf 1728691) (lf 1728691))) (node (node (lf 84023517546408279781031942) (lf 1117019159478976523) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 66524816023607) (lf 9150638997438796218412) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332287348809) (lf 8781388844198808289288) (lf 53332287348809) (lf 53332287348809)) (node (lf 3211535) (lf 6789167522324991524902) (lf 3211535) (lf 3211535))) (node (node (lf 3422871587) (lf 128654940913716) (lf 3422871587) (lf 3422871587)) (node (lf 1613893) (lf 8265006138411358617658) (lf 1613893) (lf 1613893)) (node (lf 15101206689) (lf 6125039685380314759180) (lf 15101206689) (lf 15101206689)) (node (lf 3473723) (lf 936857579513495614) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13221798021) (lf 3408249) (lf 13221798021) (lf 13221798021)) (node (lf 8633913991695749628042) (lf 15301738596) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 121509793849541) (lf 1008922872280514644) (lf 121509793849541) (lf 121509793849541)) (node (lf 1071986469458690218) (lf 936849882931986452) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1695883) (lf 9329049640) (lf 1695883) (lf 1695883)) (node (lf 3691405347) (lf 7516782632) (lf 3691405347) (lf 3691405347)) (node (lf 14295916691) (lf 720650709317615624) (lf 14295916691) (lf 14295916691)) (node (lf 16712130743) (lf 6789140497428692369440) (lf 16712130743) (lf 16712130743))) (node (node (lf 837755303000948874) (lf 123155772080156) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1531963) (lf 98963563282484) (lf 1531963) (lf 1531963)) (node (lf 136354006221012) (lf 7453277314084833198088) (lf 136354006221012) (lf 136354006221012)) (node (lf 3162395) (lf 891803990382592038) (lf 3162395) (lf 3162395))) (node (node (lf 29140078370853) (lf 12482838586) (lf 29140078370853) (lf 29140078370853)) (node (lf 125908377182341) (lf 105560633049152) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007363) (lf 7453250294686092181516) (lf 15504007363) (lf 15504007363)) (lf 3408201))) (node (node (node (lf 79791760605864921497911300) (lf 1138728) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 130304007577765) (lf 8412490002516081475612) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854107422429315212) (lf 1008926170815397978) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110620845065368920025317422) (lf 6272586621870053474326) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 9731940489) (lf 112155286896647) (lf 9731940489) (lf 9731940489)) (node (lf 101716973740197) (lf 1117015860944044072) (lf 101716973740197) (lf 101716973740197)) (node (lf 121510599237829) (lf 6493929528659879837704) (lf 121510599237829) (lf 121510599237829)) (node (lf 16376496348) (lf 7674728328156437577760) (lf 16376496348) (lf 16376496348))) (node (node (lf 87971467575436) (lf 15033172008) (lf 87971467575436) (lf 87971467575436)) (node (lf 11732417495893935505438) (lf 9150593965840568942644) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 14698504347) (lf 7969885227341442498568) (lf 14698504347) (lf 14698504347)) (node (lf 3211559) (lf 909820588183765034) (lf 3211559) (lf 3211559))) (node (node (lf 1026919682161262724) (lf 126456722931776) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 98531217821735768159698950) (lf 1008911877164236864) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906676933) (lf 7969885229540465754124) (lf 15906676933) (lf 15906676933)) (lf 3375445)))) (node (node (node (node (lf 1204357) (lf 3457381) (lf 1204357) (lf 1204357)) (node (lf 26940786663461) (lf 13691125836) (lf 26940786663461) (lf 26940786663461)) (node (lf 12101460473106039095304) (lf 1026943867054456904) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 15503777959) (lf 87965091233812) (lf 15503777959) (lf 15503777959))) (node (node (lf 80999653353768227677749252) (lf 15436144742) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702695) (lf 94562832187432) (lf 11879702695) (lf 11879702695)) (node (lf 44535523156041) (lf 1103490769752735756) (lf 44535523156041) (lf 44535523156041)) (node (lf 811059) (lf 7674737329858134196246) (lf 811059) (lf 811059))) (node (node (lf 12013756563) (lf 1035951068658057312) (lf 12013756563) (lf 12013756563)) (node (lf 100617327796375) (lf 954857686519414828) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804250415255) (lf 7305631303900850290696) (lf 135804250415255) (lf 135804250415255)) (node (lf 3211529) (lf 7969786163542802956324) (lf 3211529) (lf 3211529))) (node (node (lf 123705863938193) (lf 136350985551916) (lf 123705863938193) (lf 123705863938193)) (node (lf 5570617411) (lf 9150539923744552026166) (lf 5570617411) (lf 5570617411)) (node (lf 1794255) (lf 7231799293808627335180) (lf 1794255) (lf 1794255)) (node (lf 3326257) (lf 7674728341350577111096) (lf 3326257) (lf 3326257)))) (node (node (node (lf 2483101701) (lf 3342703) (lf 2483101701) (lf 2483101701)) (node (lf 90068884532267570048622602) (lf 123159932829786) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1679437) (lf 8486511192379956658252) (lf 1679437) (lf 1679437)) (node (lf 1925227) (lf 882796790993436692) (lf 1925227) (lf 1925227))) (node (node (lf 253969) (lf 98965375057960) (lf 253969) (lf 253969)) (node (lf 106114751783085) (lf 102259413696552) (lf 106114751783085) (lf 106114751783085)) (node (lf 1008921229322190992) (lf 630578715964833800) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2007253) (lf 6789167515727921758234) (lf 2007253) (lf 2007253))) (node (node (lf 963870385950048390) (lf 136348502524016) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 66524279119913) (lf 819754095744565300) (lf 66524279119913) (lf 66524279119913)) (node (lf 66526963769429) (lf 7305658325498614562824) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326223) (lf 7231916401692590342182) (lf 3326223) (lf 3326223))) (node (node (lf 12013838499) (lf 105565330604086) (lf 12013838499) (lf 12013838499)) (node (lf 55530505183301) (lf 1053944574500208698) (lf 55530505183301) (lf 55530505183301)) (node (lf 123709622460577) (lf 7231844329804901122060) (lf 123709622460577) (lf 123709622460577)) (node (lf 3309887) (lf 7969885260326791331908) (lf 3309887) (lf 3309887)))) (node (node (node (lf 188423) (lf 3187075) (lf 188423) (lf 188423)) (node (lf 24741897609229) (lf 15704391786) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886871693) (lf 1117009263874408532) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726117) (lf 891820483057057812) (lf 15906726117) (lf 15906726117))) (node (node (lf 927837190414745734) (lf 1026919680415924276) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 12148170899) (lf 112157702848552) (lf 12148170899) (lf 12148170899)) (node (lf 14698569923) (lf 828737101985120264) (lf 14698569923) (lf 14698569923)) (node (lf 16577781975) (lf 7305658338692754096160) (lf 16577781975) (lf 16577781975))) (node (node (lf 981886983751221386) (lf 10469900316) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 102816351084699) (lf 8265096207105371308084) (lf 102816351084699) (lf 102816351084699)) (node (lf 50033349713947) (lf 7231952413996934955016) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293467) (lf 7453376409769309945894) (lf 3293467) (lf 3293467))) (node (node (lf 88255274378863047984037892) (lf 119859250413626) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1026937276495052932) (lf 7896161332227578953792) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8634112179769926238370) (lf 7305703363693911605260) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3195211))) (node (node (node (lf 79174032212100) (lf 12214951990) (lf 79174032212100) (lf 79174032212100)) (node (lf 1062946280693907620) (lf 8412526031313100505116) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5436465223) (lf 9150639022727563657306) (lf 5436465223) (lf 5436465223)) (node (lf 16040943847) (lf 7305649325995941199894) (lf 16040943847) (lf 16040943847))) (node (node (lf 10805715081) (lf 126450682888203) (lf 10805715081) (lf 10805715081)) (node (lf 134152768102564) (lf 9150395803058917769260) (lf 134152768102564) (lf 134152768102564)) (node (lf 1098999269653364932) (lf 7674521149379438624776) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 991329) (lf 7969930276531855818784) (lf 991329) (lf 991329))) (node (node (lf 120957017759884) (lf 917544) (lf 120957017759884) (lf 120957017759884)) (node (lf 35738356228145) (lf 9150639001836842729524) (lf 35738356228145) (lf 35738356228145)) (node (lf 14832853205) (lf 675616911396077580) (lf 14832853205) (lf 14832853205)) (node (lf 3326247) (lf 7305739412282139934768) (lf 3326247) (lf 3326247))) (node (node (lf 30239724216359) (lf 13690830920) (lf 30239724216359) (lf 30239724216359)) (node (lf 963883583311200390) (lf 9150639008433912496192) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 9003074083391570215076) (lf 738672804676943892) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3490133))))) (node (node (node (node (node (lf 548869) (lf 3277145) (lf 548869) (lf 548869)) (node (lf 88859811120685952419553286) (lf 15301640264) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535120453701) (lf 1008922871206674504) (lf 44535120453701) (lf 44535120453701)) (node (lf 13208400242012121219142) (lf 765696601867108372) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1138699) (lf 13691314252) (lf 1138699) (lf 1138699)) (node (lf 3288719403) (lf 85769423749148) (lf 3288719403) (lf 3288719403)) (node (lf 14027448523) (lf 9150621011627589025888) (lf 14027448523) (lf 14027448523)) (node (lf 16040911055) (lf 7305703369191469744150) (lf 16040911055) (lf 16040911055))) (node (node (lf 14027202705) (lf 112159515082828) (lf 14027202705) (lf 14027202705)) (node (lf 34638307680279) (lf 864785691287486508) (lf 34638307680279) (lf 34638307680279)) (node (lf 65426780905495) (lf 6493947543058389352456) (lf 65426780905495) (lf 65426780905495)) (node (lf 3162371) (lf 7453232293481722200100) (lf 3162371) (lf 3162371))) (node (node (lf 4228112411) (lf 105564659515436) (lf 4228112411) (lf 4228112411)) (node (lf 4362477601) (lf 7822284278442500816950) (lf 4362477601) (lf 4362477601)) (node (lf 15101304989) (lf 765688905285664780) (lf 15101304989) (lf 15101304989)) (node (lf 3195179) (lf 7674728336952530599984) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597575) (lf 3424615) (lf 1597575) (lf 1597575)) (node (lf 31338833174537) (lf 125358553464916) (lf 31338833174537) (lf 31338833174537)) (node (lf 99739700883462732043010058) (lf 1117018059967332424) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 135805726941351) (lf 747687700647411732) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 95118293082253) (lf 1138800) (lf 95118293082253) (lf 95118293082253)) (node (lf 1071953480082866342) (lf 1116987273641295912) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 62127843418185) (lf 1103490771094913056) (lf 62127843418185) (lf 62127843418185)) (node (lf 2007251) (lf 6272613645666841002010) (lf 2007251) (lf 2007251))) (node (node (lf 10182981046450943836164) (lf 1117015861950873696) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1107986675685179542) (lf 981879284283686956) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 14430036119) (lf 6493992579054663139336) (lf 14430036119) (lf 14430036119)) (node (lf 3178765) (lf 7305793448880598712356) (lf 3178765) (lf 3178765))) (node (node (lf 123158188531868) (lf 112162266251316) (lf 123158188531868) (lf 123158188531868)) (node (lf 15235326147) (lf 9150566945342316298294) (lf 15235326147) (lf 15235326147)) (node (lf 6510288929) (lf 6789095450437302304780) (lf 6510288929) (lf 6510288929)) (node (lf 3506485) (lf 7969903268128231079992) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2483200005) (lf 3359091) (lf 2483200005) (lf 2483200005)) (node (lf 102816082649251) (lf 136354072559706) (lf 102816082649251) (lf 102816082649251)) (node (lf 1495239061920104516) (lf 1117004865827897420) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1630361895557480490) (lf 909820588183601172) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 647215) (lf 112159514787880) (lf 647215) (lf 647215)) (node (lf 105564995960976) (lf 1116998268757737512) (lf 105564995960976) (lf 105564995960976)) (node (lf 6107603027) (lf 6493884492663606050824) (lf 6107603027) (lf 6107603027)) (node (lf 8121147447) (lf 7969876230037792391194) (lf 8121147447) (lf 8121147447))) (node (node (lf 85231410240267290920763402) (lf 100066027552796) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 136901614297269) (lf 8043645206227906461748) (lf 136901614297269) (lf 136901614297269)) (node (lf 12691900403601495457864) (lf 765686707604766728) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3326229) (lf 828753595062485030) (lf 3326229) (lf 3326229))) (node (node (lf 12013887651) (lf 119858981978166) (lf 12013887651) (lf 12013887651)) (node (lf 97926681079912863791333380) (lf 1008908578629353530) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7181492323) (lf 6789140486433576091660) (lf 7181492323) (lf 7181492323)) (node (lf 3342661) (lf 8781587036667273412678) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1368199) (lf 9060024331) (lf 1368199) (lf 1368199)) (node (lf 97318390292645) (lf 1008892084880736284) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306155323533) (lf 1008923971792142422) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906480301) (lf 972886377069330452) (lf 15906480301) (lf 15906480301))) (node (node (lf 5435957261) (lf 1116991672963498036) (lf 5435957261) (lf 5435957261)) (node (lf 12550824083) (lf 1008923970718318632) (lf 12550824083) (lf 12550824083)) (node (lf 48933972254741) (lf 936823494652624904) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130777) (lf 7231952427191074488352) (lf 16712130777) (lf 16712130777))) (node (node (lf 18143888187405) (lf 12482723880) (lf 18143888187405) (lf 18143888187405)) (node (lf 102816283967642) (lf 8412697181293080428596) (lf 102816283967642) (lf 102816283967642)) (node (lf 14832853203) (lf 891787497708175368) (lf 14832853203) (lf 14832853203)) (node (lf 3211553) (lf 8781587019075087368230) (lf 3211553) (lf 3211553))) (node (node (lf 99517413499013) (lf 136351925076026) (lf 99517413499013) (lf 99517413499013)) (node (lf 47834058006599) (lf 963875880890449984) (lf 47834058006599) (lf 47834058006599)) (node (lf 1603336999258325028) (lf 7453313345080875483148) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3440973)))) (node (node (node (node (lf 548875) (lf 3473755) (lf 548875) (lf 548875)) (node (lf 127005875298467) (lf 16643981384) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535120453641) (lf 1026938369496236104) (lf 44535120453641) (lf 44535120453641)) (node (lf 15504007367) (lf 891797393312530452) (lf 15504007367) (lf 15504007367))) (node (node (lf 614411) (lf 14362402902) (lf 614411) (lf 614411)) (node (lf 3154468903) (lf 963856089681149980) (lf 3154468903) (lf 3154468903)) (node (lf 13893198023) (lf 1117018059967430756) (lf 13893198023) (lf 13893198023)) (node (lf 7584210993) (lf 7305739397988488773654) (lf 7584210993) (lf 7584210993))) (node (node (lf 1812111379) (lf 1008923973604081750) (lf 1812111379) (lf 1812111379)) (node (lf 65424633159703) (lf 8633941012189639344172) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441748167) (lf 7674539163777948139528) (lf 119311441748167) (lf 119311441748167)) (node (lf 3252619) (lf 7305676355290286866468) (lf 3252619) (lf 3252619))) (node (node (lf 53330676293661) (lf 117659287601196) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953452704) (lf 963870381587365942) (lf 12953452704) (lf 12953452704)) (node (lf 8265136760400524181660) (lf 882782497342128140) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3440941) (lf 7674755358550294872112) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1335443) (lf 3441003) (lf 1335443) (lf 1335443)) (node (lf 31339370061833) (lf 136353669906516) (lf 31339370061833) (lf 31339370061833)) (node (lf 129206375243971) (lf 136347495825480) (lf 129206375243971) (lf 129206375243971)) (node (lf 16711999717) (lf 882795691481792532) (lf 16711999717) (lf 16711999717))) (node (node (lf 112711552835717) (lf 918820095219302428) (lf 112711552835717) (lf 112711552835717)) (node (lf 62125695672361) (lf 1008905279020367912) (lf 62125695672361) (lf 62125695672361)) (node (lf 101553901283135817486237712) (lf 1103489673193881656) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023603) (lf 7305631313796454940698) (lf 2023603) (lf 2023603))) (node (node (lf 10256777031044682629126) (lf 1053968763756265483) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 31339772813353) (lf 9150593961442522431532) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332287348821) (lf 7453223270889304653832) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293453) (lf 7674737337554715590692) (lf 3293453) (lf 3293453))) (node (node (lf 2617548835) (lf 123157382692916) (lf 2617548835) (lf 2617548835)) (node (lf 14161633475) (lf 9150639002936354357302) (lf 14161633475) (lf 14161633475)) (node (lf 15101304993) (lf 7674539165976971395084) (lf 15101304993) (lf 15101304993)) (node (lf 3359035) (lf 891820483057057854) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221568645) (lf 3539315) (lf 13221568645) (lf 13221568645)) (node (lf 8633859947400709554314) (lf 15033303136) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 121510062301387) (lf 8265123246295321624660) (lf 121510062301387) (lf 121510062301387)) (node (lf 131407411765419) (lf 972874282441244692) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1433745) (lf 126453166161960) (lf 1433745) (lf 1433745)) (node (lf 3959857203) (lf 123151745351720) (lf 3959857203) (lf 3959857203)) (node (lf 14430150867) (lf 7969624018563054534664) (lf 14430150867) (lf 14430150867)) (node (lf 2040055) (lf 8781587012478017601562) (lf 2040055) (lf 2040055))) (node (node (lf 120407060603027) (lf 116558702215196) (lf 120407060603027) (lf 120407060603027)) (node (lf 136351858475188) (lf 918833285130944564) (lf 136351858475188) (lf 136351858475188)) (node (lf 136904298930389) (lf 792708305369038856) (lf 136904298930389) (lf 136904298930389)) (node (lf 3277079) (lf 7674674288259443916838) (lf 3277079) (lf 3277079))) (node (node (lf 29139809902627) (lf 12214730806) (lf 29139809902627) (lf 29139809902627)) (node (lf 125908377247941) (lf 963875879145504832) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789635) (lf 7969741114352389636108) (lf 15369789635) (lf 15369789635)) (lf 3260743))) (node (node (node (lf 40134926016521) (lf 10470121500) (lf 40134926016521) (lf 40134926016521)) (node (lf 130303739125925) (lf 7527046286976412385308) (lf 130303739125925) (lf 130303739125925)) (node (lf 8117504253868195217548) (lf 1053959968065929302) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856929871) (lf 5903651740395191353366) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 3288604689) (lf 1053944576715079738) (lf 3288604689) (lf 3288604689)) (node (lf 1387139475112869908) (lf 1117012562409111592) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1531272257522401300) (lf 6051207670890045292552) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2007277) (lf 891800691847708704) (lf 2007277) (lf 2007277))) (node (node (lf 121506840682651) (lf 14227767336) (lf 121506840682651) (lf 121506840682651)) (node (lf 34638576148527) (lf 8412724202890844700724) (lf 34638576148527) (lf 34638576148527)) (node (lf 121510733373595) (lf 7969876220142187741192) (lf 121510733373595) (lf 121510733373595)) (node (lf 3227941) (lf 7231952432688632627242) (lf 3227941) (lf 3227941))) (node (node (lf 810742502000967812) (lf 119859653066816) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 98531217785703672605851654) (lf 9150566950839874437184) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369789605) (lf 7674728317161321299980) (lf 15369789605) (lf 15369789605)) (lf 3211601)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375461) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035927981061849222) (lf 125358016593996) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933166948361) (lf 1008926169741606984) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911015) (lf 747685501624123412) (lf 16040911015) (lf 16040911015))) (node (node (lf 1663115) (lf 15033524320) (lf 1663115) (lf 1663115)) (node (lf 7449468967) (lf 819749693805658152) (lf 7449468967) (lf 7449468967)) (node (lf 16040714439) (lf 1103490769484300296) (lf 16040714439) (lf 16040714439)) (node (lf 974931) (lf 7674728322658879438870) (lf 974931) (lf 974931))) (node (node (lf 10403111059) (lf 1035947767908483083) (lf 10403111059) (lf 10403111059)) (node (lf 101717107859607) (lf 94565516771372) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564384919) (lf 6493974564656153624584) (lf 14564384919) (lf 14564384919)) (node (lf 3482023) (lf 7305703376888051138596) (lf 3482023) (lf 3482023))) (node (node (lf 10625756967207516225552) (lf 126455380754476) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 4765294659) (lf 918834387058524214) (lf 4765294659) (lf 4765294659)) (node (lf 1843415) (lf 972854491231715340) (lf 1843415) (lf 1843415)) (node (lf 3211569) (lf 972878680487870520) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1089541) (lf 3244399) (lf 1089541) (lf 1089541)) (node (lf 58827831877675) (lf 128657222615126) (lf 58827831877675) (lf 58827831877675)) (node (lf 8634058124478226456714) (lf 8265123241897275113548) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16644882660) (lf 972867685371379732) (lf 16644882660) (lf 16644882660))) (node (node (lf 7527046280383705464964) (lf 85771236016156) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 91882494582086001678942224) (lf 1053942375476805672) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 123159329751244) (lf 1103500669115629636) (lf 123159329751244) (lf 123159329751244)) (node (lf 1108019663920054450) (lf 6789149501329412243482) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 118209782145171) (lf 1117019160754192486) (lf 118209782145171) (lf 118209782145171)) (node (lf 66524279136297) (lf 1116987273641852972) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526963769431) (lf 6494001586253917896712) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244303) (lf 7453250308979743342630) (lf 3244303) (lf 3244303))) (node (node (lf 6644097059) (lf 12080513076) (lf 6644097059) (lf 6644097059)) (node (lf 42336097181763) (lf 954865381221662778) (lf 42336097181763) (lf 42336097181763)) (node (lf 123709890961617) (lf 6272613637970259607564) (lf 123709890961617) (lf 123709890961617)) (node (lf 3162431) (lf 972886377069330494) (lf 3162431) (lf 3162431)))) (node (node (node (lf 882795696314450053) (lf 3449251) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 1417261) (lf 136354743648356) (lf 1417261) (lf 1417261)) (node (lf 130305886871749) (lf 9150593983432754987092) (lf 130305886871749) (lf 130305886871749)) (node (lf 1071986469458493610) (lf 972878680487821332) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1433735) (lf 136348770959400) (lf 1433735) (lf 1433735)) (node (lf 12282405043) (lf 954875276826345512) (lf 12282405043) (lf 12282405043)) (node (lf 14698602707) (lf 738665108095533064) (lf 14698602707) (lf 14698602707)) (node (lf 2023655) (lf 7305649331493499338784) (lf 2023655) (lf 2023655))) (node (node (lf 981870491076804746) (lf 125354795368476) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 34638576050203) (lf 8265060178308352278580) (lf 34638576050203) (lf 34638576050203)) (node (lf 136354476007638) (lf 7674638242969750470664) (lf 136354476007638) (lf 136354476007638)) (node (lf 3195163) (lf 7305793449980110340134) (lf 3195163) (lf 3195163))) (node (node (lf 55528357437477) (lf 112162668904506) (lf 55528357437477) (lf 55528357437477)) (node (lf 1026937276964839618) (lf 8265060184905422045248) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15504007331) (lf 7674611223571009454092) (lf 15504007331) (lf 15504007331)) (lf 3457353))) (node (node (node (lf 9740205152082650513412) (lf 11543863340) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 130304007577741) (lf 8486276978811053899804) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898083468) (lf 9150593986731289870426) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13503521126143666798638) (lf 7305631311597431685142) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 10805715085) (lf 116553870278663) (lf 10805715085) (lf 10805715085)) (node (lf 1098979476296319140) (lf 8043591158634331406380) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9003002018649834406084) (lf 6789077433839769534472) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2023663) (lf 7969876233336327274528) (lf 2023663) (lf 2023663))) (node (node (lf 120957017759898) (lf 15301640232) (lf 120957017759898) (lf 120957017759898)) (node (lf 11732417495893667069982) (lf 1026919678603984948) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 120410684874907) (lf 7969903241739952013320) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227943) (lf 7674737340853250474026) (lf 3227943) (lf 3227943))) (node (node (lf 8412526040113556504708) (lf 128655746220096) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 118211393151171) (lf 9150593972437638709312) (lf 118211393151171) (lf 118211393151171)) (node (lf 15906676901) (lf 7969930265536739541004) (lf 15906676901) (lf 15906676901)) (lf 3391829)))) (node (node (node (node (lf 1335429) (lf 3506533) (lf 1335429) (lf 1335429)) (node (lf 31338833174565) (lf 136353133035596) (lf 31338833174565) (lf 31338833174565)) (node (lf 12101460473106039078920) (lf 1053965465221333064) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 131407143526599) (lf 882793492458504212) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 81000833945388945089052676) (lf 15436177510) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040468655) (lf 981879282806915112) (lf 16040468655) (lf 16040468655)) (node (lf 53331750412361) (lf 134701180551188) (lf 53331750412361) (lf 53331750412361)) (node (lf 679987) (lf 7969885235038023893014) (lf 679987) (lf 679987))) (node (node (lf 14161240211) (lf 1035951066443415563) (lf 14161240211) (lf 14161240211)) (node (lf 135801968320663) (lf 9150539918246993887276) (lf 135801968320663) (lf 135801968320663)) (node (lf 14430134471) (lf 7674566185375712411656) (lf 14430134471) (lf 14430134471)) (node (lf 3227913) (lf 7231952429390097743908) (lf 3227913) (lf 3227913))) (node (node (lf 123708011454621) (lf 100067638165556) (lf 123708011454621) (lf 123708011454621)) (node (lf 6644359235) (lf 8265105215404137693238) (lf 6644359235) (lf 6644359235)) (node (lf 1761487) (lf 7305586270103599759372) (lf 1761487) (lf 1761487)) (node (lf 3375413) (lf 7969876246530466807864) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630585349) (lf 3408241) (lf 4630585349) (lf 4630585349)) (node (lf 90068884532267569981440010) (lf 125358956118106) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388921925) (lf 1008918474234003532) (lf 44535388921925) (lf 44535388921925)) (node (lf 61030076604459) (lf 891803990382395412) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 647185) (lf 100059182333963) (lf 647185) (lf 647185)) (node (lf 106114751766673) (lf 1053944574500093992) (lf 106114751766673) (lf 106114751766673)) (node (lf 123159329751184) (lf 5682227753418909384712) (lf 123159329751184) (lf 123159329751184)) (node (lf 2007221) (lf 7231952423892539605018) (lf 2007221) (lf 2007221))) (node (node (lf 117659959222406) (lf 136348770959472) (lf 117659959222406) (lf 117659959222406)) (node (lf 66524816023593) (lf 9150404814656219037748) (lf 66524816023593) (lf 66524816023593)) (node (lf 66526426865737) (lf 7453232278088559411208) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178773) (lf 7305703377987562766374) (lf 3178773) (lf 3178773))) (node (node (lf 15235063971) (lf 12214403126) (lf 15235063971) (lf 15235063971)) (node (lf 55531042054213) (lf 102262098165818) (lf 55531042054213) (lf 55531042054213)) (node (lf 1013430876934635680) (lf 7305631306099873546252) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3350935) (lf 7674755369545411149892) (lf 3350935) (lf 3350935)))) (node (node (node (lf 319495) (lf 3219847) (lf 319495) (lf 319495)) (node (lf 26941055082509) (lf 136355146301546) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301381) (lf 8265123247394833252438) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906726093) (lf 909834881834975252) (lf 15906726093) (lf 15906726093))) (node (node (lf 1187857) (lf 1053941278180196404) (lf 1187857) (lf 1187857)) (node (lf 12550856883) (lf 963886874261880872) (lf 12550856883) (lf 12550856883)) (node (lf 14698569875) (lf 74770951602184) (lf 14698569875) (lf 14698569875)) (node (lf 16577781943) (lf 7674593220167616217120) (lf 16577781943) (lf 16577781943))) (node (node (lf 1286173) (lf 136349911810076) (lf 1286173) (lf 1286173)) (node (lf 12550815914) (lf 954862084565925940) (lf 12550815914) (lf 12550815914)) (node (lf 190221619183690) (lf 7305739390291907379208) (lf 190221619183690) (lf 190221619183690)) (node (lf 3326235) (lf 7674737338654227218470) (lf 3326235) (lf 3326235))) (node (node (lf 88255274414894044026257412) (lf 123157785346106) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412670172895966150788) (lf 8043735284817523802176) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876069) (lf 7674638245168773726220) (lf 1876069) (lf 1876069)) (lf 3244363))) (node (node (node (lf 79174032212100) (lf 12483387450) (lf 79174032212100) (lf 79174032212100)) (node (lf 1062946280693907596) (lf 837755300114546716) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449747535) (lf 1117012562409291866) (lf 7449747535) (lf 7449747535)) (node (lf 131407411994831) (lf 6494001593950499291158) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 11879456905) (lf 128652189450312) (lf 11879456905) (lf 11879456905)) (node (lf 1499191) (lf 8043600165833586163756) (lf 1499191) (lf 1499191)) (node (lf 1098999269854716100) (lf 7969669054559328321544) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 991297) (lf 8781587015776552484896) (lf 991297) (lf 991297))) (node (node (lf 2214846491) (lf 16643981352) (lf 2214846491) (lf 2214846491)) (node (lf 35738356228129) (lf 1116991671688364084) (lf 35738356228129) (lf 35738356228129)) (node (lf 14832853197) (lf 693631310173995020) (lf 14832853197) (lf 14832853197)) (node (lf 3408169) (lf 7674674293757002055728) (lf 3408169) (lf 3408169))) (node (node (lf 56628540153895) (lf 14227767368) (lf 56628540153895) (lf 56628540153895)) (node (lf 1035941177349128326) (lf 1116998268758130752) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1892455) (lf 936831191234035732) (lf 1892455) (lf 1892455)) (lf 3539285))))))
set_option maxRecDepth 524288 in
private def p35846 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d1641c8744a2631a44257512f87020642896c617042944ae04690bca2531f2438d471380b6023c389910ca20b019c88248499092209287fc39b21fd449e1c481aaa12b4254064506b851e41aa892c7cb0fbb217c3ee5123812a0a6c06e4437812e10da84bc10303491f3602d91228e6f032484b812e8e670324399873710ba214438d87cd224701cc00383ec8877025c21d512180ce0a7406e511f882a12b288ec079217e065a88bc1870116445a88dc0d12233036c1624a8187022a023bdc30b0ef5445e088830b21794426884843aa22b00e4050511381a20b1a888c71f0f11443623d805b07364432887c05b221b103c1f75107a20e0322885c7ed095d442601380dca0e341c406451078e6e1c7c03a51058c3a100a881c5bd097d1cf639e80c8a203016c09750ff8c7e10aa87ec71f0fe143ee39980c890c307e4102484990c2212435050f980b6088401e8070a1ef1c7c3cc50f5a0d201e2879c0e9044a0a243bd50f18e0a064a83fc38105751dee02d90a310261dec1018011000a41fa851c05b0e461d448515095a12a081a3ddc8390f7543be84d8758a10b005c06490850e151e36409878c86a70e3c1a950ed80ca145c09d47c590a21f123e9c7bf0fa543ae82b90ca8ee71dcc06450e9837607ba39ac7350191421e1ab80c9210e051a873c03b00b603a40b080730e820492872d0bf032104e60328138a1c7016c070809d00e6438638f872aa1bf0444096423986ae08e2421c067108543760468238a1ab040c1c490d48f6321843d850db80b603a40c08191025a426c3b450d982060b1a86bc78d10261cba86ac29d058d42de04880f904e642da869c29d0425434611890cf8f4a1e06422878090870a74421480b90c2202a39dc73b01911fde43087f6a04f0b3c17747858f0a409c15a50cd833e0e3a865c2cf05d91d063a0885f0e39432624680dc8e2b03d438a504d859e41323c3c0c9210a1e1a863c85d0f0943160268080a187018c0808082a18306cc30182088eef21443bb50bf8ed21c7e428871ea117017c112908aa17b0174064909702694136176904d06b11ebe43187aea17704142de81aa8e53217c39450b98bc641ce3509073102d42de02880b2a14f023402f81b3214e08ec3ba90b590be1e1a84ad0950eed42ce0cf8392a163017c853509182fe058c064809f0ee71ccc42e87268e2b024402580b28e271f4c06487150e791c263b9877b0e121c4c38d87d1212142be39b80c8a123424403a50ad872e03241f78737215721443e650a98ef6204c3e850a783660812852c05d21251c3e02e80eb045e032439987370e121c3c38d874d214701c4001812ca14301347fc509f80ba04b284ec097090e0372849d0930191426e428874ca13303bc1c28794a12f1d3484ac8510e6d424e39c901f02591e6e389879aa123001c1f7474990ba1d22847c07120d30324834871a8eb720e43ad507ba0f61dca846c1850259422e01d8070a11321743b9475790be1d5a3e4c85d0f91421e3ab908590be1cd2841c765032541c6838873aa103064406490690ec90566049815880f703d403d474f8e9e20e43bc507f825a01c483ec74920f7217438d50798322049483bc76720eb217c3a0507390c6211a809c097202541c6101906f8e261dea416c861105941b607c82c483f31dec06487130e7507c60f8801f03f10576049815ca0d706cc101415d822e05723cac2b501921e54834c85d0e65210e0dc82128e2f1c5c421506780d20e8482e5065804200cc0f75063809e3fa2830c98f0a72262282fc09302b9417624a83fea09b41343d7505b8d7a152c37641c58386071435b50378b1a40da82cc0a908ed415e42a87a190c21e8282ac6bf05ae0be2829c6d50d720d2437650518d72133c2a584f8a09f07fc7b2504d90c61e7a825c4c709d5212e42586a08ff3215c3fc48098d9e1be238cc7191012157a824c6eb0b7d1fd63fa904790c62022822c19f0b7d410e2b090418d42203442b884a9003218c400503f86c20d8c172824e8f47215c3d1503d8992158281dc58d015206740bc503983920a8c1275037833602a40bc50358542093a260c5890cc60f3c23644b7896e034426050338a6240c626284e8a05f007401883d8a05b149c28f81208103018c040502b8b0a06927fac3a91fe940a604b848f075210ea813c85d0f291ede42e87b6a04b03440d250238b424064295407d81fa01f2810c7cf203f20e43a7501d87fe406e30786190d6d406636c85a0a02f035406c8034837f06f40df86b6a02b01a424783fca027124421d50118dd61562807c49901b940362c28472a017122c2d0500981fa0692803c0fd1ff140162c28476a007199c37a50018d721b3c3764fff8b6a3ff624584be9ff7018c07f807e9ff3018c03f4ff782060e241634ff5812e123c21945bb8b761bd27f9c5ad0de93fc60d285af0de93f9e04b83a31fcd3fbe2448fed80d20e841ff4feb80c612241ff4fe980c6040403e4fe7889a121c2194fe589120ff2353c4d909b61ad435382f71fc707b40f280349fc3163437a4fdf854609427eec1c10499206643088189fb71a9c3338fd98b0a1bd27ebc4250ac93f5608f81569fa7134c26a8034956307a45584fd183820a8410d4fcf8992157a7e4c535094a3f227e6c335067e2ae27e5c1ff066608c2620c4a7095631027e4c3eb0835) (ReplayFast.packedGroup 6 0x1af437a52098b161bd2903c3ad07561ada902c7d307d9421e0468291210d1e1e046829106ae1e1a901c3a707b1480624483fea2f709dc8bd51ff898e157a8fec29f0df141ee0d790f920f6080a8fdc2d705ed47e68b18260a3ef041c16351f5805204e28f9c039082a111403991f1a1c2027a8f7c2ff027147b600e8ff8a1071d2484151eb80363fe28f4c59901b9479e14f82c0a3cb0a7c16251e384ea1bd28f0c293215d477e06d84b8a3bb16d40d45019a0321be28edc06501b947661ab8187028d475e16f8364a3ab174c32c51d38b4a12b28e8c39707d9473e0c9809f239b1ca43b351cb874e0f728e4c4950a4e100a8e3c5cd0cb1471604e812523871d0c39551c1a17e064a8dfc49507f945e68bc906aa37b1d540a451bb8bde1ada8dcd18d0249447e38f87432136447c03951b7807201c28dac445013d46ce3828190a363162427c51af8dd60d428d6c3dd0cc640328d5c1050b6a06aa8d4c52707f9469e2d28192a34b0bd40fa51a3825e1d3c10451a181ee068a873c0f721cd467e2fc86eb0c7546762ff8638a33700cc1ed5193902a1cf438d87d32325466620c8078a32f06fc0f951958dd615528c9c075000e0fb28c8c6b90de9463e097918d8e921cfa8c5c8152105442e40a910aa313139c09351878a0216828c2c517027d005e3a28016a307162437a510181d6106488051818e221e7a8bfc39707dd45f62dd81aaa2f7119c05b51798ef21eb41a051778bf20f728b0c0fb08c602da89cc3a107b944d6330827ea1af027486b823a8f0b023412c81b10f09447e0938531025d447608281a4a22f0274871d0e30e5544560b986f4a21f443c37a43a7874e0e9435b510f80a209e423580b6a2031a4423f84aea1ff09e437a50fb820a12e2193c327027543ce3758638a1cf12fc8b084ba864f1b84191432186421abc19350a9a1520fba871c71f00e1430602d911c8f0b0a1c3c250a7811244d2430c05f10c1425602f9094a123038c848501d80d24072389c4810e251c2603087088473023411c507f81da447a82ec28b20fd218e04790fe90bf0a5488b485d80c2430242bc10f21cd214604490e2909f01a482e412d830204b203fc06900fd21360349138909706048804845830243ca41ec47d221d20ee044911490730a3c853407580b601d2038c05b00e101de02d807680e7016c039407980b601e20a3c08b028d080e02f82028143022405040a38112028a11dc08d0475052604581488297022c0a543f180c20fc21f7c06107dd0276044809c8853023c21443ed80c20fb21fac06107e90fce03083f28413017c104420580be0812103c05f040d04d602e8134825f0174097413180ba04c2099c05d0265109e0478426813f022404f423f811a08fa215c08f085508f6046823c906b215c425482790ae209a401c8571005206e42b881a8e1b2144386476f90a21dba3a1c8510e85205642e90fa8e0f217438347db90ba20d23e0c85d0fb51ea63e087a88f271f043c947838f821e0a408c81510211ff640a87fc8fd720543f547d9902a1f623b1c8150ec520c642288309053211441447e9908a1fa23ebc8450fad2076422881c8e23218c388482b90c620aa411c86310451efe3df883c8fe71efc3f947c78f7e1f1a409c81310751dc64098770900f20e440347ad90721eb23b5c8390ed51c2e42f870a8f87217c3e1476d90be1db2350c84f0d41211e42686a08e23211c35040178e22005a386c70d002d1c2e38580168e0f1c1c00b50e581d2016c872517586ae061c1488372a2e7016c0bf80eb044a00ec0b090e4a0d7017c835508d82220174846516b82fe45aa882c4892209434e03390d2a2e3162c828505b8da6416a81cc095207140d604a90349fcb01a47f24fff820a3ffa219c097086502ee04880ba816f024405b42fb8d7e0bea109c067042510d604b84348873025c21c421b80ce086a10bc067042d085603382148433019c10c4255812a0952126c0950499093e04a824e84a302541284fdd812a3f72129c09504a513e635e84f887ff01a41ff413f80ca04fa041c063010502d604880b48167024405940b9812202e209ec065027904ee032813a8bfb1aec2fe44ff8d7a13fa27dc6bd09f513de35e84f689fb1af427e42f98d7e0be217ec6bf05f90bde35f82f68ddb1ae43764fd581263f520abc09302ad0556049815482b7024c0ad440180d21002201c06908050ff603483fca02b0ea480a516f820242828b6c04f200d3f460338fd08f0b1e1411d407d80ca01f2872d0e500e145ae045810f02c2051a88ec5a5083244728b4c5d90069459e23184baa2cb197c37a51638f4a1e464228790a11703ac845516188ce16ea8afc6630de94576333827ca2b70a2c0778381056901f6025807c8e9b1e24428874d21bd4566333846ca1bf061c02f830b21bd455e2da900aa2ab17e41ed51538b6606928a8c5b3034d10160348404a29f1bac2ab514d820a12ea3dec8130f791f8e3df87e28eab21743aa4ab38606088c559412d821a04b28a5c093226d45260dc9147854a44b6033912ca28b040c8a1c29d0589450601983dea27f06e40f947878f0e08fa7efc0951fbd44f62d181968e73125431640c98e72032203dc04b00c601ea89dc04d200d3fee0268ffaa273041c24480dca26f041c24580dca26b1dcc0504085809e0212899c29f058d)) (q (ReplayFast.packedGroup 6 0x22dc11b88c7116622bc21288ad1ee1231e11b8095012623244668ebd066e231a464c0970122025404d8dd51ba2109419b88c8916f236479b8dbb0b0a15ec45b492b9b4e366c1818da2916f025c048802d0036025404986fb116e24e44868919120e471c0a1809b07be24ac1e08daa908f211c6dbc7fd09d133b670d8e0902c6362a453cced114e22aa46cc6fb11b136a61ee8474920736dc6d483571205229e37d88a6a62b178c982c81d0f494b2616682ee9d7302440498eb8a3d7160c9644e6f9c2a058c6c14e19819647aa481c09101264c146d448dd82ce39ba466c8af0286240a45ec8bd03aa076c46648bd917a075c46e4e0783ae3aaa6dbc0951c0e36dc0b181651c3136de7038091012a361c0b08db6a6271bec45b4f378122024c6dd8eb98b0e067c0bc4ced99da4c240cf8d0a9ce719940fa4e718b8a08dc3214d0b912e1c044534d03884a157a676c0d30056084c014834b05d247d406a802d1e6e21bc989887d260e006c1a580cb1ff20cac43c887f10ea224c0a1889119da340c75c8d0b0a9e069497a4ced90ea032c00d8ff90056024c7398ced03fe088444f8e710c5e07d275cc0cb00363fe419580d5005a024c6818d0b1d76140c75c8405209b18544044d0b861608848264d038126340c1858d0aa627152c35c84cf0da640742955307812e024c2be93069e6f0d2c7ba8f3710f93dd643788790246223279bc88d10de21fc1a580d30056084c19591f51e6e0b4c049887911260bbc0a1879f1bf638143d7830b06b13cde1a58f3725f2164c169832b112e21e417787a70ffa4a2c4484f378af6225c169832b10f20bbc3d387fd2516166c4484e85846e10947ba8e8506163cda988c4250c8d4c3e275930d85de4c2e3d487fea61302440498174a60f13442bc5305a5ea0c2c6fd8e6f02ce366a981c60d0d6d4bd604880931d4a38140b38da29d4f20742f04e07812202540498da51d4e059c7034eab8b8a178a70ec0d301960b126d4c09101261ec63d88da89b771bf437d89248f634bd470e81651b751eae3d887aa9b5336a475553018122024c7548da702ce3822456c33711594bfe35f86f4a5fb06cc38352fb897e11ca97cc0970126135c2bc52f7807201cc870883a9c171b4c3764daf82ce05846d74da99c16059c6d452f582c2058c6c64dc382ca370a979c2a103820852978d07d213d4bbe14e92e895af014c05b4acb95c62b5c1de8acaa5db1a5434d85088393071c0e486b6a5d70234143873aa5d306e410a52e7820e12f2972c05f035e1c1a971c10307120b02970c4830736180c1fa52df8c060fca96ec0f904d202da96dc58508ae1bd296cc38905854b5e08180dca5ab125c20152d385360b12968c48909754b3e14d8267259b06ec12652cb87123e0a964c549125d4b1e2e285e6a58b01548e552c3888210fc6c752c18e06324295fc70318fd48de91b83eca57b196c32f8432a577041407b8d94a57300e4220809ea56f106420a8e98a56b06140888146a31301248c452b38cbe19523a0c41709ce1d0403952b1821a04446bf47418e82049a957c46724fd4ab608e905ea5571c2c38e473780ba1cda954c10d02ca43be0c2814721de04ba888d11121b94a9e02a8034a54b1754951c6df0d6d4a8615f8667015609fa94fc2870362096411d529d8d220aea94dc11702794a662899297892a100a941c48f25054a5636a83470dd94a4e13b82c981f202da161c2c9019e0b0a948c2df06bd4a3e2c680b102f94a362e185e2a517131429784eaa513208c40b50b98b8642e2943c58309ed4a162a79274a5070ea41ff5281894e3f0a1f0c5e1103620ba1ebc3d700420f8293fc0fb016d49f6029845907460f6293dc7a905d949e635985fca4ef203c3f4844aa4eb15f426884f8a4e71a742f0527185b20d92937c7f71032178434d84e8a4c3134427e525983d20bea49ac3cf09f924c626784fa925f133c27c491f879e17f248bc5cd0ca524160cf838c91fb17442e780348c8b191492c89308c8b24c448b880f10621fa404780890cd61914497891f120a112425388fc923f24c4930891f0b0a197c37a86b912691916047808d0c8949ae0ce80dc922f498448f926b0b26245a936c12302d149ae045808f0ac549a61228654a4cf09141af52658fd2203a931c2cf06b549863808930a4bf06ec127525d8df20d7c151925b89321a2a92cc6f90d9e24d637d8934a4af17143234565898e159292ac09101ee0372929c01d03dd49461d083fc9093212430451cd8322473404e524f80a602d2926c35706f1477608291dca4971ca43e5524987de44a403a524782ce0272922c28b07020dca921c6bf0d7607d2920c5d30ca548fe14583810e761ef41b9523d81ca110c02280a0a477161c0be5239807e102c1f79237a25201ca91ad2331f1a105c7c25233881610447c452318af616140ab801d016948be02580b4a45b024c2cc859301ba008c0ab522b822e0552914c66708e9489e2b98fd4a44b1b6437c5223813a47340c95221823a0b640aa521f81fe021290ec3810306439290dc1890616427a90cc1f103e60b6c17c52178742149c8df50d7851e06cc86b521581ce011422280a0a38f19748e35213858a484606d84baa2d303fc04150718116017c14a818720e1189608382c48bb7176c8b4461f8c3e189435b520f8bba1ada906c5892417) (q (ReplayFast.packedGroup 6 0x44e031806719b20194668805910d224549c58295061642bc85e90ab0026044c08a83f50c0a18049c4538b80c6337a187d0af21560fd4009839f073a42f418793888613180c14b90af21560fd4009839f073a42f4187830927131b943888852a70f140c44753858b6616d4674840d19cd4e0e3e790ab203e42bc005812ea703168c989537fa60235ca848c04321214df635886ab0a554dee35f8fe0a6f318ec31c85cb0bf94dde06b80cd0c7619941625375844221c29b9c08b21214dc63ee8774a6df0a543bd53318dba4cc29b6c7a105e54dae2c4892ea6d303340d54ca1804e006435e86bb07ba32829b3cfa12387102c7ce5177804e00648bb4eaf82ce470a6d6cdad1d5e05946df4dad82ce05846d653658e92427a9b1c5f50de94d8623486f4926b133c2c489348aa313c42a8535f8736109a680c0231fc2055a660ccbf19aa32f40b18cd2997f32fc66081651a0132fe0b38161197d4d760ed85e8a387027c8e18126a6b74d4c6af5359802a001492453578f460bb29aac5c30bc14d4e20784151f314d462bf92fea69b01a49a6934f881e105472e534d80d2018c9a5cce3080e33829a4c027003217d41ee5347895a1c0425753458cca1bd29a1ce43044238da73cc5031cf148e61cb9238a68301a403380631a7a4cfe782822b1e7d4cf6034806700c6103420c8d3ca6774604176533983b2233299bc21d04423562466c8cd25194cd616681d90b864a343659072a66722544418535111d4cc60348065099e14aa995c871265621ea997c019004a198c33381f6a65b16040a88176a65707fc44e532988be1bd2993c58b0b1a0f62992c5810de94c8e9859026a643019c03282df06514c7e44e888307d6223a98ec22504423c4a98dc30b10f54c661128870a62f19940f4927905ed4c4e452870111294c3e03480631abe0884790530181b2033425f52f580ce019419052a1803e084a3e6c7210f9e103c3e6524583064912430c28910c147d63848204a3ab386c12a51ad8a3604ea868c58102f942161cb840907d942060d7903b852e081281bc04f0101405e0108027005a00cc7e984fa9ee31f143ef4f37a02e0ffa75ec49707fd3ad630e92e89ceb03440d54e0988b231be1d1843298db060c1bf908097431b6c37c45738ae6417a547c1c5042524960c281110269244e1d886b6922315d47fa4833851e0822408c18902691b0e249864b076210d2360c831101d1a5e09d83288d2b1b0c36286c70d821a5c34a86fd0df61bfc7048833102224942cb8ba11222244c63685930b321be463086890cfa15842af80dd18de05042128c3320762a3c0a18e1b178924964928923190a2ea46338bf50b36167c37c8c750d1219f42b0855f01ba32240a08425187e40dc5488143178e386e16f83609c1338244928923190a2ea46338bf50b36167c37c8c750cd61a2433e80dd191219043218425046a30fc9508b2d046e4a445e34e098b2e2e845f38911122631b42c985990df2318433586890cfa037463786410c86109411a8c3325422c9411b9291178937f63d4885b0dc937ee4d889570246289a6eace311c6e140c6fe4da980ca04ec01480dc9b4b019c10a802b01b9342e4c1809b128d24fe267893b8dc21ada49cc4f909fe134c1ed4937877e24ce2e285e08d331a5c34c930e92570ef42f04921888e246e3f5881e87c317141f0864091ff0b7417d48ed8b8a205c415864091c319b42e3864091bf199c058827e91af014c05d48d5812e02548ea489f90ea21f444f887f05a6229c32b88d711aa1ae4069802b042603540658097012200b401480950d9607fc31a91c70cca22dc470828105d217e485085ef07fe1adc26188df0cda171c42448df91be23fc19788eb9a723d242058f4a91c31b3c46b48a38cda228a46ac8eb11aa24cc0ff86350122025433288b704fe0a0447082a9039a0cbc86890ca91af034c01582130cae229c06a8097012a18cc8e388b70d16235c47588d5126624fc49c833703fe239e79a8f4d0c7e3d4a46bc0d30056084c37d893711da235c49d88e703fe19b41978f529213171446dc5e3119b49ec41048b78122025433281e90501195e43f887d1a16195c43b8eb910de229c45b91f511b6050c8008093012224ac04d854f119a16e42de888911bb025c048802d003646b423748db8b26224a32bcd0b1d7221f432b88a723ea236c45c890911ba236c75c88b901a6025401580930286246c49d82371d7a39d418182131d69246e04b8095238e197c32c85d30c6124268fa80d3012e024404a802b0126242404d8921046e24ec2c9891b028624ac10d8d9b8ba619f432d4921812202540498da5028623762c9891a91b3075c2f448cd8126024449592f526020c0c46e8dfa919324843808938918f0e6c84248b781a622ce0158212915f0b141c948ad8a9a382a32bc6570df623aa32bc8a711b2195c79b93130d7a22b437a85831b7522b637d93070122024c48c8143115a08dc49c865f120e026c4598da6915b1bec04a8093116d195e46c8f37115a4c4c6dd88a723ea164c32b86fb012a024c45789191272050c11b88b79d7a22ce19b88d48caf1bec06a80d3012e024401680950056024c48389190136050c6d2892b046e086c49c867d0ba64af432b48af812e02548e38091005a006c32f8da8915b229c46c8f37012e02546dd857b0b0a) (ReplayFast.packedGroup 6 0x127c6d681570af6059c30288011bda105c2d88df48c0b01a464e86f4893f057c03480cd003202d42c28463093e32d48e0449f80d2105c24f85b11975127e0668019016a16148e0441d80d2018c0898065192e357c67d810d083a18146ba849f1a3a0604097909b0ed24c4c7ed8d730b6e41ec071902aa0f716dc2d1806300d2019467d8181192e064c0b3902ba382332a7edc5a300c601a40328cfb03020434097909b0ed2325c066801901e2064c0af816702c2332c68680b5016648c480144a182ce1282491c0cd003209b4059490b811a06cc38544a181c6027a24fc06900c618146ba806519f604347ed937f26d2018c034806519f6359c0c480671a7a0e246a982890616242c079849f217a217c0448d0d02da332a24fc49f0942248a7edc06300d218142d98d74921703348a9460580c601a4066802700321814271853b09ce35ac1ec8fdb20f640ac485507b80c601a4011907b111e2254686859102ad3f6e30284e3004e0064034806309ce35ac1ec858d12174d240348063192e1bd2302c06300d218144858ccb192e033400c8fdb016a02cc33386f500d2018c23284691ae6104c6b5507b80c601a468e816110d93f6e296888b111e35c62c5892e9217018c034806519f604344858d0d030a463c49c490b8082018c034806519f604340338d3d0046055c0af81270e7e1d2490d8d668c0b14b493a890b0b224c4a20ec11300c601a46af914f083a35cc83d8d75082618146b54939808205940934605925a16fc033806900c634f40328cfb01ae3fdc6a982890c0a06246b3492d804e00642c1892c8c0b018c0348d73192e035c02c8019004a16fc37a8ff7269217d46a984f9127203cc7ed843d0cbe4b6c235824f1ae2332c6a4847b0082181283dc06300d2453c2808d5f232a153c83d4eaf82ce473a20ec11300c601a40328cfb229e16d468e810d01b2033425d843d0b0a10746ba8531111613fc2318ccb0faf01040718eae883b018c034849b1abe14b437587d70839453e0318069229e357a976c6b109f9453e280806300d24ccc8a78d74a557133c27e4d1b9a36347c2038d1ca3831bd48cec0d9019a119c25d51278512449a8b3c40719f9449e1478d44a1c70c2c42250b1a38201c242cc25f01411f5e3eb88a910b23962848c6eb20f722a437d88a49e0b17e40f94ef586f6180272ec5bd2601396e66e8e53081e395272cc6950dc938c67008d5f082e3e62700c41108123572493c069124e37fe6ff8411081e3ea26ffcfa308323e8265cccb9082a32d2680ccb701b2035c0668cd30975339698285e8996f21a465b4cdf851e42c2400c0d9019a200266ac22120f5334e80182c499a3118437a4ca1992603ac03480671e0a373401e825f21c620ea649c2a9044a4d02496c58507b1249e03480631abe358c2068d60923b10246a94861843a218248ac25b04be3492435c67d0df121a601380190d7a1aec1ee480188c212ea302c25b214d180606b80cd058d142636d93208a0f3bac2078ee8899b3bcc2078ef489971aec3318fe0861316c47ce41b786163ed20dac06900ce3d8499e8f5e822b3cc420c8f2e82274c4c089806900c6338c08a8e6508321054076934d036a018c0348ce31cce394c37580671c7e22a40db85970aa906de432805923d60f3c44788990d8a1b9442a88531032200497685090bca132c266803d035e4aac87c41b580d2018c671934d00ce38fc013801907b617e49ba8e30822b018c034811319c6036406693010b6216d473384171cba06d444785390a6222a444592850c0a459c0348e0f022a38820dac0690b6a3884013801923d616441ec860508c6383c08ac175036e3642089c11327020454980840b194210442078e611cda009c00c8025036a38d48bb85f903e613d480183da836b019c720822111950456089840b0822103c9c083090c02395473686eb0b66388c07480671c8239540328dff00b2223c43288a907d6141428383e70dca214c08a81b5052a3962300c06700ca16b42d88e631c86380430084f90d5a1ad472d83292635181606c80cd0046055c8b3923a8c03019c8bb934310e10c3e06c80cd09750c268f585011942019c0328027003216441848dff1c823984736917726920f642d98e351a02388c70880e9022243e483e884a8613328401380190b6216d47318e2526920f642318d011b2e05d470981b782c621b2089c063022606dc989854d19d21034204860119ce0c2467041b782264e0403181b7081a10246738ce10c022254184c0631926016401380190b2247ac9c28fe722ee4d241ec8cd519ca335c21e84631a02023c2408cbd2122334a0dbc50100c6324c674850d0a2a06dc8f585ab0b62339c9a693490de906de0318cdd124e4c04673847d06120c3c8ce886b036e2472187c0cd00c603c40798cd5224e336a184c06500c633440c48cde836f018c300806719b201946688c9300b20c241878ceb05964c0a089d3812626018c0338cd900ca334466e80d900b24e1466a8181270e33a42d88ce7269a11f420380f10dd6044c1f585050a0e06dc30081b50112023c0458cbd19ca334c2ba8e088c03018c0338cd9052a337a0dac18101921cec3b5906f036906de0318ce919ba1bac0338cd9035e06dc08a8cd7102e214c2fc85e50dca24b20dac18104120bfc1a8837b032d04560db81b50e21)))) (q (q (ReplayFast.packedGroup 6 0x4a4050840b0822036406b80cd00ce06347cf8caf1e9243e48458f1f1ef60b1413a84bf036b16dc37a418d900221a406c80cd265212ea094c18d036a04a44938869004e006410083d907b613d49b1420188ae115437a41298226028420780651d2204340338f4f124e1c7483a871b0076016401380191f4a023c1cd92e512163c8c7b991770bf2138c27a83db024e04a40af82eb12464cbc23941b5831a0e1c38d87490e3a044c01d80a10822019c032805910ca08040db8eed1d263d44386812d030204347d38481073606d2100c11300ca219438d87490e3a0284207803b00ce01647758e911e9e04b40c0810d025e0f941f381b5836a1c2a0dbc5b1262506d61008814831b0284207840b08223e7c18480a10816103c9808f9c8143063405081158b664c4a050c41d00d202840c683871bfd02860c6841d00d20b040db849d01423e3420c8f8b100221a406c80cd1075028624e81b710d20634089841d007602840868115093e06d4845871d20ea32a43b6c0cd004e006405a83d902be328a386c02700320c3e2268fe724ea0f6208ac0a1021a03ac01d80691ffe06d4112908b0e361c743a4872920ea1db418781150e1a37cc20c8df48e1b06bc01380190e1a097c21e81dd0bbe0f6a41dc5bb097d1c3642c870c861f006401291770bf207d427182eb02510286075803b00d2019c0328019004a3a0c74f822508323a74038871d0e52127c6cf830f087a028412b825f1e0a39f224fc86901b2439a24ec41d022606341608069036e467c649803b00ca127c07680710e361d2424e93191d0e043490d92cb10751276034919f058200ec0338f3f00ca01a40338e8301da219402c8c9300e21c6c7aa828b0312205424e847b110e328422c8f5c907716cc9b4470d80d2019473e8f25021a486a24fc41d031a01a472e82c100ce3d7c98c8f8a836f063420e80cd00d20e1c0db86eb093e40440d285570b164aaa24fc41d00d206341c385b3036d0e1e2da93008583035c7fb41b7836e106420b8fba836f3ef420a8fc4833306249b7418d883a044c0348067031a3ba476e81b71dca06641608277070e09cc76b8221019a006405a8069194e036437a88c50b0e12e446584a51df10e1e160827700d2329c37a846508d2127a160c0d7019a0b120ccc06900ca39dc08680671dba00ec02c8027003236fc04480e1070e0664395809d013e095c21e82c11dae43e40d7871d0e1641d41db81271de6138c1ec42c180d2019473b80671dba035c0668019004a07bc160834510f60c2c777419980d2019473b810d00ce3b7484d8198893f3bcc20a8ef8870f01a46df80e100ca39dc08680671dba00ec06b80cd0046057c6d6815506aa3bbc0c482950616486c3bd875104421ef476b837306f60b0412b82671dc2019c0348edd03660a3c070808900b2009c00c90dd0f121e3438f870d0e5e43e441d8ed7087a0edc8aa8ef2836f044c0348065031a39dc08680671dba1074845871b0e92066690d8eee831b044c20e806900ce0194074849f031a06dc64e81811d063a1c9c0908b0e421dac1c38198993b1074089806900ce01946528f5f1d3a3e2c64e908a994b107408980e9007601a40338065082a4e040c987690e3e1d0c0388c93195a422c7418ca51ead32b603480651f0a3a1c652d177021a328e2718126836f063420e80e9022600ec03480cd00ce019465281b72702328c6588f4b1d1e4c4c9a981812162161c91d910f261d328e089841d031a06dc20a849f194a32b420c8ca3021a3bd465a4cad80d2019c0138019036a32b465c8f56994701a403280270032328c74a8e9f19731bac9938ec4996b03a401d80690302436c0c890e506161da41108faf0e863c9409384e322ed06de0c6849f083a044c034806700ca3d7c74e810d0c020dec0db90da994b06344364c9d830203a4390876b2702064a0c6c49f083a044c07480cd00d2019c03280230032057c0b38161031a3d7c74e8df31d920604059815504ae0d5464e90b704d23cbc7bb90f9035e0a3c8884c9d80ca01a474e80671ebe3e2c65a82250ef63ed20c6c11302ce057c20e80e900d20334033806500b2006420a8419193a328c7478e831b3e3a5474f80b5016611a4375845904ae3b1474d8e87196a023c23d908b044a1c6c39188150f36063415a4c9d8046057c089841d082a32940ab8167093e01a40668067003232740da8dcd1eae02d4235806900ce32ec65686f4993b0604089815f0046107420a8ca502ae10640b380e900d232e46f28ded193a37d43758cbb1d8a377465a82250ef637aa762d3770de932ee01380190afe13d41ec4cb9893e107465d80cd003202d405986670046055c2bf806908b232e437a4cbb819a006405a80b30cce008c0ab857f08da21a437a4cb580d20a2414a8f82994b05840af8069019a00646528dad1d8a02d4654c46908d61bd2302d08b051241a224fc49f030201940348ca326023fcc2d68605233a05f4436449f81b2033424f84be9927324c0349341192f088478b449f883a044c64b8769196a127c38f80e9007601a4033806519523a0c656810d223e32ec7b04ca9893e03a406c80cd211643e46548cbb10da12ec06b80cd00d24a3c23182c5246932ee2db91c0995301a400c8025248632a265ad23b0c0a21b264bc5a3083a03a40c9860582be008c0348113083a) (ReplayFast.packedGroup 6 0x48ce91987fb09d14c3e07b80b2a4af08d492b530da61a13ba184c3091b094c0609191cf258d47368e6881ea5cb0f0449952df85be4a4436a834910ca0c8a965c6d506920c8a95ec3c10bc12c0e58181db1d554a9616682eca53b171498a524d813205aa923c2cd065a0bb2921c2cd065a076c176491b8896246c2f35233903a24ca918c66b0c8148be02880baa44713142754913875e244a8fac1d91541470604d844a8fcf47043f351f380a202d28e7c81f10421ea43fe91cf05e1478e0ff83bb1e91473e34f84eca39b1ff42774ac7865e2b1a8e0c81b0bc146d60ec928ca33f0f04818519d85be4a928c7cfb91f6e101c7d9517b8db21ada8bbc6d10c59456e0c78a48a2ab10ec2438476a29f16241e884fca22f20bc40d893297ff2b3c3828ac097ef2fdc38086fb18ad2fde62a86fd18b92fd65fa87030dfe1c146464bf597ee1bf437d8bf497ef2ffc3808bf696932df437f8b48a2230a6c12a510f804207d2877d30b09d143062c29190a1631ff440f509189260a8c84850938dae18b2848c255006610ea845c53d0a7e3082843c11702ad41ee42a87a10fee0bbc34f84eaa0bb041425f503b8b8a32ea81cd03906720cb455c5039958a0cbc5c55035a6da2152815c4db0d6d1fd626385650fea13a2808c12312913f7615f828297c331643818be0968b2d143818b5e8c0f0fac3034fdb877e40ca7c1c3fd0c592fce5f987050e0632225f9cbf30e022fea7bbc3d31ebb07ac2fe4b7b96921c0c5bd4f558246255279fc6fb19113c96198833d12c93c660e082a104a93bd61a7838c9de714ec29e852f18293bbe29d852f14013bb629e852f16c93ba602a91549dcb038c9114ee1830e421a3c3c1870f0d3b5e07690c094c703b4531438781c60e1a3e6c0ed0f993b16079929c9d6703a40c94eaf85224932389c0ed0e2524e6087893890b3010c42c4e9b844e4c7246ec58511b924fe35e893e9d27121496f4e8f81ce46d2741c10725a139f608890ee9cef01049234e0181ce47ca11cc291047137fe077905c90c71204431485d85262172428c03910a1329e0e18ca692170154485487188f621c224ec0f90939128602084a09bdb0a7c7fb4deb822e46b26f2c1170271377607d917a9b8703fc03f4dbf85b20d7a48bc65d122d181630886049b63193481c4d9f85423f726bbc05103ed356e3018ac89aab126415180dc9a5f355469782251e31355610e82211aa9342624a851324a134060ed826299ef06e41094cbb83b2178a65cc6cf196f153c3764cb59036178a658c66b174132be14e8218995b00bc00e81f48e671ccc000800f246d32a600e803107ba4dac1ed4ca78626085a652c1b9042d328e21991c699434af432a4c9d81d62b2264cc39707e1325e07d80b8992b09648ad4c9389260a8c327868a95934d648fa4a7d835e087c1014833836620ca100c2011b863aca535c58309f129a64f4833b134929961e083bf159120ee01c883a8ae7047c2b94a63883216942584927835e0a54101492381ea48ba485c267119717e4462c1bb03e522562eb8034910f0e847f24871873210fc21348698c2a3af2432c1c1206906d62fc805503e609bc0da86f508be12da430c2950602425241dc0e1222d200699f8225192d1db607e80828e1b197c2ec842f0ca51a96352870d14d6076453a470d83aa075c53e46a594c629a40ed8a648c0b1aac35286b1038a127e14e8214893b09a40c6c05301650456041808101a200841fe40a18c0640ea02cc065022a0164050849d0822103c750840b031a3a6224ec06500c633fc206840919fa33e4400931300ca018c64a8ff2883b16340be43e782da02d202cc059022b424408a43e5898e13a21c3c0411d5d0c260d78860858316c42ad85a083fb15d40ab412d830203bc39b411381c6473202cd313014204b42078411081601647e1892d022a16fc08982c11f21044e03393191ec9016698981fd2626044c09680a1070e16b4432840b0822019c02c83e706123d6c6808ef7246603a40c0860486130284989812d0822102c65b88011fe508060b381611b6104b698980a1025a140c0fec597111d04b6089810d0142018c0fe8d21030204b423e83e907ce12046bc889d111e04bc6bb93310e961c3444587291ade0eec02488870942114c667412d80c6044c0fe8d2100ce350c05083e510ca06040318c9900ce350c08680d7019a0164096874b0612424c07880e301de35e46678d59040235bc1cb80491216352c13482c48613019c0318d43052a35a20fec1150142044c03183871af2101c23e8d6f061210740fe849d031235a224ec10d00c6016484f90930e960224047800120ea333c6bb84590ed907f603180d701e607f222bc59320bd107603180671a860f961858d688613019c0318d4301ae0a240fecff71ab106de35686b5065104a62a7863a822b04a40db8115124d04a60948063036e3584050847d0226019467b80d7019a016468c8865030203c49c088950612426c09681fd01921dac0c9815f02c248b468441fd80c6019c69c81fd10e10c26031806519ee06040338d3900b242bc14a8d5a836f018c09480a1031a38040db8d628403200406c80cd08c612e449686f4825304a4037887082530284207811300d2019c00c802502520804493936719663d3c87c908b1e463dfc8bb85f909ea478c0f942018226)) (q (ReplayFast.packedGroup 6 0x2c0e82393e28a131b642cf86f9207e024c2cd92910a120b7c99f90191b62148406e917b03361bc4836817c91cb445ca10450b962a2fda095c2d90d7e40fc0a086f91b7e19ac9c58235098650843608560802f40fc0a893b9002e04ac2859391272a23946328b2316c22e7c62f85c503b60b3419884c72675239600b850b0df6322400b812b0a161bec9ca8b73098a14cc9dc93910b8a2ea4471c2cd06624e22285c017162a29421dcc2cd06624cea095ca25002f4ee481f815102822c540af86fd0e0204ac9ca8017077228ea1e1c32b26750ee681f81510282297c26285c518fe40f4406881b28522c0a095c6fd145d005e5b28b6d11ca238c5be8b3f1dda131481e85c50d9a4fc4285880d07720f0c09587f9106a005c945534d85b24d3290ec225243950965fa8b15829a2c549fbca4927df1c0452a4b15a84a4fbc58a8a4c996b4fdc3cf4b15a73a4fbca1793f90b8a166c51e903f028226bc51284c70ac2203440d8cb503b624dc58a53efa7de5096a12942ea86f4ddc06e53efa07e50bc0a0859b0e02291451693ef27e20efc506542fa07e05449e752c7a60a4b1a285c50b0ac1236e36786ed0656236a9d2c2cd0b8a1314366942ea73b4e949ce5435a1624b1a223d265088d50ce38c8816a48f0d1c17c518183b60b3426486cd2302491aa18c1db059a50be38888171d5550b6366942b859a4602884c0972211211e1df8846a84b1ae40a6858b0dea5094334533383b24ccaa14c2cd0d9a20d2a13c14102ed50962c69050a8471f6440f53afa75e0cb419c8964a8431714321541f83ae258aa0ec1db1211506e07e817ca833171c365866d282f07fc304480389322022285c8030a1550562b294138d821902a08c03309c1503e40482a31b7d503633486f4a7e34fc49f1540b884a111a92bc5531f851fd621283c107ca1fd43fd81411062495c1b2453b8a7636daa04c6cf273150169038404a8030f049f0c3e50e2f42c42f4414d8e2e05349cac2d926af40fc0a8934d9b7e50047e0c1bb05f537c61a882f8901f0eec7e18fc1088237c238bd3e1272a289435d934d27c2132ca02903f27f205040a8880909322854404866b147a131c2b0880f0e2e18bc345829f07160cac9ab8a4f132625d425382af0d254d5e60f8b15159e2e445a993df03aa0b349ab5407894e111a5e8cbd10e063082a02d3e12739500e3818a4ea7c31c049ca8a2d27d61c042658a5d0e0228743808a4527c228329f9d3f313fd4fd69fa8a04a80336fc127901981b60a8c80c53ff8dae1be2561c2b1055e2b0a9fec4d90d6d4fee823814127bd4fe616c834b05f14fde8238560a7eb14c451853f38a6a28829f8c80d0ff20f9298dc2cd26354fbe29d8a0ca637075498d4bd5895212945ea4a9f85662a7a9f6c05302f54d3616f933f252220249a68db10a4245ea0a6c14d27d7054481f53e7892210d29e5c3bb206505360a693e727962dd29f3c14d05ab1bf49e4401785aa005c092414d829a4f9c63b93e98e0231fa9f3c6fd0df631d20a6c14d27cb4ea45285357a6ae20320a6c6fd0df632240a684cb27ca131c61f84250abe20343d18ba9165a0b3419882ed03aa2bca951d2a30bf948c69189224a7cb4e545fb53e1898e109429d83bb094a13a43f4c4470fd21fea951c6f327c1053670d814d25454f8e2638560a7c305dc0bd80f7016d4f7e2638fd6a7bb007c01983d8a5474a4443282df0db64cfc5d093750b3e148415192a30d154f6e29086b6a5471aec2e592a2a7b30f2c2fe53d78a7a14fc50253d5855e098262bcc77098e315a9e9c33b067a25a29e3ca51141e14ec5174ac7867225fa19acac7133e268c19a89b8a5f7024404b80cb01aa4bea9d3c05911053bce9da835e9893312477993c3145d312662493a727a54efe9e393be9893312462b8539180d4e9e299853f18194e8e0498360958f4e8c9d38ac6a7a7308c2988c68a7a304ec1904b4f895212ac5a753cfa73e20229e6c491086d4f2e3808b7ea7931bec5b953c781ae093a836c35f071e0a6c83653c5812602541b15395a72a162c9b1c6bb26c54f0e29b854114014f06267917aa613032c0d59308a77f4ed401a93bd829a0d829dcce1b029a4ee29ddca050a7228c29dcc13b267d4ede06885a0a76b0b941738034a767024c048817aa7630a5466a53af937a0cbc4b453ad835605e29d5c58b09f940fe1b18361012a1abc81f53a786764e9a9d4c70114c14e9e19689d0958f2b1c5c653a58e0a1c044fc53a386620cec4de5155a2aa11d29cac58b24c2162c9ca84fca7430a6c127539f893216829ceca4f27371c0c4f85399869a1bb29cbc6fb149d4e56267938ea07f40fc1b1939385461be29c8c6c50d8e2e7a99fc2df0db64cfc194538f8d5a4e362d084990df14e2e1af8db10d6d4e1e093907703254e161d18434a7030cc44e4537f8952129460c537783360e3a9bac2df0d2d4da60ea82eca6cf06fc0f7534d8daa0b7c1af836110ca053434b5349874610e2401c803101947d60ed91f4a6872ca45f79243174d4d0636f85d70d6d4cfe432835ea6631ac43569330a67b08946b0533383b62a7a998c20f0c594ca699485e6a65f1b7435b5329876a13f2993c57d09a24c8602a84fc95c7076c0ea8ae2a63b131c6dbc3bf126e36dc40f530187824c0282cc58d20b14c6e19782eca63301541ee53158782) (q (ReplayFast.packedGroup 6 0x1fd6a0781f3004a49aa37fc14d0787067c77a412b82560f0c360c6fb14b90ee616f8aee82570f0c37d85c5029a165c81f8695277205040a8812b05960b641dc8b0f20862c521dccb1d17362d7c6288c4b03b60ee2095c14d0dfe067c1c7903f02a2165c9dc83c30df63ae41af829b049e00940198b1302562c3c58a87f5136e238c5cb901316021b040ed83b516912c565b588e3174904ae58e8b9b16be0b340ed812a9627053437f835f033e0e3c14d8fc1049d2c3e26384c518c12c26012824e95df05340cf906d2475238e2e288e2908f0b34a0e46ff8786158637d86ff13f10f0e57788470d5205342c3940d029a165c16f82d90d5e0b2c58489b90786053475c819f0b2640fc1c786f9071a19ac14f832b14be05042e28b0f164650542b08421101a1fe41f283b511521b02587cb2918c62e9c0ed84c50d9a4cea1e1c14d05be0b2c6268b1f18b62e740ed85c50d9a067c2c98c53071a2c8c1e14b0985be0b640a68b078b262cd45a68b070b8a2c245918b1913f52c2663184c518bd2c1e6268b1f18b62e745f18c5309922cfa423c14d0b0e4644334814d0b2e211c0a682df05b2164c57f8be116f62f945838b330e062c3a583c1db160e30ac5d68bfb077e490c98583e4960f1c0c5e983bf27c1211e0a6884715ff067c1c6838f0b0e202414f82c5096a4122423cb090b8a053416f82d90596164c57f84c716262c1c3818b25162e211c5804b139626076c5a483bf162a2c863818a0c962b2f3c9d28b849627131c2e28b1316c62d5459e88478d9a211a589c7031b6e2d0a57fc5c5162a2c8457f8b13098a1b348398936962b2c540ed8b74962b2d1c3818b6a96130b7c16c93eb1611181e336860696132c245b285c5168a2fac5ee8b8709922c52577cb3715dd239611a88e4969350d41f24b07961a4c745834b378b2e053259ad2c117f92c563668b14965f0d2c1c64b158b8a50c2577d3eb029a4ef49d1858715de067c81f838f06be0a6c127801f004a00cc2708b2f162a4b740be4b158282166421d86c1076a291c5918561101a1fe41f28a2e95df2c545774b1985d61c0c59b4b158d9e2c5438189fa962b1b3c5304aef962a2dfc5778b2316922d6c9dc8b19166a2ff46228baf078243bc9214b198b8a1fd45ed8b19186a2e345cc4b5b989a2c7c62d8be30b8a2e349dc8b9c96932c545bf8aef029a161c62e8b490d7e50325a4cb5b0fea2d22577d3eb18fa314c5948c631876171426283c109d21fec40e85e703ae2bba46cc3bf11b12dfe0a685870cd2464258acc5717de2c8c58a86bf169a2dfc38193b9166d2cfe2e28b8c966f324459b8c71167e2ec42e2942c971b1b34a15924296ff2fbc5918b150d7e2d345fe8be90b8a0d840a093b9171a50a44068560969b2d343818b7e962b4fac0a693bd27462c52632c70314c131765f1870318b92fbe9f592bf17dd317e5d3942d2685315e9f5814d277a4e8c35c8b15927a2c52584cb1d0e062c225f5c703173646046254be597d61c0c63d4b7596ea1c0c63093a517492dd65c493a517c92d965ef870318a12cbe35c86cf16292c8e26384c918992c569c586f895fb1afc9f593a3029a503c17d81bf03e6008402a90130d8124f635684e1004e0e9c1d786c112534e4c1af46c18b0e142c23780a923d1142e25a84b301b90b962c584f8829b005c0a682e5162a142c64145098d823f5a172c6fd002e2c540a68701191d005e58a82e5125224f400b858b05ca142416f82cb0d6a2bf437d938109fa0ed459181db16592c8e96382ec95fb24f4172850905b24f2249ecb1514a20b9637e82e5162a1c0464842e58dfa17142848b15002e2bf45918701207e489404981410cd631fc17286410d82158a172c421084a311c2c582e705ca1acc35a914f127a00d41e484f70a260eca591c59b15fb14249f586af2719142657e8509162a24a679f8c8a8a13005c35e8b230a121bec57e93b9165a2dd42848afd270224a21dcc4c9077124a62848afd27222dd40ed86fb0b8a005ca12858b05d62c541af823512522d943c7826105520d3c1c5492989860ee45d44509802e1af45918b7515fa2c5459781db125231dc2e28c6909924ee45d586cd059a14225cfc6dd0d6e22562ea889491c71b1c4714b7596ea1bec57e935716e52df61e484fc96eb2bf458a935716e92db601981f28d431a841a84afd8dfa005c57e86bd16452d9640d87a305da1a749944afda7722bf458a935706c226e4380814118e240f44068a5f09921714a148bb09647133c36c938b24492bf658a8a47125305441b046a18b164cfc9dc8517125d142635087a905da0cbc57a412b846a0e341c7832b055247e41764017829a005c09585090a171bec64045098dfa04ae00b814d162a295a00bc0170b362bf4095850b284a40fc0a08b230a123cfc2e2892896c341cc94649298df631d434a8b731752131c16690428257005c2cd8afd0db22c546458929165e31dc62b9425207e489409581410b3e2dd4284856103b62eac40682cd0f460bb41958b6495fb1bf400b850b16462c545b08afd166a17142cd8b29207e05049f1880d103632ec5534b61a84a142c00b8b61098e2c54591903f0a12489404981410b3e158440687a30e022dfc0ed8b6506560bb41668bb096cb0e2c1c6829f11524b5a5b0cb150b364fa259fcb7f24862ec2591c59b2699) (ReplayFast.packedGroup 6 0x71410b48bb812a024413d88ba9d8718747f64be38076043c0b080e902922f8c0394eaf994e1014a0280330632085a74dc47d0a06421274bc0fd0b7d3a5604a82a101b93a3e240839b07d939de08b81fc8e8300ec3a04df1872e102427383c49bc303ec2438453016a00842194dd98b9a19526e8c7f70fa936c6813930b251533e6075807499230a541b94c8f81d20644645d0bf00e50c4616983690621321e33292ed0bf9320e330926898ff18a459f47cd88fa1f3263ec28d1d8931ee0c38eae98f3199c7bb4c778c9e424248fc663123d2166072885898e7038c73b4c71830648fa238c05d270511be23886f308dd31a630190a90141318e0c08b8498c3105401f807298bf1de43908071000a081262ec7cd081e407c4258013000648da62dc2bf057a037262bc38f057e40fa62ac6d70d121be2629c123204d313e16e82f8989b04148644c458df20a8c4948363023a055a621c6f9187b0e341c58c3b853e4b5a61bc6f9053e433261ac28305020af412a4c17814e3f725fec05302e92fee32a8d9f0c592fbe5d382c497a3024c0488bd088eb024404b847497d74a0c900846c96ff04dc5bf41218d5a1abc0904be981ea02da5f2c8970a8222125f1c7570e39053e2c0814e8c4f189c35b4be1833e48ea5eec4c709d92d361ea8b4c97b70b8c82f414fa5f2053c01a4b7989b20eca563c6e127f90cfe5638b7927a60cfa5b4c1ed16d12f6611b826097af0f3426984fc97ab1b748154bd39ed23c3412f8dd097a3032c9d64b8d812e2e325d7cbaf1eda378412e8f1c975f2ebc12c825f1bb12ebe6e4825b1e212eb614d82509277135c49d4ba785360a7c32a4ba3853609325cec0451d1d2e6616c82f8972b00bc9294b8d874600d25c3d381135d2e16086812e97033bdc7ad8d6f1f12398c8b98ec696ff213c29543af875e10ca5bdcd631f0208947a84b79a7a6268a5bad05f02ed0c9e193832096e3355c7c3840b1f15141e2838d18829f160426f814f0af34f9c2bc4b69969e0be25b2c6df168a1ada5b1c03b00e52d760c0873696b70e845a74b29965234a474d8f0296b34f0c9dd423183aa08c25abc1d521952d5608d86b6969f0b6c16e8034969b0f3459c4b4585c22d125a5c05322c12d2618a86b6966f144435b4b29966e2ca25a2c2e300692d0e24584b8967f0a9410a4b3d93fe14f45024b3b9f523e9c7a88f971f46358c7d68ec3052e180c0c38712967323fc17d82db00692cde115821d1a712cd637084db05c61ada599ceef27e52ca679d8e9b1a992c8e17486b68e6701843994ac793722b1c4fd433f867e258a58fc9fb13a20ccc4bf4b098daa2bb257ec58723212bbe33086f495db0b8c1914aeb859e0b345c04add835605d256cc1190a552b560d9878695632bd40ff8c8694d349ac06e832d814e48ea013c245004e05c60a88362804f29a435d85cd0cc2091432a86590926132c21983a3160e17f40f481cd004e00cc0b88097084219ac0af863d0d0a19f4577835f0426037c05382cb0d5e09fc15492e702061bd42c58bf515d62b74375832d0e0207a40e6825715aa2ac481c8de91e9e3dcc7ce804521ad2ac60f48b4b15622de45918b3c95ab2ca481c8ad4865b0b2c5768b1f065a2c24349883f10162bf40ba432d972a2f5c1968ad8963f2ea45798c21190a30fc62a903923c52b7635781e927312b565948ad517b22e5c56e8b1f18852b565ea84a5172630a458f8ad496532d642528b5495b32e545eb8ad9187a2c7e7e590cf05d92c262538bd095db2abc5b88b5316ba2cec5ab8b1f16e52bae1d18aeb27321bac5948701174a30e45768c7920724dfc5844b2996722d1c5568b6b16d22d3c591c33316112bae6398c1718ea2e8c6278aeb186e2c7e0ff83bb094e3d62584c1ff1e9d29a635d8a68960f09149484afd8282158a577c68501b905c633083b902e21aec3308fe087731aec9924171848a173433086590caa124c04b86bb0866009c122866107720d8c06e82bd04fe05c437a4a698cc21bfe2c386f48773029c15f827e848f27ac4f4853113d9006600c83b9025214b400c82470dc61bfc0a6819f1d720e3c6df829b15dd091e0a681290032165c2968247029a161c0cf85bf096a0e3c37f91e51011091e2968247127a0cd6367834b0dd9006609480190a5a0cd2012c025145524f658f8a2e866b0b7c9d1814d25222e841518aee803304a419a801887a314fc5104335829a0f442cb9061127a28dc3718334927b14e45348a0b137e211c4d243359356271419a884687a31b8c16c8df08033006409483d10a5a24f40a68597160d24f60a6858716110f4600c81290a5a5022012ca370a62282a00cc14d0b2e1afc16c83d1127a2c8c3678afd004a00640f982fa96470f440948c5d163f283c2988a3a963331944fd493da7d64ef49d1893d02992c5e67282ec962b3a5c67c840f1d292c4e197897e848f05342c386bd0dea067c2df846109ee1ad41234b0f827214aa41dc6e30c7504ae12f883a825304a40a6858702561af437a86691613091c580c6b509f1091e0a6858727460d7c577824705461be435684f7229e0f249df4aef9612161c28588e38b7e166493547f587421002350c5c50c8104a60a6812902550f4616c82fb05f24e8c0a686bd0b0e1bd433488e309fe0f4423085990b7e1fd435048e385b20be40a6854f0d41))))) (q (q (q (ReplayFast.packedGroup 6 0x29428fac99f16df270c091894696571bf44ba4af98aea1682557caaf16de075c57c4af1a3ea2cac0ea8af082a3054470d52df8b2e26ba964cc5b286d4b1e2cb8a48a26344a4747507388a603ec89845e1a0e61782940c6fb136d49be39484a09817302437d8c0a815702ac14145478a8a1bf42a3525788c6493a919c189170948260768c60a30726e40ed8a569f7f03ec2df4e89935625440918a209be301246f84cb18dbe0ca21adc2cf046e0d6a61ec6610ba61952122c245049607ca518cc3b174124de2c48f76912f1b2ca0b483fa19e08c2417c803187a2022321c35d244e4e2a130c67d0ca9005e9ff867d149a4cec32189c9259229244ba801704c21a844d747d58d7a4822321d2c9149225d400b864303b21f52321c0170c861f564d78347068a2fd2321c643263a2932321d2c91492005c19585c51d56205c410882b0f52432c4ef9291046a32c432146a183b20cbc1668908883f19f44044017a72e294435c80170d4219f420f8a4d0dea1f542c4857d142a109451e47d58dae4b24524939714a21bb42968a050d4219f45268a250aa636dc2638fbe8ddf49a42d046a1a72e202452845058a26405220fd39714a2281435c801725922924335867d149a1714350882f103624dc4958a2523062852130c505149d005e99d8261135e1f5420f86671326197c5268a4f2592292444b931312ea075c1578eab10421e4c5ec89df002e503c9cd838d204a4b5c1c54261883e199c4c9865f149a293c9648a4903b61bbc9cb8a51283a3aac4ba8339065e208415789f113921e4c13092df046e277a3ead2c91492107c33389930cbe293419587d5135e5074377c41f0cce197c37792c914921b5c16582cf059a277c4e480171c364a4449492270392093a3eaca4f272e2944282c34b273510e633586f8883f293c9648a490dae28542828a25078210e450284b707ae20fc2538e89083e14b437687d5146229323eac9750dde29242e986610d6e264c0eb932905ea07c220fc5052592292450a8a25078212dc1eb8a4f140a129c744883f12ea49bc7e187d50dd6107c7ce822d28023efe2cd8a3c9d1328949fa92569463166c9058a3c907f29445248a15144a0f045278a05096e0f5c9eb8559250110e69648a49149e20fc26b8a3d09b228542828a2507821b5c50284b707ae129c518863d084a10e47df483f89864b245248a150a0a28941e08819149a4fd491948198dae21aa282ca150dae141426784d1103226bc41f8a3190d6293241fd2c91492171451e8a311a06203440d8cbb12e9206628292c9112e4c4c26a84d30d6a0bec9ff867d0cd207840f380348a0b293c963933f076a28543798a4f140a12dc2538505009e015427c88191d1226ba40cd2c914924d0c52792c9149217a469888190dd620fc7918975045e0cbc3498cb113911416964933f2336285425b86f30dde1b5c1ed8031074e141429684f8a69b34c42088f2e8a0b293c50284a7076a1bcc27c854b14624d3416b813d0a0a0734744c6eb05f9141616b89c90d9a0b2c9648a490bd2205c40f87d90836107c37582fd12ea07cc13a8661149a171438885051d2208bc744534d949e281425392c9149226bc9a185e9103220fc0fa8a4f0dd63c8c4ba8081065e34c44e4822f174219ac349534383b225d28cdc01f23354cfe37984fca6774b1c5275329942a293c50284b7077a129c794531d8cfa2e8297cc2db05ed4b26527862f258f1bec5284f89882a3e22960c589079e13da61dc49918754afe24c8491248149ae35d911508d6199456b41798de605e287bd107045643da934c6bd0afa1bd2929c10d03024e1a923c57b0b0e055a921c6f304fd3dc61cc84291ee20f1a5f4c04b17d148fe028927ea417131c2e283c10bc21094a194d038992340a754c661048a0d8c1af86b3023a07f432c4da7a416369c0b28ea8a3f70c048fd5237812a0a8c626520b82ce369a6d1c16702c2368a8fdc295040d356e2428d5aa3f3140c6314ead85460952188c6cb03fe0c42712c489080536f62c484fe9b5736ac0b281611b7936ae6d581671d5938167028d909b7336e46c24e1780423fe2709cd971c26058c7124e0f9c1a058c70f4e059c42058c7074db99c0a058c70b4da79b7205846d34c6988120e5c0d9848518d147a60269366916722cc06e5107807a441a787c03d00e5245604c8baf122a349c2088f16922b096c48a84111e1d478e1128c5e9d17160c9054e879d1633d42088e86a3a700b41ed51a78df629ea8c0c111025d45ee0e4824ca2e712442ba8c6ea2c312446375141838244b287bd0f7056944c624384baa22f184435b5107845601c2877c39b09020fba86bc03900e5322e6458196a17f283c854c6fb141942462439384a10b026c4ce5061803a41821acc2d306b141b68918dbf25220d3a7cbc055006a0f347cb47859b12360c3c28d86a0c300c41ed5043806600c4821504992be1bec4ae504385d20e9a15dc287057540f63e38730a07303c48d3502b83820a841095019822e04ea247c48f075210127eec40d23a53f2e1d193e69bb319746ec4fc1854a08627d6c12325913ea602a914103ed3e9e23d84ae9f2f01540fb4f81892210ca7bbc65f23213db616b92469ed3136c2954f3f868a4152788c34523f53c3602a8b8c993b0a2464e4eef8cce0b0a776c0f322613b1e02d91069d8b) (ReplayFast.packedGroup 6 0x952a4cc0ef01d6525e6c0876d197952560759106a92703ac1be828b21ee0dcc12b82591b0e0d546cf54918c3a085254ccd871b06362413d82591531523e2428d98993332646c7548d8b0613f2a45d1071b055226815808d1b0d521e13382c4a90b0bfc10954839ff232f2a40c49708093c3e1498d99050e362430b8f0ea8ff0a2c14c8d891b32041c2469120a8fb11ec1cc8428a5d7002c84f47bf8bfe1efc6ca82a11b0e0a746c482a51b32017414280db019e4baca2c8813215619ec31f8d930c3a36441fa83972843508425d547b8702065a3dfc2a11b0e023414e8d89054a366402e828501e611fc348873d0f7e19e2a3cc3570295468e0c4805d0616468c85790bd0eee004410451a3801600348d15477850a0a746c28d8d0366249618582090e9e2492a39cd9901b6033c23f8485090636546c88d9307f251cc2e98ca128eb164425f5473a05216447fe4a9d84f609641158a9ca8db0e0440a87650e761ef417f8317248a45d46be83551afe42949e9810b28c12d5608c8b54a5c306c4147822104093c3e07f8cbd020636040838d9501be033c9708d851e1e4f8c10a4f0f81be03fc65e81031b024b846c280cf1e1e3644a3682149e1f040c6c080ff197a060402d81071b2a037c2078f0f0e3e51c6a2c8d8ca8db037c07f8cbd020636049708d850066034464d93e108094f8e64d847b08fa364c6c893e1091d4b860c0822126de36327f5c50102024b846c8947128da17fc9f18feaa8e31de480f813328df0c2c6c6546da10242846c152e18a02040414b8603090a51b4970930307ea364c6c78395090e113402783d923d612e2a36c7cf0fa2407c837812f28d70044102546982023fe40268d83043a50caa33c06301fe0372a32c40f082236542d88d96a8c70d54a30c15f02a9517e0c1828b102951761bf8183011a0a440648c6d0f76057c8ba837328b735fc1aa8154a8b3023414890aea8af0ea47f25455845a08846c583171b09514e11786051b114a9e1d392a6a8a3019c64d910700e2360c01b81b9007e00d41d38d8ea89f0df40c48d8b062e35f28c3d445230d51360c0817f1afa35fca25c5172031461e078806108f6023c8b48d892282461c857944983063632a23d0ed1b2d4b0e09d8d7ca30f42ac7478501230e06040bf8d7d203235fa8c3d14100c2023c23d80f10e6a1f7440a87ed2156461c078847b1b2e3f7481b92c2a30f11ec04790c51b060c246c894470b4640dc0418d8f01a2101c4388e8f0ab6461a184d2990bfe1874184544788f61fb481b8d8f2586101c2565141850a0a1c144828d1b0e36148a08d98a88b101ca21d0371b1d51066c4822b01e60a3434892f3056e50fe12c8d86a87b03f495d8cbd0f3a08ac01e8836a877070c0e0835ea87304f46be54379b1a062409954358c7a4a7c6c35433a2d2362241bc0ed00e91e762078407197a45b46c742bba85a36140dc80f30f7e1e7441b90ab10261214030910b0bfe4bcc6c392eb1b1a06246be82bb042e0c5c6c542bb845e0df415d510b881e20f4886910b27d2364aa18ccf71b0550be10e82251b0632f4a16916f1b2950b6a1490c5197950ae301848521561ddc1f78015014150a60798297044a50962078d5aa12311348485421889a363aa0bc5752051505633a843d0c7a10d2a09c1870aea35fa3bdc77b1af94fa623e9413106e1f6c85587ed07de3bb41cb843d27d2363aa09c28d0d2211f433c53e9a2c215d49f453fda056361a885c3971b1e003c1ca828d0d2203cc23e80610e7a1cec88587bf0f1a10f49fe86750bfe180c6c28ee91b064a7ca07d2f31b0d50161158d82a7fb10f41cd8d93072a18f49f353f39fd232f29f8c11727d14fae6f293e99afe061c6c653e380423fa2981c603072e12141fa46138c264c0a9ebc66526f14f1e053817c9b4f369c6b7840f1f85369e203840b1af133b69e38b3d967a4f5c2a08a248a33369c676450f8a32143c35b53e18a3e14940e253d381d206429e4c98d1286048c4c053c38b1a11b29dfd2c31cc139a69df8e69088636529dfc445087e364a63fc49718fe18a40198404a77b11f42d2840d09614eee01083fea4e3023493852f781c24bda9dcc43f1f4e18fc3f787dd08513e9e21f8fa6a75b258c4b7812312814e9697992ef05011cde39b847100260fb22b5c56b02b1119607d846516854e8e35982f505b60b741d9805700694e6e4ba8969031e25029ccc11d02a94e5e273840913fd4e56197896aa727193c239539188aa15a48b0538d803e00cc1ee5389a63e33129c3c4cf265d4e162c593b29c27131429984ea88eb198c23a48818b064bfa100c2011c2511d62c483cf08e90cee43c833b11014e0e00d802b03e94e0621294130abd49c614890a49d47097412d8e2a91ab198446a4e6f8cce3f8270ac091012a49c413f4e039cde380a6d9cdb31d46059470a52718122006c04a802b0cca07d413d51638122024c0ba80cb0356161c9d94e0581aa4c1c2a7854b0b41231e24088c69b6b2d5c8b18bd89b5b05946da4cc59b5a3812661ccc524e2330c12c8cc6a4e3096c12e8d269a8b025404991d68327058c0c94d25812a024c9384cc5998a349412f8d44a6ff00cc01882e8a5db16241e792ed123d4d9e04a8097238d3d7633283d51eb94d5e140934381f202d299fc5d103c6247a99dc6fd17531bec5d453298e02)) (q (ReplayFast.packedGroup 6 0x1e6c6c68383197a1db46c08dff0d223fa46ca4383a7e2017c08b8d7f0116189c857824501b600c48d48d910c0650ac84a841105fe46146cb430d8a4e3f92182c4911b2509166c682450932091408d81191936184c30f875b048a0e7c08b8d7f030e188c6c2811b0232042c018802f0f160c146c98a7d21b2404c6c3855b28f10c160188245073e045c6bf8627030e188c6c2805f0232046c3c5861f0f761d6c085802f1936218486c8d870dee0d5c7708c7b0d6e052c1ba830d060a17042ae88350ec20e0c0b5486180be326c31e86f70d6e19344304a7d80be18f4327886195aa361a3c5cc9b0ef2364443084811b251de629394808c3f09141cf81171afe061c3118d8500be022c08d81190c4e326c064877908fa11ec6c88d930a4e187c24747798062046408d8245022e35fc0c3808b0c4e188c6c2805f073e0324014802308f203743bc802f1936365489b81011b1232f4112878b1b2212046c988610bfe337c6c3864f21b12186345864b8c96214e37b86b68f17326c30f8ebc873f008c01480df292e03742468d94848b008c0148245073b037ca4b80dd09163652122cd99022e35fc0c386231b0a017c04586270f1640b439d90af20de42ac12285010a4e364430193031d260fd46c78015073e0e741048301061a0c1481b8d8b0e2232f442984110dca365c3758a5a848b188c6c2805f022e35fc0458627030e40b439d906f006210046c88603048a362c180886114fa50bc1138d831b120c6e7fd8cbc848b04fc3118d850c06017c08b8d7f0116189c0c3873b20de046c08c801d005e326c17f831b1066082484a86b71b0e06bca1791d51b0636242e68245259d40b608c8117090a120c6c88d93205a123a3c5c78b0dba1b7c09f478b9b32045c6bf81870c46361402f808b02360464313810b006200bc64d86b70ba643646c381b306ae1e2c11f863f1b2644b4064875b0296156c809512d8232045c018847f090a36546c8902d1fc91e2e045862702161e2c85a875b0e6a052c24284830ab636448148d92a1b30d8412a4623822e35fc045811b0232189c64d94ad05fe0c7c18b86b71b1a362c0c386231b220184a5786210ba636648968f19090a361c1ab94530e761ef48ba837b06fa0dfc6c490d91b01514e78c8d87003a008c01480df292e03747fc8d95090e32f46c994530c7e2afa311d4ad0232046c64d831f0d6e00bc31182148c57188c31586b6a22f326c09f86dd222d52be0178214a95b00bc10946278c4e366414c8d8ca95716ac37a512d85c6045c1b04627a94e0a14017912c8c43188431354a99936184aa53cd85294b0a546c6548b89323662a26d44d19364f82a26c03308014cc617093312681503e23f8485090636546c88d93012e2132807c29f201d4bae6c0818105fe037c0658d89054a01ac0848d8d28fe0e041bb87b90c2e1c7c974948aa1cb060408580032562518487252d983121c7c02e949728b2361c38d800b102a0a546c2861725e531fe0c4805d292e1d4c287871b0e3e1f243a48133213e1404005801323f6366463f8d9108fa20f4a2c85ff281d143ea4b8c9b18c2363c1d38073081e10646c88d970c0a187428784008ea7062402e94970002001c001803d213e360c3a9909b25de1f4c2ff883d1b2218a46cc91fb88fe0a64857517d9b1a060c6c0810322f941c602f81b3292e089c180907120d635fc3bb9459031235f408b90ed2332365a8e4c05f1b0e02346c6871b211220548be8d8b044e0c04835517d9b1a06246be81871afe045c0c18d8127d60e2418a813b03560d7c2c8905e99f3089467c50c9853e432286ac21d22de360a856c397090a10242ff83ef0fa61c9401f8c691b0242b46c28839285e3622856c03f072e121420485ff07de1f4c39290ad1b1203ac03950ad881200fc63490d51b0131a6074807290731db465e81071936361441c82270442362c6c192d9071209d48be48398cd636142ff876d197a42b46c58ff725b20a6c12b8c3d1b0e20e4634863f1b1e42446c950ad8822121485691fb1b1942b63be90890fa61c6c1f7800700ed3fae20390ac91eb0a74162847d09221e1c6c9910d0fa2204c47a8d870526370e31f867a91eb12446c9910d0fa61c94207949704ce40ac6c1803d00ea3634a2a82991afa06243894787a92e17fc47a8cbd081e1e1c6c2829d25de4bcc6578da5042a0b1c1628d831b0e126424881ad04ae00f46cc8d93274a0a4c31f8665047618cc3c483490e3e362c11680748f0f17fc23e949700c2180c6cc8499053e1a2c31e8d8d0c02448c06e8d87012606cc3c38d7e8c030a540328d7d03120c2c300837b06ee1ee43dd909b25d6032247ac76d1b0238648c38d9309224484a338d85053e180c6cc447188e20fb2184cfeb00423fa40108dc31b1245043b68d8101de0ea46c9808f0742363c1d58031193636542378e6908f60c246cb85a5082612b447a87ef0fda1f7440a8871030205fc2ad8d7d1afe4724293813d233a417a184c76d1b0203bca268309218a360a7f5c84f1fd6528e30e8d849fd712541fe85271afa140442785ff1fd63654a5194970c2a366414b91a3a3463632a51cfeb1b2a11fca514feb892a0ff42938feb294721a46cc5469a0de20ca7f5c76d1b0235f40c094691fd5525e07680f1292d5286039800707dd527e01f8d8ea93b101c8e8549b8392) (q (ReplayFast.packedGroup 6 0x35fc0028d910ab615d44318d9286ef0c341508d87011a189c14e8d89293201fc6be805d1b1a062439e87e3054a366406d81211afe00146c883770a02140c6cb85b3058216846c9855b10c50dde186829d1b12526403f8d7d1b1a06241508d87011a189c085802f07050c360908d7f023e00c400e8023005200bc64d8213042a18445b242c189222be2122c5a30959051e0908d7f006200bc046808f1b0e364c249864f04aa054c21d41219b1a09146c481211b0a01fc6be830b028d09161608d990242361403f8d7d030a022c0028d910c4e042c0118029053e0e7c12280dd020e365423e946f21490916160948a828f0914a4c82c11b3204846c2807f1afa061404580051b220174313802f061a1cd439d885f0c56051c3ee87bd0a02140c6c383551b2e126412a863d0c9e364c1cd842b0ab616842d9837707023602186c0051b2201fc6be8023005211e423e80dd1b2a040495d8cbd21c63602122d499058236640908d8500fe35f40c280051b22189c085803101b60a8c6c68d8706160d5c122862b029612042ad8d930d0a10ea160c1211b0a01fc6be82c11b12526424f42c18c46036c0028d9102423614301807f1afa0614085829b1b0e3634a3b835706161404281885d061a365c3ba94970eae3654160814a8c470e7403f8d7d0242361424fd46f061b00146c884850c4504860178121061a526424f8d88861b04843a7802f0f160a8414e8d871b1a3624186862a8f170484a574779891616c42d0474f800a364403f8d7d004600a40178479090a11f46cc8d95054a313489b821b01ba04049758cbc8c4701fc6be81850116189c08590a4873b008c014839c824301fc0a08121005e188ca4b94991b2a3624869829d22d247dc1718325197a0e240748d808c4717fc6c686110c2e188c0028d911b32121403f8141024235f40c2808b0c4e042c018801d004600a40178c9b217a14042818d970e9e362486982e316ca0c947e991948e9f01fc6be85ff1b1a185c6cc86110c4601740028d91090a0614313808b0e76204c3158d87028e0d5478c863d0cf5051e0028d9100fe35f404581850216189c85e85031b2e017439d87bd0e6a1d5c6388373028e36041bd815f22a118ae0028d9100fe35f404581850216189c85e85031b2e017439d87bd0e6a1d5c8ec835722ea057c638837b22a23602311c0051b223664242807f1afa0614045805d0c4e042c018802f05fe188c6c49499042640ac39a873b01b6361c3ab881306ae052c2ad8ca10876370c6c9400580fe35f4002862b28de3612315c61d0c551bde00e8080826301fc6be8029026118ae018884e8263041c6c6912106163612002c495003a00146ca93f30c563624a4c803107fe17fc1fe86270262407c8f194a28c5700146ca803107fe0ff401180290dee041c42690c9224651ca002c03107fe17fc1fe8627292e144c6cb8309197a1d3c09884191b121d4480f862b20de1c846c28073000a08223a7c03107fa144c6cb862702621d4480f906f08321c843ae874f1b091d76a4c8c611d86363a315c02f0dee0a74315474f844a33e40028202826301fc6be810b0a0204c237bc07f1afa042c01886f7053a0a6c6c28d8d1b0e0ff41ff85010bfe20443a788328def01fc6be8627021600c401180291936037406f81031b020604852808b1afe047408f901c8c57503c6cc86290429188e14e802f29090e0e85e830d85fe085a122c75d0f7a1e343ac877703660c2c11c8203055a45d203fc03100fe36641c182450ef23642122c24500fe36641528d85061a0a8c6c3801d019e0a7c6c4861f20d60bfc09f824500fe36641528d850546361c0d9801d019e0a7c6c4861f022e35fc6c6835702320d9c9f8811b021600bc64d8a990c46052c3ae878d0472095c0f985292375188e00e8245019e01fc6cc82a51b0a0a7c6c4861f0546361c18681b30c4e08147fc8cbd00be52649f881171afe022c2ad86230e3a1cd4240847d07d2364c6ca8cf91fce527a311c55b048a01fc6cc829f0232045c15183671afe36346c38357003a033c6c482a51b0a187c54c81b30c4e3fe465e80db006200bc85a87c3047208fc12b863d03e610ec2ef85f91b26363c1cd8425081600fc1e3461f844a520a186c24500fe36641528d8500be045c6bf8d8d0546361c1ab81b3053e3624a4c93f101b6022c313810b00621dd43bb90b50eae42bc11f814b090218f4186438380fe366408d8119295101fe9f88245022e35fc045811b0232189c64d807f1b120a6c14e8d8d1b0e36141c187750c3e17fc4199169060232f46c5862320363642311cd8500be121439a949701d236546c08389107242ec6cb461f848a01fc6c4829d1b0a045c6bf8d8d0536361c1ab811906ce187c6c8860313c5187e12280db00620ffa1c1c1171afe091403f8d891b1a0a6c6c38357053a36140d993f101b6189c0858031216a1d5c11f814b0c7a18fc186c55b0876364a03fc24501b6046c08c8031005e326c03f8d85061a36443158405026e085a186c1171afe091403f8d851b1a0a846c3835727e252640458627061a32f402d848501921eec1c18d8b06fa0dd21c1c119023600bc18b9117042d0c3612280cf23d901fe12280cf003a0c34112942f197a01fc6c8430d80620e0c23f84851b2a0c346c8438380be52649f881171afe022c313801d0e76) (ReplayFast.packedGroup 6 0x512428e8d8b045a01c438f821525e64f8ca388d868a3b0bfc18b8319062635f463f8d8c897b104406792e91b06144438d87c9097a104406792e91b06144438d90c70e3e01646ca847d00c2037c7478d930a3a040c6498d811b0e5124a38451d9b0603440678d890d16324ca1a4511807a037c63480751b0208ac0818d88897b001428085032585127e6be81890ef510ae6cb8411194a363418b8d7d0a06062439b439f8b9a17f2180c03d051a52646ad80751b0a1c6c03390c7051a4a7c6ad8d871d2a36120fcc6151fda21a43458631075a19742fe4063827604e4288851d169101661808101197a07e46c4806300b210ac6c282250512526425e85ff0c2a36441cf8d970dd618ec24f8ac90816363c2fc8d83035e0814844871b220d127e002807f21da35f21cfc6151b2217fc1808101197a07e46c4848d00c601642158d85044a0a246c09499073e317c64e876b018a127c1c08d8c897b0c040808cbd03f23624246806300b210ac6c282251b0252642d390f31b2e01e4390876b097a36322d3c39f0c721bac6cb442b819e185c10c831725d635f2180c48d060204d46cb430180c607e46c48301010632f402c8d81293212341cf80790e421dac21544bd83060e0424fc5a7032d10aea4c848d097e168c6c6839d830651ea180c48d061a361411290d519790166246876d020a32f402c8225061a361202cc49f1b2e0414a4c848d00b210ac6c3871b218e0e746c282a50601127e082848d220510ae3b68cbd091a01e41cfc4170822363c6c886151fd90e76002908920d60bfc1c1c13928de35f202cc76d197a0414195848d012a0a8c91b91db00d201646be8d911cba365c281807922523a3c6c98c930c9e17fc8488c988603019c30b8e9525d21a2c6c38d830c7a4a7a08fc0050271018e0fc8d891b16126c03192bb1b02040465e848d023e36141c18d7d06360c021c1c30310890c6e00290ec8603126c03192bb0202365c6c58cbd1b1236041c283010c2a3644208839113d10c068008638823f36241178d81070a033ca4c861725d21a2c6c1863d220e1e1438d8fd10f6e0bfca2494931b19018e6c58d89091a0c6c6cb830100c6037404a8d870706361430b868b2002047a031cd9700c601a465e8d910822220a1c1cd8b0446365c1809499091a0e7c844839d0e360e146c0876d07050e7e6c58cdf20d617fc181868b1afa400408f91da873b088c144949907390c06a4c828505460a946c68d871b0a0c041be822320d60e763bb90890f321c6c15a82591b0645bc1c1ccbd00f2105c2088d8f1b220dde1d088688637123409a430d854a185c6d241f9891a326c083829f0976051c0838cd2828f12ec2c284be826b16c425f411fa6ce18ca03fcd81197a01fc08f8d891b1a01a46c884811b2602fc06380671b0a035c066847919360c2c66a8d83058a09d437a8ff3089e12f203fc12100fe04c614f913682430014015801b005a025c6c984811b22185479b411f80ce047a03fcd81197a3624090847901ba01fc6c292eb1b1a0e0465e8121017e031c67b8d830c2e43dc7e8943e82430a9408fcd8500ff438c6c64005993600c40028d91024235fc08e811f00fe11e424284811b32364c2ba864b087501fe0908d7f00fe35f4313810b004600a40fc8131026a36640a3849901ba0c346ca92bb229636040968d88861b0c3418d8d80861b00146c8879d026a3664186876d197a01fc6be862700ba07e4098839d028e081c8c9430d826a36641868d85004600a418d8d810eda30ec65e82251b110c6e09881351b32051c1ce81f900fe35f4313810b16b904d609881f900fe35f41868d85073a189c002831b1b2104c60fc830d1b0a00146c8807f1afa189c098837706363662098c0db03f20c346c280051b2201fc6be810b017a525ca4c8d951b1204c414f829b026a36646c387510c0651a21bbc1f9061a361403f8d7d0c4e042c1518d8d1b0e0624185912a8637180c8d141f9861a36140028d9100fe35f428085031b2e07e4a4b9499073a36546c480db0b6204c414f829b0b4236646c3860310664dc41cf41f980fe35f40fc8207831236320fccd8d00fe35f41868d850c4e042c18581f9040e36640a390a4840f07e41868d85024235fc0028d9100fe35f402e86270046180c10390af212a42ac3bb942f0412362400a81af22960fbc6c18d95081e0c6a103c0051b220c346c286030cd604846bf8031011a023c3228d871b2612442ba843b0ca2424a0fcc30d1b0a04846bf80051b2200c406d81f9011a023c6c38d93054615d421d8d990ca2180c849864483f307e46c480cf061a361403f8d7d00ba189c00e90af0eee081c6cc82a31b0e187c8354207800a36443138603285e081a0fcc30d1b0a00146c8807f1afa0174313829f053636646c38603011a07e4419430d800a364403f8d7d00ba189c18680db05420a741528d871b1a36246cc808d0312526439e87e3073e0e0c6c083770a02140c2d085b31b2d0dde1bb807f1afa0c3414e8d89293236340c487be87070c341bb82a11b0e0a946cc808d0c4e0a746c4949900fe35f402e8d8d03121cf43f1839f102a1d9406d838108561efa1bbc30d0542361c1528d99011a189c14e8d89293201fc6be805d1b1a062439e87e3073e20543b280db021600bc1bb8d8107020e0c215c1890a0244f42d0439f8242)))) (q (q (ReplayFast.packedGroup 6 0x16c14f8d991b1a45f48fd4293828a36546c480a100d207740078cbd0526360c33d8d8719be422438d87090e6e364c04b80dd053e36646c6847f20e11cde1498d830cf6361c6c481dd19be422438d81451b2a003c65e847b20e23632307c60f0c2a196c6cc863f11a11c266c48495014119ee1358d88852705146ca8d89014201a40ee800f197a0a4c38d908925c242046c38d99092e448a149c00f197a525c87c41459b12028424480591b3201a48918d870526051c741843d03ba1c2422884611b26363c241863f073210a43f088130cf502860ee8c9b1b2202840a280591b3212ec0a383f30e6e0b1421e8485001e32f414d8d870e1211442308d931b1e18fc2058429224a0fba39bc39b072e50846c943f38976051c8014305889a12ea14bc00f197a104425f85bd1b2d05160508d9103ba365414b8d93028a361c04a9123224236140328d7d001e32f410394a50e2505166c881dd001e32f46ca82971b2644343e8906f028a36141478833060a1c4c186c2ff27d635f20a2c2351b2207740078cbd1b2a0a5c6c9910d0f961f7405080670c0a0a74459830d2242196c9488d9901260a4c31f88631afe1c4c0a288ee852f36446ca847d001e32f420794970142077402d8005012e44846c282970e9e361c1478ac9044e44cc6c58d991b1a45f4a2c90ab0eee0fcc42e85010c030bfc1859438852f028404b91211b0a364423e9497001e32f402d82971b320a7c06e86011b190c1623e800f197a103ca4b805b046a0a3c56482271b1636348be830b28b21ddc419429788fa003c65e840f292e077402d82970ee208841138d831b160e246c08d8d030609ac6c391c928b242aca50426b8536521a050cd91014244640ee826b1b0a1cdc6ca948b001e32f414b87710442089c6c18d8b04ce45f438983048ee3003c65e9497284909ae88c86f304d64e9239ed02b10860a02135c6171b32003c65e873711ea3652050c0db01420b1423c80db001e32f402d800504ae1c2413582751b0e360c04681b1044208b46c28d8b1fee36040be8d8d01d2060c09082910e76434c3c6943b04721cf2384cc9b0de902860ee8d91001e32f439b8d95292e103c05084931b2644343e9872500f1028623c8d9103ba003c65e87371b2a103ca4b93590e12366405088f51b091cde06d80d901aa44da322c40f106d07763228d850bfe07748998d990c06364494187371b2a3a0c7f784890586051c914473783ba1cdc3a7c29b058d1cde0ee91331b3219146c286031b2217fc9418d93001e32f46c3864b1b1e3fb406d82c68c9718fc24d8483007e10547348f710c57177c31a41dd8bfe07748f288090c7107763228d85057a1cdc6ca864b0c5506be11081af007a20dc0ee87710e45192e2ff849500d2192c06e47378bfe01646cc86031b221224426864b805a0ffa322c5ff053a4bbc97982c50502199431a462b8f0e3642313c1c5042911c612c82b6861318ac0aa400f861236640078d9110d20084040400f861236648618d950eda36048c38d9309260014007850108e2022c6bf81fd0aea48ec2d044718eda36043a78d7d21863654a4b91691b12450423e818100ba42bc855847112d6192c8628d85043a360a238d0c3288a3652007c76d1b021d3c6be90c31b2a525c8b48d89228211f40c0800f288a1cda007d1691b1245043a78d7d2186365423e876d1b020604a4b800f288a11c2184d1691b120c246c890c31b2a19146c2942f0c4d1d3e3a790c31b291d3e3b68d8128921d3a3bdc00502751d3ea19874f0eeb36443aec0050a4e04ea3a7d443000a43b41cb84070eda360423e9141292e365c2d280610eda3604002813b0272140417f8d8d07da0e043e790ab0ed61eec8578195248a022c0af945a8e7b05546bf465188fa101c8bf46458eda36048c38d9308fa45a404190370102192c6c480cf01a2363c00f80210fa242ac1468691080e085440987f11dda17fca0a46279b221a443b68d810c8a3614a1686031b0642043bb87990c4d191632287992156192e23e8083206e02040678d8f003e101c1cb82150bfe0fba322c6910eda3604313cdff1b19187e6c880d11b0a12646cc9429010632f2247d44d29210c7e24a831f053a169c6d2431f892a326c6c4831f080a140429393e11afa1d7438d8749042e0bfca1b431fa532365c20c949700660e541d083a91b1e364c23d92f3167e361c6cc869127710486a2480e905fe016c002831f1b120a7430f8d8b06fe5174a0781211b3236543118ed708fa11ec6cb8d911b2618a4289848e8c4708b46c1861725dd187e18f8d89053a512407482ff00ce0c5c28e8d7d1b2a0484938914b25610486083829d08f2503c89081211b310c7e1488235011a512407482ff00ce016c00282a9063e08ac30f8d8328da06e423c86230c9601cc3138d8f00aa1912325c47900ce001401b803f1b1e19165c68ec31b2612046c8462387021c6c31187b70c570d5492246278816105c6c88d970c3a4a62311c0050e361c843db876b22ea4f4ca308d7e863f512417f8d89293200146c683810c460c7c30f831706320c4c6be945121ca4bc2311cd8d1b0e024c6bf91d706ae230218fd44905fe5264002835505be49143dc87bd0e3e428ca28831f1af9187e6c48d8b070a08bc0c5839112d1169e65792ef1b0600f40818d81020e365402d80df019e) (ReplayFast.packedGroup 6 0xbfc8358d8700ea4b3c6c189271b19030603c8d85023e0bfc01b87b7000e01d40818d8106aa36340c18c9080f3047c17f80370f6e001c03a81031b02003c65e85a7062e51246c68d8b06fe01e41aa83730532185c6cc4079801e32f400380750206360408f8d8d0242361c18b8d8b06fe169c1078ba3259e0afc6c1945512d100de3bd820d0ef6001c0078cbd00ea00dc6c285a70dba1c6c0838d9501be03340658005193610642888c611b06363c42181b9063a4a9a01bc8050e36001c03a81031b02041c6ca877b0a02037c0078cbd00f208841138d831b160c6c6cb84190b4a31a46308545006e363c271890b0bf2361c89c828f1b2211f48be873280f3001c03a81071b2a1dec06f800f197a46646cb851b1b22103c03c40758ef602846c480c11b0a0a240078cbd044a1dec28082070e361f248448211052e01d4102801507e10a5e3bd8501040e1c6c3e482111b1203046c28289001e32f41129089000a365423e83ed002a47bc10142118ef6003c65e8411041b145c6cb4207801e32f46c480c11b0a08943bd800701be145c6cb841100f103066c4877b000e037c065800f197a001409c86e1062e0c746c5822f01821c6ca2840c18eba36446c4800502720c743bd86e11936030430893da81831edc0028139062e362c6c68007019e4ba46c19447001e32f401e822f05160bfc00384bd292636640609449041a4aec6c040a18a4e3642031c03f082a20da003c0a100c636141449499001e32f4112800703bb127c6c641458c2a4b52003c0070ee901d63018058800f001c6ca807500b301646cc4075801e32f405080631b0a001c6ca8289044a52646ad84111b2e01962d88ffc800f0f8c05080631b0a0a240078cbd044a5264a14861f081e11f46cc80071b0e025415180dd00ca35f4103886700e9001e0038d8c80eb016c87a400780c636140d9808d08fa003c65e840f01420a24112949900b6001400390af23261ddc28086010405001e23e800f197a103c05080631b0a0a241128005031235f403a82030efa422438d8cf9000e04ec280920480eb06241864063814252640078cbd00b6001464d806703ba034c14282a5054236646c38d8d011a018c6ca847f0d2208446c8840f00ea360c0dc82bb052e17fc30d81450cea08bc31f8d8b1b260e0c9f48feb1b1d0a5e0078cbd014252640ee8285054a36641508d871b1a018c6ca82111b22103c03a8d8308fe02341828ca51b1e00fc106822f1b1643cc215420d801e32f4207847f29320832108c0631b2a07741508d87054a366406d800f197a3b0c30e8d8f2506192c6c9420d8c8a3b1c391944f0f3631f20a2c69108e20ada03ac08d00b600f41158259036201d438d8723218e1e6c94f90dd028a0ad41b5866f1029018e0ee82a11b0e02346c682a51b320a14050800f197a326c0318d910c3a44149009283075a364c32d84830c7e083465282ff158e329c18e8d8b1afa0624387420d9b0e0aa40078cbd1b0609ec115837c80c707741508d87011a36341528d99050a0284a4c800f197a016c242820d00c6364c84883a3089a3f9c31e8dd907b6504c02a873b1b061e3494f406383ba0a846c382a51b3218fc10680631b1a036c06980a129320aa40078cbd04220c146c1878506020e0414b8d80860b06e402a85f9194a18dc7b681f48423019c0078cbd000a326c115822f1b06362c0dc8ca506320e0a106c00f197a363c205806303ba0a846c380a1055208346528a9d1b0508360ee82a51741018e0ee82a51b3212141508d87011a363414280db01a6019c0509499001e32f42ff861b0c22084410683711b260c146c7803f072e102c031924886e336642428d87011a0aa40078cbd084218fc1cd865b00c62adc569840b1b1e0dc46c1827b06fb09645514371a932003c65e805b000a326c02a85f9254e0e0c0fa81f305b2362c12b8abf06fa0dc43ca40638bfe1214a4c800f197a016c0028c9b045608bc6c18d8b0706363c20590ad07de365c8558063215e06246be438380aa17e48d292a683bb019c0509499001e32f402d8c9b03ba365484e8d93011e123c6c8838309020e6c115822f00b2360c6c58d9925d233dc18b831306320a342ff86111b1a35f435b8189215e42ac1f783f50822102c2808d971b1e51943758550891f07746ca806709120374016861d24010e0e0ee8d9500ce122c06e848b001e32f425f946511850776050800f197a326c0ee8d9108fa0e0c2ff86170c3618446cc828d0d2211c415b822b045e360c6c582bb19ee0c5c33a8d8d062635f431e86b703121c4c6c984910ae2442215bd499001e32f43228037000e00fc01e883d1b1e360c3e885f903721e6c0f98257056d11c60078cbd0e361f24885438383ba364405082a9001e32f49748d83007a08ac32287230f365104a458da4828b0a1c23840a19b1202840a28d85053a077630e848e828b05146ca8d89014201a438481dd08fe11ec6cc8d93053e025c06e4293a78a229a0eecd8903ba183c6c3828f028a3654a4b800f197a016c149808d215e1ddc41982ff000a0e0a149c60f001e32f414982271b1645f46c4460f801e32f414982210cf6360a149cd89014201a4149849522450a4e1498d8b028a36546c480a100d207746c38cdf0eee1cdc307849501b9183e6c38097119e183c6c947379b0e0234a4b800f197a)) (q (ReplayFast.packedGroup 6 0xf8e4df833313d10eb601c8043008a34aa1bfd20707f90df606781a286f311142218f8e86e72b2c1b883bb15a10dc65328aca86d72564514812313650c8e07b80b8817f1f2c38e83ed017e01ca18fd03920ee462218ec10f0e810c6e04788c6847306cc3a682388633032c0d4430d8cc24642184c8fd03d200da182c1e906031bcc5a682bba4f20bea15bc0db053e0a6c65042b58cb20a042498e08841b076410682f2854335347bf84151ef50a5e14b82a11a2e088476c42a18456087468a42979da6344c1128ed0851300bc00e81f28423491c37a420da60a1792104c1d91211081e3338282840b0b5c1a2838b071a4514191420390ca32c20eec48708a610da0e1c097092203720dcc2df17b5048635686b50649031e35d934481870fac30540c19b4e10546ba40a18ba61734318407f8d721b5482992cb064a0e2c3028b37203101e633384ba80eb10942238d0280c70b3c0ed835b046e34040b282f080b3133c96040378cca17f2007c1e705f500360298b8c800f10b4002c65f2481000e00682ff00c6361401b8d7d0006001c00288431b063c3c9fe4005801e00140018059000d003600780050006001c00680599b1204241468058801b363400381071b2a018c6c2800d006e35f40078cbd0006031c06180df05321d4c6cc80710e364b649b24063a94a000a008d0d120bd003600194a70006031c00380cb001e32f46c6828b28fe0a646c48d951b32018c28e86231b1500160018007020645046c44003806e001c06f800f197a00140068003257601fc0ee8d84801b03046c4800f197a08940088d848007001400780c1000e04240068d931b0201e46c880371afa32f40508d8500061c6c3a49089202a4a0c28085ff28d6212a006c0371afa003c2418074800736040508d85006e35f40078cbd0182001c0848d89000a01e46c880df00e200340018d8f1fde221c2ff850123c6407c42540a18142001c0679431001e32f40608d89000e037c88387230f3604846c38c951b190486050800500f2364430e8fd0802303046c48005001e32f400894048183001403c8d91000e033c083940f02423652050c00500f2364417f80a11b0a030423f812188f636646c983a910d1030601b8d7d000e003c65e8d952576041c6c088451b11028617f80791b22031401b8d7d000e037c0078cbd0022360c03f8d95020e3624883871b0e9204cc280910480ff01e46c8800f197a11fc6cc8629063d01e601b8d7d000e003c23e84851b2a4aec03ac07f1b3100460dc8007019e085475a8617291e3642005c2d905f5001601b8d7d000e037c068800f197a016c6c68189001636240838d95000a36141858cd50022360a002c00b1b1200146c68063801e32f44218d83007a001c2d380371afa041c6ca818901be016c869902b0386361c30d94590e3e143a005c005001e32f4005822b044a01d46c181b91b09002e00380df001e32f401b8d7d1b1a0624005936f1b09002e002800f197a002c01e8d830372001c0678212801700dc6be8d8d0312003c65e805b000e037c005908e801b003c65e803f00c5002e0028d8d006e35f400380cf011a00040068d870016360c0dd807500c61c6c844807919ee361203cc30b040501d600380cf001e32f411282131b09018e00380df001e01c465e400b800a00dc6be8d8d001e32f4115800b1b0a0c2c45f400ba912001601b8d7d1b1a062400380df019a003c65e800505fe01d46c28079011a023c0058d871b2607040318d8f1e1a360c0508d95020e0302050c005011a361c0e0808f1b26001c0668f0d1b06002c17f80371afa062406f800f197a0284060c0c11b11047e2d982c08183427c83e91068143003c65e851d1b1608b4439406380f2002c00082ff006e35f40c4800701be003c65e80631b12041c6ca841525e201ca031c079011635fc0478d93011a361c00582ff006e35f40c48007001e32f40028063257636041c0909f21b61d440af87bd0611018e03187c90382001c06792f32922047a031c00f197a105400380d119361c6c3f68063045e4bcc6c586170c221b7c1898d990d6e3bb42bb843d075d01e617f80371afa062400380df019e003c65e805b102a42bc38d87652156426c0608079014236246c780630456360c75a92e9023f36442ff8650818300dc6be8189000e037c0078cbd00b600146ca92bb020e36046c4908d070231c46bf946327a5028601b8d7d0312003c65e805b000e037c40a871b05fe034406680cb000a326c24d80791b1204243878d8b06260c640508d83287a3b0c6c840a183724a9a03cc00701be003c65e805b006e35f40c490af21360bfc00281030b4e360436f851d211a31fc6c58d7f05be5184636407585fe00dc6be8d8d0312001c06f80d1001e32f402d936f19aa08946c18d89020e3654008c075102a42bc852871b0eee000c0088c6100e608246c7840f0bfe3fb46c84075800e041c6ca80371afa037c0078cbd011a002c6c3909f1216407c6c7872118c100de03c8d85014200dc00380750206360406f800f197a016c08f82211b0636340c18295102a02346c392cf02420dec06040a1800e01d40838d950ef611f4050412180f236140078cbd023e08846c1807504ce0b0a08fc0791b0a047c17f80370f6e001c03a81031b0204841aa8d8d03060a541bc412180f2361401b9089023e) (q (ReplayFast.packedGroup 6 0x2f6e2688fd497b348ac08b937525352e8e35b835d22f52df69e2842c96ef1bf46104b5d80aa48625adc6530cb20a8c8bd4af18b1613fa557caf1155d2cde59b8e0296932d240b281631c452d2600181611b812d0649187150b0a456259bcdb302ce05846d04b338af6160c2704b138f262f62581c09b00052be60ba814d20bd2b9e12c8dc695b706040c48ef095ab1adc2b8c57109220eba565c6fd19012b262c184fe8a7b3f4c27e44df8df62f0226ec6b709be137401a414b8082052a299c5330a7a2b9a563c47f0d2212c255fd1f701b629f255bc5c70cda4e02553c469249d2a961de94068a7314e451c4aa387d6331254cc53314592a3e3ce924b24291cf604a8d548c7f43ac37243b795421c04552426d95421bf4553426792ba048c4db423d9d46000a11cc04101ca096c0a5c10f02ca4712097ca99076e2e6472a8e9100ba0434133873d1efe415417e82f9151e1acc0de82dd04ae09b413c93991ee63b040468287030a01ec6b080eb1f2a08e41ab8f4f00ce329410985ff054a3eac32a814b0e961cd40978485090614047d090151f49052e85a8757047a052c31f855b1f4a40a47868fa11f3a121491c473d84ce0edc85b82fc84cf0bf472a8de900823a4408683b717320bac551825705f20b740aa8ec102ca099c7bf80e52389099e1db8b9915460be416e81551d82415412b8e9104ea099c39e8f731e9e08e47ca4aa39caa37a40208aa31d2204341db82eb156e3dfc08191431e9e3e5490d874b20ea04940b28ec124420be255bce551bd201040448e9117320bac0728ab71b3e4b341518f4f050a3e547d5818906162afc7608165021a46e48464abf9caa3a4408683b7173205648528483157d2ade6f48e55076e2e641758f73156e05947608155023a0be255fc5751f492ade12d80e51caa0104748810d23892a3e1db8051151e02ca551ce551d223bac1db8b9905d6415417e82f9156e37a485b8f7f273203bc760816100f6358401d8aa31f292ade0c0810d0082059c071812520f21d0c3b490f0876f2e641db82f905ba2a7403d82fd076e3bac82a815f05d639546b0803b01d23e545518a991d212a8e0c1810d024a41e439f83810e923dfc90d88431e9d2a760088174876f2afc1db4a8f9caa32cc06780f901ee03d47bf8eeb1ac200ec54e815f20aa0be435a86af151e3d3c90e8f94953b03dc7758e5501ea358401d80f91efe037c5cc82eb15463a449158ec1021e05840bf8a9c9547037c07c8f7f01ee3bac72a80f51ac200ec0c08e55021a0bac17c92211d82058454ed07907023e521dbca991caa358401d905502be0bac748810d076e049455b8ec0876f3954175803b02be043409287450e421d0c395873f00b60be417e9055173205b46f4808901c21e1c04e809f04ae2a745518f7f1f3a4b3c42183b71ee64bf47a74abfa2760bf255bc73f0e921d547ca90df23b23d3c8158f72954706f402a8f04953b04340728041024a1cfc3a187490e56027412d8f731b3e3d3c90d8f9495330be482a82dd027129fe0468287215d29f608384be94cb433c119493d8782473495e492b8a6240cc6e8841a924f03440d1490b8b8624aa47ac37f0c5923be96086b1123d1eae0a18c5316061e7a1acd30b20950c461ac87ab062101662a5805891a31c0442248cf8e062f1a463c67d2481230e00d91d29183172c01b48bf882e10246714897812209ea14ec21525e60a7413d4873909e4df2433c1d908e1218e7fa83af0a55218602a85f92271217e07091b690bb133c943484da646412a1b4ca2f12be048c4dc435986d20d62425c3150a5521164fc897d067226da14acbc314fe048c5a04291852a0a4479a483d949e27e40c7895c90731abc35486b5293520de37e86fb18cd064e0bf81928c3f174c30f47138aa21c4a41ac17f17c520ce07893bc90230d2c8b147d18d7a4e1a188c33306211efe0c093d28f7711fc77640198bbe0062094c5df02511ee6240935e8f6f10fca3e47098b061c22246c10709191e7623e949c8f2b199c9a844658b5a11923c6c10723cd1e2e2c48b7c8f0f038486b478581f6495a0dac1bb03691df6086911e8ef71b447c1433b867622aa1e8c3d112791dde1988b128eeb0b849a0477187420eac27e475d81ee493a1f3c0f707cd064e07181928ea706148c0474d8b0a16fa3a0c053074611641ed473b8aea404a060c0c10e6f369c208840d081235b2060c0c10e6e105c2098d728e6f3eec20c8d6a818303047de4733a6b63e82391d4231f91143e2e1850f21624af2389ce6f02991c3e10781ca8e13153c27c464b8c963f6a08dc54f0276046c535467b8cce1f5233ac587208919be2e188968c973a9c3fd40c181823f12320c4d1264e465a314c12309dd123624684be8c4707540eb8b768c3f19f4920865b0cc2367a2ebc5d30bae09521e8c61f0a720f4230fc9ff0a66280230dcb3327ea2892307c58909ed16f62de90fa8c17172c9974605a6fe481a301c2cf05e1180679a83571e8d17962fa86348b4f1ad426984d51fc60bea284c4250a1219022bbc5c32579154632f8fe0873f19741cf4545845e350228ec47d095d144602283c5207a027a287c52f233d12f619989a2893f2c844f4448f88fa3172238c2cf162d111e30b8fc0885b0e341c5842b98761be21b9c06916b50dc61b8837315b50fc604c825b17a5) (ReplayFast.packedGroup 6 0xca480c813b06ce00bc8ea468985be386c80c83288d0f1a2434380dc95971bec565485d89b22e7a2a4c54910b92af65dc80b1157930062c28c00996b19fc34080dc979b2f3492047b58392094a3d9d0870651191e19c89a48c871b6c3218ba080c7171403145e78b8a1ecc3da881b0f2220c42f38d010886191a321c6432521018e03185e2919b0b344664aab80aa3022542cdfd05e508165068a851a06081424f863b1556160c2a785970b2640042cc832b140e252c64e89d5134a2804501896b03b213240a18cb5219532769e286cf188a03740d08c9d0b7d340e102849f0c760d2c800854f150932761c78107181a307c64e8c4499f3050c65a4cd5a4b61be2649c0cf2421310e8308c929557081424f8aab278a3354681838f1886200c404863519f20a7c20f8c990299310e24f8aab040a3354681838f071a162c35e8d130e2616fc2cc84b51885344e102849f19aa340c1c7858b0d7a1bd42c584ff02fa014c9494d03a4ea162c0cf892f271e13e267cc38f278a30aa0b8c19b0b421cf40b84cf78db2234c669c59f01b932ce13b8271071e05b41b14aab893e08142c5863b196614245898cd520a64004195834b1312334c5554cdf83362b4e4018ad198aa037255ec58b24ea13e426a8c5695572b445558abd15a60b3ca0e4cd5893e18ec36782050b164ecc375842c99a7281c4d289bf0d42282a65eccbd19a6110421f8de299a73e6c2228de6997b37a47d284431f3932ce102863b1772153c5c84c57a0be05ea5dcc58b24ea13e427f84d509a6417c5dc4bbb858e09ea5dcd3ed07b52b3e9bf837e91eb1ac435a88f4840b081424f863b278a20bc5dd8635083e2ee45068701159d3016602894a9777081424f863b1012200c36786b9278a164c6598c4501ba06841c78c2b05ce2eec62b4cb3840a127c31d93c5105e1b3c61b90cd0dd63262650c1570512002a64ec6af06bd326e37d8c1285cf489c0ab82e72715326660688e38b0e238a29ec0f90171008e011853c8e7b008c39e44dd804613725bec02316f910ae011842a8b4f008c2d3482f804620ba216c02308590c1601183048613008c18441c38046070a44ac02311292e7e0118b9e8603008c1804c9580464272006c0230019324e01192a68707008c1c14c9180463c32098c023026131fe011900e98f7008c9644b6580462d9247ec02311f9316e01193a29887008c8364a31804628c261dc0231f2d30b60118ef29167008c4594c2b8046316a612c0231875053e011814e971b008c5c64b6980462da25a7c023169d2d360118b4c8a17008c2854b3980462ce25a2c023168929a60118a689843008c9da4c1f8046448a60ec02325ad306e0119254981b008c89b4c0b80463f8a353c0230d4d037601180dc806b008c01a4c0980463f4a603c82d1049301609189a49803199c97f48e38046238a5fdd0030aa200625e6d0150c592b3e1a4834b159d2d862e186c916c108161028b91940a1c045064acf959e2e425dccbb918492ef63808c0c840b164c1024b53845e34ea589c66723210c460a18310960327a43828a0495ff3ab437c46038ba62fea102c9ff040a2832284c58d1eed08161028a0284c3197c13042058c76127c58989d5040a142454290010a5a24144c489a512962c0409183590c051426284863b093e2c4c4ea8205140e2bfc54285851eee2d4a5ddc67d0c692d4e4c489a51296282c4b5806320752bfe1a4858d1eee2bfc4df8701159f2d4c56786a1183d081631d849f1626008c1a586cf040a195c2164bb98e0230725dbc2350ca92c4e284863b0cce1ae47ec8a858e022812490c9211d5524ce33380b105012486589882087c310941f045098a1227f247cc023188514265018a0718f624844998bb90b8a482c47c8c090e062f343808c07176e2a140a185090992165c60245098a1219ac4044bb998f6282a5dbc0230b321b3c57e8669186e29a2499cbbd17762edc9058bb8924330046058c7b1842248460c920b1855248660d8c7b18420f04616842512660f843468920985b1bec6164c7d805e504263dc63b083e18d2630c8190c61309e07d84ba9803300c37d8c0098371bec60d4c21984e1bec6124b558176235c028839e960326940ed8a068bb71adc01185da91a71a1437c48a98cc64012452c3c90c1d1d3e081874e91432d5409d489d88163d62303c5c70c0d22660f48282911f198c2c292fe9117318417d488385f61ad49d5487b96020bea325cc7b05f5036671c8cdb044238aa06bcd2f1e0e3d041158d3e80d3160c37a402380464c4a033c40b1df1008e9d3832b00461bec4694023a74e0cac01192f510f5008e45493a7065622b444782ff274e0cac800854f0a5a220c44584c5004618bc61088991b6e2282011d3a7065640042a7888b114a22b444180d901ae01a4033931f113a192c44c802326562284345866d1ec5192e1df85c30c9523a604d826491a7234c97a833711d131ee35a8a6a98e315f49304c6d844239fa1f6c47d07d9319e2ad814898c31ad427e4c5f8cca1f52103c0b1040d24b63328afc90db02f40394211a756033635a82f88047197480085cd0d72033403480230dea084457e892d0b7216142fe886d23e64e2248ecd51123a356262ec2231a4d313636886ec984301a40338be38ba619f484947938456350a031c81710421ebc3c987a900c5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x164c36b86bf0ad6172c5c58ea5170217d481788d725fe056c2d78201129e0aec4a94b818c7216642aa85931fc20f449bc86f302b236e42cc834506f616fc64b8fdd0976033c1098b809d4b00dc3328ea50de92c968188b249d4b30d40298469154e4d0c90180cf1d4915ae3f4883b0bee41ac97f85af20d61fa441d85f70dc615541e892ff03d2223c0f680bb0d7e41142fc82f50c7242046c886d70b3215ac1bf82010182252a840c7e90dc641f6312838e970308045c0894b129e0eec4a650798df625f283bc61906fd41c691a822520df3d6c2058f60a08b0bf43f4883b0bee411483585af25fd41b606781a4a0d71fa482ec6e31a0218e2822c3930fd220ec2fb904525fe16bc1c65045a12e0e3281ed0551cfd40ce2448a7c8c4b18ec0f486251fba036c4478a7c9e0308bc11682271e0140b66968d31080e34aa808d0111a8140a62d98392a0371b447d186ec911b226c44688892416224a476c8ed1d55404669d84071a79403e113889d913a10542078f56913b22747af4ffd807600e40014cc9999233342038cca9fe735442038d5280e30d0c3d6872100e2217c0768df3081637ba7f6c41508163a727f5c05505f93f8e2968417082248d41158f269fc30d1469288a69fbb041c9094fdb8b0617dc97f4f95892a0dfa69fc3cd07aa17e47e947338e663e548e18d6087930f2469f4fd3868a2ce400588a69f9b431417e4fc98cc648327dec2fb0d6a13ea457c0db01a240944574fbb90860bf27d5d09707153e8e1a58b2f0716040c8a94f9f87662d3a47ec6b3076522463808a4a8fd31fa4296833507a11fa67d18891141e23f47d188910b2618ec6c68a2f1476287c52384a707764f2c21287e897af2f5c7cf48fd9f462984448c34b1e7e4fe43678891040a3d8c47e48919f563eec1a586cf112210b27ddc4c50d9e0d2c9fc8f3f1b6e3eec3178599113623e27ddc89f08593eae1a586cf111a10b27d1cfa3069629841a593289f47154c7d1900126513e8e8008a60988f1294623453b898a14ea7cbd05d07253e569a984071ab93e3e20a8ee69ee70a7c3454d639ee629725ebcd6308163e8a38bc3bf0e2e3f6a4fbc9f714be2f5c52e4f838bee18d25ebcbd71ee71c045264f6383d20bf25ebc34b17ae1bb435782f89e830eec4954bd7869616cc1c648fd8cae10b2260c3bb07d624aa23ac8fd168a24fa011d2ed08ea0f3c2c4866317ae45540288023267e02cc06880fb08761302792c55724e93c6604880cb01a60b1c13f4f0f8bfa1ac427d44ed8d3613b2786c09501220a02055c0ab01b931e60f4866705f631e435993d898f307a445b82fb16721acc63c42bb87ca0ed415d43b98cca0ee2783c6af15fd222e5eb888b07aa2ce2782cda708dd17862e285e0860b0f3c638400f860a22dc0f4800f24b22f5c1ea8b4e9de7198c9bc4d3f9a7e0be22bcc4d10af1388e7118a0c9de307649524eed8b961f42770c2ad16493b661fc8559161d2c2e1578b0a9da715646e14933840e1d3c4994ed184224e141e68b689d8f1c0c52a4ec3850244441414ec1810601eca0d4ebd879a2d3a75ad01113d53a9e10b801f01012d7617e8b5d04213a9641c827c9d47166c2c7426784ce28b247fc6af1b850c260789252801f23fc18480370d66003a6cbc95722b627ca69fc6b51b2d2fee2e58d3e958f16345fd40f381e62b1a748c0f11d21123e074848e969b2d34441d385110536569c28d948f17162c43d465589a61e2a15ac2b50ca901fe1a4807e98b7016c84744978d6a316a18dc061063507e624b81f88efb00ec3be46418d7a19021f8c2a907e13a56077945e9d2703dc9354e9188fa3f722d3d3670b4d0c1645b8304861322dc1844e83a78a30b2303c6c90c0d2da65b482fc9cff313c09e4b4da70a2d32701c6dd0d66380c5a74e5d877e0ef45084ac58df62b12056c0ad00ad388e29f8a2c97eb165c5fa4e0387f218b26ffc4bf08dd37a6054841c9bcf1ad43c58d969b8f00c41fc8dc69b2f453c5a74b8b83ca36ca441c883275607b46cb45d58baa2de2164c9cf066e25f2139cd8504e60b22535c13d09aa29aa562cfcd158a0cdc5c54ad995b21ada6dcc1a115a12a6654c8a3895231bec5484dad8dfa2dca5c1c2cd1705368e6dc8da31b5a3a926f1cf2512c537460188dc789b22c3a6e1c6b505ba2c3a6e0cb4f05f1342e68589c09b670b6c17d4da7804202ca6aacd5504f93686091930c9b3f1e141414d9981ee09fa6cbc1e5181136562c58bd710f613e426a8c0a82d305040b44d938cce48326c8c6d7207e164c17386f88a8315045274d8f81f647ca6c6c6bb0cc63f625a5c67516962f826c5c19f0299356e35d85f31ab536266ec91c70d0610ca6c3cc2b03420e3a6c2c05102f9360e36d8cd50df20a941944d8189b62dfa6b5c3cd1ad535fe8458a2c9133199444c4d7d8d560ca26b6c0cf249d14de06791de8a6714cc29b4d6b8b960f5456f4b33966616fa59ac6bb0b9a2cd25bfc6e116fd356e27886b69aab47cc13f4d3f8b9e21ca1b3c6db252221941b3432582760c9268bc57b0de93456019802103e5048609086269a270b5c1a28324955b4ccc556420385be386c94890870405340e35e86b695c31af426886b695bf1af46048b648a6f2b7c29b8ae09a031bf400b4cf98de616fa5dcc49917412a4637e8a90973f33e4813436785be) (ReplayFast.packedGroup 6 0x33020ccc19905ea3f841a580710d7e2e46136885d83da07942f7885c96bb07fc4ac47d1998a33042058dab00061f440b18e0c90bb18e45ea885d00692ce69a78e610816399258ac415081e3e1244cd34b19cd222e73493bf1cbd1f4670f840b1c4113de2e987d0885f335c10e8cd887a3143435b41998332165c03841999fc20d2c0cc826d07933bcc1e583d316710dc601883dc83330d2c7f081990ab209b419ac301111509b61a5863a83330bec16d82dd00160d2c1a2833519da06641c7906d204a10bc3c98c1b11320934136419999da0f5c217838f0f26409409c837121f635bc7e18fb31d323d6c0768198866b0bec35a8fe1069613e4180863a842313dc37985fc80e3084403890c50102020c03d800b003a09ce0cd8a9c842301c419a83d1069609cc2c682110aa6067c5cc82f916ba05da108d38507920842139c07107a20d2c58a90b30b0e067c17e827317c12d762c992ac962b01c41e883350aa6162c1a592ff1da20bf45ae827507150f4619a80710d7e0f442ab819f1d72161c8598555042205f47f586ff07924a4a1e8c071066a15542ab858b1fc21afc31d8883111617ec37f4335866a0f42555cea1256e33fa447c4fd07ae230c8cd878b155613e21e8c88f07a218ec2fc82fc942b25f4380897487a301c431d84cb07a11efe6ac8f91081e3e321e8d0bf00e20d1431d8d95111e40bc09e85f50d7e0f4437f84b70bf2057c175874586f602846bc8ea11e6639b401e810d024a1d0c3a287690e421efca4a8efd07123e42447d0bf0c72223c06086150c321be2447c63b00e22854245888f097603ec5f04a1580e212dc2c6863b0cc64bfa49bcc2f180612a461144fd8b1616341eb442f9e7241b410942bb83961cf4316407180e20aec1a5842f03ca18ea217c071057600cc00f8fd2857701c415d84fd085d220650689fd095228122d3cb370442368a27ec34b1a7e18ea217c2bb085e01c47f0834b0c764de4379888a885f01c47f0834b057618ec0f68fdb1812155c27d40719f9a01c21d9c7011761033620c840f1be9028627e8a4f094e2852038c2fd1e7e033415d80710bf218ec31a8c4d17de13d4186407185763cfc0668b150dce01c431d80a10c72169c32e81ed1b3a37041d9842f110218ec31c8d9d0aae12dc0608b90915f40ac2238dd880e3033415d8f3f162a2fbc31a865d2322160c4578403126e2d542b586e31cfe0dec1758b99071612dc9678b910e660d0436080710606342c6644bef8ad6174c626862f0a9e3454457867d0ef52c5679f80cd0cc207a431d86350ba61b442b587ad8cfa2f32066c0cd05f919a635a85b3250d19065f78d3886870c0c1a0cb151fda1902066c2bb06820d0c06680550b063cfc17c86e7169e0f2497f83cd0cd11b9e6928656819b0aec1a1858301990d0e1a182fc8c83459c67d40718d82403c038434386860aec1a088af0bee1bba1a1c6350c820d0c2fc86e6868719041a182ba8c830d0415d85570da218bc32087ad072640942d04d3b8d82088c8078d5316e2101c6a847ad8aae425c597434186820bf2164c6fb05910d061a081e90c6913f625284ab1439033606684fc8dcf313431d4343819a13ea1a0c1e9203618ea038c3430f5a1c841a0807110be1b9a2dccd3d081234ea22ac4551a82105c7ac44558832104c69d42bb88aa0aec8628fcd206e0d2c1cf863a88ab374c2dc82bb0c7618e432e839f1b3a0bf4005845507120bec3578f1118f21d7444c44558576374c31d86391b3a16e41cf865d1ef649f422a828305f61abc788c67d0c0511562dc82bb1ba618ec1cf927d074618e46ce865d01420f442aa8db31e221afc86986f508aa0bec357862d0cfe10cc2b78f449ef70aec6e9863b0cba3d7e46386389e8b08048244dd38b720d2c17e4d13a2ee434c1c54bef9e96103c7a745b985761afc5f785f90bee16e41a586390aaa36746898dd31e89344e15d8bef0b720d2c31c8d9d1a2642fa6ced0150c2a245a689c5b9069615545f785f920fa03022dccb990b712fbe2dc93f90c751b9e01f83031b39196e0818bee8c4b41e44bf45b9857616e431d863903ca07a47af8c55049916e631285b906960e2a2dcc2bb0712040c967865b0c7618d4368903d0b721bb232dc1e91ef516e608186bf0aa61b9c2dc8d130dea0c34421865d23ca18d42e99177202a196a7bdd1e51bb11896312838e9ebf19f46ec462585764b3c59785550c7618942fc91c7202a3d1606090be9e73434c1c747938f264cdc69982251e391e4e7a287931e153bae6998f33081e3cc2752cea50442333c12e8d4a9d4b3c2c6e7825d1e71375e2fc80c09ba716ec88e4d4d9f123e426a1cd4d1a8509b65d7826c9b733c842078f229a9b3d6c20a8f64992f3e3c7754341844e45e41a087ad0e42217c6e984151bad1fa62fc87e897173c0c6e5825d1e692e065c08d41081a34f25c0c41108323d7a5bdcb7b1702088c1138d589703350c1178f44948741bc6a149f79a863d842078f64913b3df47bd840b1a9915b62b686b68d83227480842bb85760dec36089f6943728ac5298a432802286a5b6c1d71a551fa65b683dc8ad7210c1c542bb857601ec3f486e307a2155486280810106002c6d9801d019e03f407f825502aa080413d8baf234d0aee2b5800b0fd2411419586e307a2396442a87f720d618e441d8555111e)) (q (ReplayFast.packedGroup 6 0x2d347688d9511060bd46ad4b698cba18ca5a7c1c915fd2a362cb905c951708d421091c68ad3198446385690de92a265468a8909922a2a597c24d259a36ca58ccd9d0c752c56008856095eb2384603941895d3085c65292f895cb1bec6424a8d898e13145464a958df61bf45e3430580222b52011c305004514ce2998b2a906f20dc7098bf68a670cdc99d452f8a662bd4574852f15c92a4e54a870115252b562b08b1880eb129c03a43858dae19842e98ad5118d019e03383431379019e55c8067070a1cca55ccb71156b2c547f94a9d8e062572536c95d142f1c0c4a44a078a1640324e5c3bb142d24de49b87030e0a320249bcbf10e022fe249ac6590ca61a1496643258db60c92482c7030e0227c2481c87d10de240c43f48fd9b56383c00148d389922ada464cfdf0df122de469824c886310c444ac6830ca522061f28c308c8b0284440403d807a1912446c23d1c5121ee2e18608899b197c7ec40679a36133420a806690bb1bcc43d421b81b6086a1d6c3ad1b9200f4667418f831e257a421cef71dfa105469040cd819a333a373c1a30b7d09b642186e704d9210e7d78d6508223eca407c3d51d791b9e20b84091acd1b768c786dd1f6210347d746dd8812104c7da450f938a270c4e689c11396143c4e446a78d6a23f21a1c73306861b022fdd35704f910d66208936831f29440c789fa866b2fbc6b44273992e3462136cd6908163eda038c3c1145d0046038859704e60044862800b0102007c04180cf0d7e01ec07f82fb0d6a1abc181824d01fa007454e92210042040406890371fc20d2c1368335073e3bcc6768559086a2ebc1008a6f14da203c538430384f60a0c330949a84e73f34008414fa40e14aa008cf3f0606053c0088904829f00441398f6304e617ec692889f11aa00ac038802d06061afc31d8e6f0036053c8b8888d119117ee18180710c7645c413986bf1cde0f5c008859f006600c40108635112a0fe46898b79092630ac1c5459f85fa079c6e0427384e61b9c0088b690b9e01c435386bf0bf61b4c2cf86b68caf12ac5cb45fb8dce0c0c008827316d201c43538ed10c7200c436e8ed884e709cc2fd459f8d5e167c47c4273802209cc17c462d93921c044e7427397fa210c35982dd05b20b6c0f9805104e60044038863b0a26382a22ac9ff13fa0f045034273860618ec31a917704e64792181cf3f0606004403888ad17fa1154008838b0dce004417c8bfd060601c442188ad071a040c162829f0c7607b4701863886070c0c03880111f46382a181cf3f06050dce0488097019603546ff43038c720c0c1b9862d126a004403883f905fa0be416e8ab48c5b02540488d250cae490c3164373926a21741818011206622dc17e82f9216e0b741b9846f07522ad6605863a916f006c04880971a4a195c23788b7227129f688d8a7c926b18e442e801105f201c436e8ed28c5b3494316865690bb0c0c03889350c7518b633392fa86073cfc008807110ba382c28983028ad7308c11682271e110c0e038885d00222ff431681990ad6416c25b8b2f07ae081439986c106822dd41818ab90e022ad2597d05b0bee2cba316c07120b618b413a8b2f9d464642316c0710da6416c35f8e1d0c5a18d40f686a70bde17dc2fc86b723222d3c2c7856916f118b62b586d305f21acc597862c97fb004417e4b2fa3ca040c597485d8c722ff400880710dba0bf417c86b505ba0b6c42e4c239a62087c6a04bfd8c7200442fd8fbb05f20bf4038863b001e07b470e8e0323ca040c1c64b759a761cca42ec01100e21564587863b07f23d8c0f686e700691d162058f2e8bf700441c5445583d218ea1b9cfeb06e50d164e081ff14310a9e22a8d428333313c09c40cd819a37da02bc0570332105c20c8f868333355c2098d5080af35346ac401180220664265826c8023066403886bf00ae0e2413682a7068a40bc9ee80110b0e1bfc063865d274236fc2c88b748023066413682a7068a0d2c2ac8010868b2d342fd87d4802301c47f0819904da015c1538389068a35c481785f900160bec3578dc306e6014c0088bfc854f01c40cc805707121afc3a285870dfe2f840bb92931b0a0a9a3a2c071068a0d2c7f0819900ae0e2413684b7110633b42ac815f05d62174379817d02ee4a4c6f28d850e8a42fa42ec85d0d660bd42fe485d8d7e217417d45f18b7e1456083850d891612ea02bc1990d7e09b402b850d0bea1bfa286c05704da17e402b826d03320d2c1a28071169a156417d86af1b860e844278071069606641368b4d0ab20d147f0805705f640bc00586af1b860dcc0298a9d03360fec568405784da066403886bf00ae067c2c386ff02ee031c15382f5184617c433a850d0a2a1ada153c00b05f61644956405784da3f841a580710d7e015c17a885c80af09b40cc8883069615647f0834500e21afc1cf800b05f618e435a86af05ba0b6c9eb8dc30f6a18741fd83f910d200d402b838f054e306a611d23f17c1300e9568174972329541df8a2c8793104466241999fc20d2c03886bf03320bd45c841999fc20d2c13683c9069601c40cc826d1fc20cd417d8c230ab2300c35f85f52955300e359839f0bfa300c94985910a264f3424b4c23868a0bec357834b00e2370c31c86152449169e2d38cc0980700dc29e805697df3ee420a8fb297ab1bf44bf4bb1882e) (q (ReplayFast.packedGroup 6 0x10c2cb8d42835f162c0d743b78a2a19d2191c4cf079a2dfc164c3d5079a11d20d7c92f16b1054e5f28b5902a6133c31c85cb064608420a9c6e105be3bb40a940438136010c0d786db17420a7c1db8c5f058a387407c82c908590ede04d82b500862e8414f81af0dc60edc680925a876f161c0cf85970aaa17c21b3c59706cd0b262c5838902f9090e28b8320835f010c04d8ca10b9606bc33282bf006e493c140809518fe2e820fcc665050202542e580370dbe1aec7ae83cd048630d40e484f30de906be65085cb00860ad404d86bb0dc6080c5d6850d17422ee470e81af1ad64de430b86f318e2148c36f8597114232c435a948c835f010c650809b1fba0ad429e82c91742315435d85cb04062eb458a85df0dc60b1407f85590df607e430b82671ab638dc7248ce91cda390c733825d081e06ba164c6bb01360ad465085cb0406164c0ac859718aa2ee45d08043175a14f43718e1d1fba28c4a338555059208040fc86171282252c7528eea874b2cdc3d88cc12762368a191c5cb0d7635ac1db850c80873284021809b1772315486693771b760372021c09b19421b7c2e582b5162a1aec021866504fa0a0c01b8e15249e014c19183cd168a2b849e08069276d090e1218ade86474f741ec8d13074a4672021c323013632842e586df056a1aec10188c90a1a2ee402186e31b7635ac9bc8c710de6148e95585a08647026c65080431742172c35d86df0b2e228419186df0c2e0ca4334838e864717d4405404387161aec04d82b51942172c10186df06f61b8c19588c90a4615641c783230df6010a291c6df0d76172c10188c918aa2ee45d085970aaa0e3c0d0876d0c2e14bc06e450d85c21c3a1dbc6df10ca094c1288fdf0f6a071c06d93311962148c47a42038dbe0b7c9488e1b0406219449d8bd91961054e16f8e1b19921ecc0a98f250afa0b7c3708c41125d0b26100894283bf2bb49e84043962a177c5d793c9000638dc7248e4f008606c414380e505721e643cb876f0e52077c04e826305910ad665086e301361aec1cf82b50b9a0f349b383d5168a24fc58c8adf0cfa4cc215ac2b50a1a2cf215ac5cd26ce197437183b70c720ad429c8ba7257e31ea29cc65d182e0e7c9b3828324fa32d448b42b5876e197415a86bb0a720afc7f8838c8a730e7c32e86c6876f0ad42e6865d0abd0ad61db8539018e009c1cf902f0b9a19742c082b50ad20e2482f8a988ad30e7c32e82831d260e3a29cc65d0d761bd41db850d0dc618e435d85690b1d0ede32e86bb0dea026c650839f0a1a197437183b70b0214e470d816f071e446c63788c6876f1b7c1cf90370ab24f742e6865d0d762d542c7856d106e2c6430186810c2e093432c856f1e8a4b8c3c983b6906f135c9c88b5a8adb0b7c2b68e1a8a1b1434416c65d10171aec034450d81364d9c32d850c8d8f0a0c3ae83928cb72e845dc8d870d05190e36d842c8abf0e3432d838a8a1b197435d839f0dc6345c28685398b9a197431c93dd192e19fc3408c6f049a1962286c65d0d76026c37f83378c86386a04dcb151ace026c37d89ce81370cdc595833701360f9637d85408787162c643409b87ca026c19b83c318be14e46b443e58df60f9429688370cca026c2b08c171afe143433a43e58df6026c5798561106e199435d885b0d8e1b9437f88550fee157c1f283b5006e1aac2e885cb15fe09f415e8cd487cb1b8c37e8bf707ca31d22afc55f076a00dc35986ab0b9649722afc6c70dca2154416880b0fee220458d8c5918a210942af8fcf0d3648c46254b1b87ca2912440c88118712bce37188190c712a660ba8269071d216e41b83b9013520de37d833707862d346bf85388f5b197435d86fe87872c5416a8337962a026c2b086e30785026e04d8b151bc60cdc04d8b151ac90cde04d8331162a0cdc4b142c98dfa2c6a131c1230d3241ec372409b8df6273c16486fb162a026c5af8e2304ce353204dcb150df626dc16486fb013625743638fad0f52216c37285971531026e37d87ad05922c545488dad0dc63eb409186fd0f4a1e9c5798c3f19121e443b187fd106e35c4596809b03aa49b41318141046e40fc5e34d718d76199475186f48f5b1b8c31c839f115e19743d688c70b364582164c2c920b935be07f82829adb1d747874d698dfa1bec59645398d8e37f498d42c98b06031c16485389acf378c19b8d65867a267a29cc6fb162a1a544be8d650f52216c29c86e49acb266c4db931b139d14e68f5853896ef199414145418a822dda6a6c2cd066235341774d5b84ce000a6a6d0571cb1350e37d85398a7228325c3c6fd170d350626d86d915b134fe30a8ff5122d34ee110939a9a371ecc1b04d13986a35b412a4d0b8d660bea664d2f306bd32863718638992f376448b824d01b631ba5e8c09517a21bcc78c4adda76e0b1c13e48bb8122032c56e45218db61be4290938a8a5f02443c988ba838b2cfc63e81c4876f14bc5d783b691772ebc45d4c8595421c1454d45218db614841944c818bde24fa45bc8b704a52eee04a80910196034c5dd4c4f8ae2366a620d0ed0651308e3b690c30b7d2b5679f8ad4980f291c2128a1e97fb200469e821d1aa52f362e98bcc97f315fc8af47ad8b9a197436b87ac97e30b64650836497df0f2c7794685837e483a341c6850d0603725b8ccaf071d2d3637e8b2c9107) (ReplayFast.packedGroup 6 0x1b3c4418011006e0b0c4329297073e342c2fe86f309ba186c25b8ec10f2603045ff44dd85f60b7400592970d7e164c4de905f18ae036c0bb807b21ce03045058a091402280c50688d313f90c06007801106a2211436792970d7e0c040f690c503ca17bc17a84dd0a6a2c0480580c08a6b0c040f681e50d7e17bc36786b7181217dc26e90c5006e4a5c0088fd9245e3f5429a85bb1112285c1008703048d14d6060849e860300dc43286cf00220e7c29a83011146020c455c0cf19a90c0618084fe8a6b0b0c4328ac9137a033c04186d50f26091c59083118e0628b42988a38806f49640f486b3006d003e008835110ca21142fc85e50d9e4a5c35f800b115614d42c98afd02b2255492c8c010d6a003c1be875d1fee0c0a007c00f001640dc00888bb00a64d0c18849f5881a355a4a4cbfd1e2d22ee008894886231b543c9824706222e0438188ba937b1b3c66a4955802217e400585e5115614d457e82c30b2640dc43292970daa1e4c4aa831113d125565c088bb0e0626f40ff89f49177273c0ff8a5886231c0c5438c2917262efc1888c1890df0acc77045358bf240dc43280110a6a003c63c861b0c8a35e47b28f3304421b52407c1a70c8a35e47b28f331a763bf229ac5f9206e219400882c30a6a1e2c437453580220b0c2fc85ed206e4a5c367886f0022069c161800b206e203c1ea83cf15c202ec0ac864511762a643c98955129614d44a848ab8bca21944558afd0f0a17e4005859302b240dc94b80112356252645d85a714d922ee4b5897112f22a8c4a048ab8bf240dc00884b718f24bb4451c2c310df186c3c986d490cb3f044044845802246ba39cccc11532103c66246d592d214be381897c897f100c20080d11c2d0fa67188bd683bf1b6c0ef433da5da010a19dd18313390ce624c8738845b395472884071ca5021e432833d0daa08b419d862f067a1b5419d822d26ce035406980cb0122021c016802900360254015809306561a2c6d28ff911760b1c4228339115a25240d584bf0a5e3cdc25588a31f8e3d9c7bc8d7b1d9e3e4c6fc8eff00c20fa4147822702fe096c84c4339867a1b5419d884511760354048802d01260cac2028339200214bc50383eb0b6633140ba886e867b1b541168ad50c5e004443a88ab067a21e256ac6d501aa034c11693670d162e82116c6d5045a226a36ac8650da92ab647e8cc5080e2a665a48eb1169236bc7084a31967e20224a2c8fd0402102466249138cca17440f185fc91ff36646aa48d58afe2c4a468c6b91cdd0ce64b889ab067227b245dc97913ea0ce44d946d591a20cac2cb8ba10db60c948a381de838b23d445686d50b262e840e288fe911325743e88a0c824322840904881933a287c1b480b91606257a323c33d12e9189e02a80348a5f191c4b5422f9f560e3210ac21518fa189a114c229045d0c865c68472845b08b456a822d110222ac19043dda39e17a219fc18b24990c861168321067d08b6195905512262a642ef8a312706032c00d8ff90122024c1ee81ab1176251459b822d19810f7651880970bbe2ab400d802d07ba024406580d5097e11bc31a807f27062bb446a852f1eea222c4444aed9462177c00d80cb0c6a2a649c18ff91c3a087c56fc61717412ab6195905b14624c1c06a85a0953321d451846478c8e27a2518ca3112270cac2ef8635115a244a518c32b20aa2342503c70112912346195864311a1075e556933303ae2bda468c8d1129325d44f88339135d25164a48339128924ee38289688e4725d44b8897912d61c8c4b643218656190a090c6d50d72048419049139742185c47f423d800608f412f8e44845f38ac1178cd6845308a41168cda843f087c489492f92da0f044b749139e023174691421f8452087c1168d368a7f14fc4b081d913010c9601782e10649226659c889880ff0b7c03f8e1a92172ee42d048ff96124f4247ac54f20a523363808a588e470ef4391890a919346c41ed84fa80c7076c03148a585be2c1c92e48979e4e3ca4207902c886b10d46468c47185d07260e485fa910319a4432c2d706560be229fc1db283d0d6e11b853f06b5216e04a809104fd20de08084768d531aa4737480b8dc60c1433447b3896e177c1eb84550c8a3f0a3d8c095112d1e660588be08d4700cc887449d8b0a459435186a90cbe0d841af89290df248b4327850b0342281c236849d071d1e5e2ef883a8edf00c40ab470f859e2e0a363c68317411a062ad8ff48cd34a0419e907888ab397422a45e7838e3c1a2bcc57d0af1163e1978ef08adf0b5c47f456d80623602130c5d304c110c62ec84308ad3134c4524171893205c22afc803193915560658d868a7f076c2f3453d8db61a2229cceb9193114be015809127661bcc76145238dc60c141a745158a7e098a286c1db119913ce021883a80d31af43308068876f4dfc48942b58df6099a108c48b0b7d010e021856084074d9c1cf8b35059107e64008bfd1a5906be35893aa81371bec37e8a9117ee098c5b940438dc6010c296809b02a606bc6764153876e433204dc09b17722e84021852d056a1b8c2798ced02a63dcc2e58203057e00dc92781f884072ee45d08f730b961b6c35d8e1d0406232493a850d0b4235ac267821082a71b8c02184f319da14b40a98665050635b41c741538dc6026c15a804309e633b4296815289e7)))) (q (q (ReplayFast.packedGroup 6 0x5ec67d41ab9ae635e46878ccd19fa339c281816512a103360d581c1037603342088df283833b242088ecc837706ec2088e9d02f639920ddcea102f639b20d5c419081e03347658e9f1cce05ee49c918d2119052e26784d10b16052c27f854f1cea16820a5c62f0d6a13c40a582c30e9e0d7c55e414b89e218bc0d584d302f630241ed814b2356162c31784d309aa133c26886b50d62083c73a81c0829706ec46f9219029607c20e0c9330396185c0e092b3029a315a0e5c77b03960a8c128865f2725083e32586b50d621ab40ce86ed0cf6052c1a681f1041e0aea325c4d3099e46fa0bdc4cf09e201543c5858b0d5a05ec80c86ed069a06dc30b8808897b021c9d7899f097a258a30ccd271e2e104478e41ab8c5e032c0d5801b0056160c65c854f065613fc1da801703ea2eec30c8d4510fe21e443b889b117a11c230cc0170a9e502200bc54f1972133c94a814b002d16ee2cc8ad083c707ac0f180348af73ff4039456f8d6e06fc08e8c908a7703dc8f9451d810e2b1458f421f843e2ca217dc30505fa0bec28e86eb001615bc43488088a4b078436a451d85ba1ad418286cf00160fe43758b0e89fb01540298ec284a30534128437f87fe186480e851f06fd114628f901c8707088410e8d5f243e3df21becacf07f908de4ce823713cd0d5e292851f037d0d46461906123360e0a19cc46f22b205dc05942db88f610fc83f42ad880e1472144c03f00e648240748ede83cf31f40df41e183c225544c341a38346079c144821d17fa140c67842899a5a140c67741e7900208ac1128e7883c30abc15689f8834725242818e7b18da33d2007c6831011002e0088351001e18bc0088351002e002c0a5c58b10221afc37586f50f160b94578927509a6135402a81e107b623142358dbf18ad002e0088351001e1b4435f800b05ea4b1400883510dd6003c00582f5002e431400886bf040a0a24060814b096e16349bd8467235605f20a5cafd0b0e46ac91d8d8504f24aba056c2750585002e00b82fb05ba0b6c35a85bb001600441a8800f0da21afc37580ad09fa223c37a86a922ca3bbc23587b518ae05f42c9861b03562ebc06782130f263212056c00f015a1854008880906a102b600883510dd6005c17d86b30d6a16ec408814b040a030425b80ad26f611447cf414b80220d44375801705f60b742dd800b0b0e08140608457235605da00bc01106a21bac00b40378e0225f200bc1a305ea00441a8800f0296005c01b92750022069c31790c50da21afc0f38055074e0f6c4648d93241a1354462846b08c22fc40ad828906071ce453641e78da236f425b8946802f00440a58351001e068c17a80370c3600440d3862f218a1afc0f38d152632005c14488bb04731c0441e41e78c36004431790c50da21afc0f391cb04721e549e742898da23e5211cc1a7096e1ecc6cb8842829700441a8800f0c5e068c17a90c50da217fc35f82eb05121c245648a6b09a6160c35880550dea0df41ed846b08c2364c373913f03e623149138339040a037c0d6837f0daa052c06687bf13ee08946748d110472352a0a5cb810a7615ec1ab8303029610342818cfc8297332c6868ce304b6052a1abcd4f1d0e336c6838d53198e140c1ab92a88af7106420882251f1514ee29d8d47224e33cc6828d490a06249229dc419044a3daa181c86f16162f9a144c01106a2003c0d182f50d7e164c1448fd50c262022144c6d10d7e16641bf85930c5e0814862801106060a2468a931909c203048cb80512356251453643038da21afc2cc837f040a43140e6801103ce30048e583030182363c4a288a312ad0c0e493914d128d068e005801106a2003c36886bf05f61ad416e81a3034e14ec03d8083206e033c07f8fbd0606055430d8b2f04022ebc53d870114e514ee00881a305f60b7409e82db0d6a0d44007862f0af614ec42e920d0c5e14ec7de88d7096e49d400882c3040a002c36886bf18aa2024109917b0cfa1854407457b8016004429d927510ba3154404867d1d5a2b7229dc2050022005c404867d126e1c045168a390a7629720d1c2fb05ba1ad4007801106a218bc00586d10d7e192c0d1807b0106045481b90c31846033c07f80fd0de615ec18181551e222cbc1028aad1512234c54e824691a72ebc5388a751b6e29e20d1c01106a2068c24bc4471011068e17d864b00220d44007862f0016234c10284970586068a24bc01106a2164c3178205180220641eb93cd0b3231549ff86150182125c07d80dc9113020c04080cf2541203e444880e92ab0ab4159899a928f3e5406049039fc625242048d5086fb004477785f106fa3fda188c0db2225068e36a87930622091a007c00f00220d44408800f1a4a0044014813d0056085c06581a31205234e06581a3005204f448148bb9dee3bec2058d209147253c38b8950911303049a48b81111225844b3896512da25cc742897a911334bc4418cc308222002441c991131610944cc46e996ba251a007c00f0c69078617a86bf03c2220c3748e6f1885220e35f8e6f111d21168158caf04f516ee03d80831d82002c17d80fd0b02300a1b8c01d06e114d603d8d6f010513760808e968603302427d403780222c02007c00f00220d4442286cf252e0c0444184cb006e43142fb8afd096e03044328011096e186c32286d5137e413c50440378996) (ReplayFast.packedGroup 6 0x3d2c3f18edb183a3cec1ed87f101e612a62548a0c81e710f44088dcb02023d3c2208f4d0ae20f6c65580f31ea61b0c42947e39b9634e40808f4f08fa0f6c06f87e30ed21fc441f8f4910ba12b40c9843d088221be75b885fa2e63d3242ec1010b523d3a41fc47d088a4d1a408c3db01be03d469c8811107b01cc40dc03b1c752046408871a9027140428b848f1d01204640780f71db603e479d81011e9e3d2c23e806107b61e567a383811d2a0e4447944b181ee3b6c07c8f3b01ea34e40808f4f1e9611f403083db01be0344067803f247201cc2ff871b0e4a1c7c3e087f309621a447a9868b1e8e18f40c194590f6e3cd43278f4c896304047a787c90f3a140407b8edb01f23cec23e806107b6037c7d384b11e9a168c1608eb701161e52407c0d11956144c83b92968fdb095c12f825b1e063cd402a88ca8fc70f6c3dfc71f0f0d1dce38d8786807b34e410f803d1e05154602e8e8087b704047a783db1ea2106469c840d1e96104c7a480d107420ff428080fd1db6169407a8dcb01be485c7408485830219e471d43db87b612142a88f528cf3059c8418c628aa304047a7847f07b6037c0688d090a0a144c7a48f4d07fa1054047843f0062008469c900701fe03d48d68edb1e76372c740812d051a01740c0877287b70404143cf4f0c823d2c20381b5a06e3d22096c859218a3c0a080c0df1956041c07d810502023cec6e58edb1a72022401c805b025a3d4c33c949500e6217c78184270f6a2dec3df8f4b11d60f6c2fc81b50e5218ec79a8551050e3d3424087348f7f04b47a981011a7203ec6e586790072037c3df80728fc3231479a47bf8f6a12147a847b5882e10447a487b386ee3d2a33cc1051db6109c390876b020a3b6c07d8dcb020e3cec06f8e3b02ce1eba313c5df040912162898144884f060c7a3412d820234e407d8dcb0072037c096842711d601cc2138f4b090a041c79d828d020234e402d80fb1b9602240828edb01be1c6c313881502fe3ada213c7b31ea204b47a481071e760a340808d3900b603ec6e58039020a3b6c068851325320ff43bc90150bfe0e542ad8f4d0906110c9b984271d6e1f843f1862710261cc442f8679055e48f23d9c0df020e040407d8dcb020a3b6c0968f491a7200e420b8c690e421dac79d86271d6e058c0bf87af83221e2e1c08f468c4f1c6c0838f3b020234e402d80fb1b9602240828edb0f2a03ec6e581051db61c74394848509063d2c7a68627122104b60838f3b020234e402d80fb1b9600e404481051db604b47a584850f163d442088c690e361e5674a8f468f1704b47a58485020e3cec14681011a72016c07d8dcb0112041476d80df0f161cd4394879507b701542fc83db1a2a095c6398e3a8f2b022469c8039043e316a3c5c1051db61dee0bf81811d6e512c740474f8a2e3a021edc3db0c4f10f41abc4a11c7504b644381071e760a340808d3901f6372c01c8089020a3b6c65592171d0204b42418f4d089a3f9c2c884b6825b060428083a101be032c62d812d043e042c1ab86268567107c18241978fda1d9407585a5032e0acc53147398d721c4a378c2cf03b6248448482a90dcf0cac1c546a98dd6186c3c9467ba7ba244a325c73d0df1159e2c680c68acb314c3cf90470f5e1594545926289db1ff42764559810e27422a8c44d1fce12dc94283d68a7b03a48c54521980a27fa26ac5f907ad0f7609183dc8347068c3c943e38aea3e021dcc703136d08f611e888c811b02348f0424b84960ee468f840d1a410ee620784111df9092e77c8d1d08323bea0cdcb8113ed05360a8814c82df066c06e4151a63a01fc0a886bb0c6505460a886f5263a01fc5b441518de22c1c0b78151066d05be70d8b070de21bcc9488249049601fc1dc85510dfe1f540b78f3f071e0b1488d92e701fe0f8c26a84f320ca10cc48b8b0705be19f44858cc90a41135637885510de60b7c26a81ef00aa156466485210a79156669f85590182283a26ac39f18de3d7a1f1d31d00fe18ca1dccb070de20cda15dc6e317de010a128c251002226949ca8087137d0946590808707c62b020e2cf6d1bce002c17c41c1a19a067c2f841bb804e199437c81bb1ee6033c151838f04fe44547f841bb804e33520d5c3490c85003e0078b5100220aec5e74171868e002a007cc1305762f3c0078b8f02e20d240d54171982606ec15d8bcf001e2e3c1288c0f0d761bec60a81c51779003e609800f162207040dd84d51821003e0078c9b1829003e0b882bb179e200c1dc8c13001e15545de400f91f6003a1dcc2bb179e0944607867b0d9e031c33286bb071e16bc9e783b911aa159c5a788fe82e30aec5e78251181e06ec3258b11018e009c33d838f19363054367880919aa16bc0b8906c8cf7304c15d8bcf03760af466a86fb0d9e3052013c0271d51192e0dd8c110382304c26acacd09a70abc0ff883f26350aee3818c1284a3177c0dd863482f70abc0bd420f83b24f543c787a310364da434e8cba8397198461e902b179907065668087065e2e3a0ddcc13040a18bc0d5c6fb182905ee0ea8db48297103c2bd40cd9dd64d3420c840d1a59005e31784cf09a2192c0a581a70eda455c2a786ad0dda135426784e3040a005c09d9227069a0bfc06681ab037605ec667840d199506ee688840d1a1905ee0dd840d19fe05ec67441bb99c6)) (q (ReplayFast.packedGroup 6 0x1ec7818f3b1b96097c547400d810600061ed81011e9e0d5c76d8427001a3d240228d39051200fc38e872900022e7401e400186ae3b6c0008eb702c238ea000c00d1e920f6c0808357008a34e4144871b0f8200040648f4f023a055c0fe8196808b0d5c76d80f51b9604440808f4f01ea372c0068f49173a1cb43b580ff1e760d5c76d842701be1eba000c00d1e920d5c76d83db02023d3c000804501fe03d479d8dcb02f2111482c8f4707220e045e5404582be00347a483571db6109c1ed81011e9e34e401f8e01007b323c6e580f90f163cea000c15f001a3d2406483571db6109c35986af0d6a0f6c0808f4f01be033c65580011a72016c1448e010e3e372c07c84b1014e02a479d8ba312223cd47a6847b14fd00060af800d1e92032400083571db6109c35986af02023d3c06f8cab01fe03d479d8dcb008a11145ce81330e5a1cbc3b5879b1e8e0e0414581950572128c4508551214d00361ab8edb07b604047a780df001a34e407f80f51e76372c01e8f511a123d2c030847d0222071c71d8175008204cc04e87950e4d071e1ab8edb001a34e407a8dcb022203fc1ed8f3b1db63d1c1c88a80807b003469c80f51b960d5c76d8111001a34e401e81011e9e0d5c76d842720721d9c39485a5001a34e407a8dcb01fe3cec06f8ee5013e0e7422083a31e9900f607a8dcb008238ea006c3571db600040808f4f01a20dfc740800d1ea200f49288f4a807b140c247400d86ae3b6c1bf8e81030201ac02d80c902023d3c06f8d091e9611f43f180f91e760e5438f8a7f1e6a071c01e808f01163d3475b811d001900f601e8f46872b0f6c06f883c807b01ac1ab8edb1a123d2c3f180f91e7604047a7847d00b60f6c74a871b0d8600f21bfc0010192046409d435786ae3d2406580d1019e307479d8c1b1b9603f469c83db02023d3c1bf843d08823d341d183e31d6e0e741ca8850873b032406780cb04ae097c12d8f031e6a06f402a8c2104990d5e06880cf1836372c07e8d3902023d3c1ab8eb71c020e560b28e3a86af033c0688c1b1b9604047a784450196307479d80fd1a720f6c09992f6832f156c1ab413381921acc35786b5019e32ac12b825b026500060808f4f0a0200047a481971a72482438d87c90e921e747a5852706db3a041aecf47246638ea1abc8711e99065e28081011e9e037c07a80fd032e372c76d8f4b0a26149c7a88e810b4a12120cbc0011e9203d46e581011e9e1114280879d0f961ca4407400182023d3c000847f08fa1ecc7a9413397463cd2079c1190271000628080c90d661abc35a83db02023d3c06880cf019632ac7a380011b9603cc76d80fd183a34e479d828b0266061c0c48eb71d02149c7a587870e361f241f68e8f072a3d341f1856f087a20fa099cd3900b602241ed80df102a1dca079cf4701e604b681b8d3881e7060c0008dcb0112140406483db02023d3c06f805b007204b47a885a501e631a438d87210e9220543b5829106da064c75981331d6e057c740835d245500061ed81011e9e037c07a80f901ee34e479d8edb0702060c0968f511dae03cc0008196825b144c4098f4a81e7169464540c987b604047a780df01e63d440648d39025a372c07c80f71e763b6c2d2839d06ae31a21cec0c9103634e20cbc05b03063a540cb43578e421dac1ce8f46825b14a47a4835701960344067812d1db6307479d80c91a7203cc7a883db02023d3c3c392f70e361c9412b825f04b61f043f98f031e6a440492f8f530c7a193c3db8f4c8a530d5c06580d1019e04b476d8c1d1e76032469c837f87b61fb497b435781960344067812d1db6307479d80c91a720f6c0808f4f087a11042228f4d1e923f2c31e83571ea611fc14686910f0e1c6c3ed867686af10f40808f4f08823d342228f491f964e4432482ab99561bd2096c0c91a7200e40798f5107b604047a785a518d21c7439087290ed6064c75b812d1e920d5c0b1c43d0882217a096c0c91a7200e41ed8c690e3a1ca40808f4f088a0d5a064c0f501fa372c76d80c90223059c71d40c981ea372c0808f4f01923d2422280f31ea203f476d85a507b6037c5ce872d0e621dac3f984ad018a40e2064c0c91e96034465583a106fd032607a8dcb011203f476d80ff1e7603cc7a881011e9e037c0658cab025a3d240278811087a11047a683a30ae23f2c8b083e30ab63adc0b1817f0192052408581110bb63a04294813a819311f403085a50ebe1d6c3aa87f301921d9441982ab032920460808f4f01fa3b6c07a8dcb01e63d4442c8e90901f03d46e580fd06ae3b6a096c0fd1db603d46e581011e9e111474887f10f8a37c471d40f3901e3d2c4088dcb01e621747a4806102023d3c23e84451e8e03f476d80ff1e76022474a87270259189e31383c690bb40dc07948598fde1ca41ab40f39022372c0808f4f101e3d2c1ed80d1019e032c69c87e31db63074079883f10b21b0c7a44859839a032c06880cf1db6307479d81011e9e00e41ed839710b21cac39890ab0f8a1fcc3ce8651078e1eec364887b25124a3242cc0cb01a2033c60e85b30072037c04f815f0716069a429c5010f3920fe79d8f03007a438442c46c38bf20812079c0cb01a2033c4078f4b10221f8c76d8c1d1b9604047a7843d088211147a68f49074603cc38f8ee9007903ce40881011e9e032c06880cf101e) (q (ReplayFast.packedGroup 6 0x2f605c8513002902e60428e3b01723adc0b28013218602f480a88ea817b021471d80b91d6e059400990c31a723d2402481c7087a14a205cc11f002902de80a8f4a810b005471d80851b960d7405b801302ce059476d811f1d6d02de2268014810b014c0008459016a2b5c1d183d918be1d0200ac015010a372c025c45d08b60aaa00ac4911c76005475b810f010a372c7a88001022e3d2402580b9016e2fa40af80211a72462418e84330e7e02f42ad91bc8097045c7a480851b96000412b810b0042012c02893e71a723c0c31e81c3050a090479a81b104761e2438f920920e63d3a085c1171e92124471d80151d6e043c0428dcb1ea2000405a815f23121cfc3aa810b1db605cc09584370ab61542085ce3b1ea2005475b810f23121d0c0bf831f02163d3a095ccab15dd045e0428dcb000232ac56b939115de3f2a00ac0851b9600042ba801502be07f40ac801d0062047405992670e7500560958f4f1ea202146e584910aea38247a484131c76139c0248001012e037408b8e81021a462439f8747218e1f243e38e9b1e963fd4a0b843d078a0054096815902da3b6c2d28308825b18f41428355049208fc79a41178aea045c0ae813905be0c9a095c0851b96000422980970aea0f8c0ee803100421764093d05f016e1a0c64140859ea238ec00080990082021476d80e302ce004c24381271d6e15d47f38c951e92139c0958e81021a494c3eb85a3087a0b0436c8862825715d473b851b247614da093c0851db638ec0b380131ea2043c0bf810b0e8646241878f490ece3f9c3ab8c6682171da424740859ea238ec0068d3901c202147a584110f0e042c75b8165063a15bc00984851e91042e0068d391ea202147a584110f0e1c844038e3b0aea042c7f391571e9214042738546821715d404284910026057c7ea8e770216408a042c00d0002070c69c8f51012e0ea40428eb70aea505c093801302be055c0ac801d049230b2093d417012e16d467b82c0810b0ea40708e3b02ca0c7430080851e91013e7a88e3b00023fe400e804f02763d244989396821732ac2ba81fd0b5e00c47c091652025022603d8dca808b105c1ca4039a26201ca009c0891e76011469c80130216015471d8039021e3adc0868e810bf2049c428825704b61f82093c2b9203102260228e3b0072043474080130112095c093864105720e8488d83fc824f011469c80131c7600e40878eb71e9e01040b181c68217011409580899a7238ec01c810d1d02042c42882b9027500e60098f4f1c76010401c8f51011204b40228d39038e1e1c428843d0e3a095c83a8127024a138c175812b0bf23ea2095c2570132000409592d3171504b620680851e95022601c80131c7601047a78f511e9a11040968419038d00e60098f4f1c7601040228d3900723d342208357038d00e60228d3900263d3c71d804106ba405432081c700723b6c25480e701320d7480a8f4b02961c943f9847d074616cc1bf82c10bb500e67a780130b5200e2022d03700273d3c04c8f490026101c2098f4b1ea2144c80a846f073a0282009cf4f1e922e743958743215638ec02086491ea2004c27184e5008a04940448f4b0a26074e1ce855281132e7439587c521561c9c222808900c20e5c3ce8651078e1c1c36481d305a242e2022ce3b021a043c7408eb71bd640644298f4a80272e74395874301ce01040228013024d19265ce872b0e86039c273918900260112300ce3b00821e1c0e3843d1fea0f8c2edc55b0ade3ada095cd391e063cec10f812a86bb14141ae8f4f089b113423f435d825a3d2c280874f0f9a407c1ae4571a4663d1a042c001010a405400085051ea210647a78fe7089a16445a1456f9c760594087871b0eaa15460c381488a5338ec75b81651a7203847a48e01063a3d3c7a884870b79061e0c38f468a37107484343879c76059c0718e810302146c21e84a1070e1cb43b591b28a373a040c08e3b20c63d2422183870b4600045a14511830238ec071800118c619e43a585a30e52128421e8b428327114c2888dcb0e561cb484d876b0326146c75b419381c638ec0b3817f2366064a28dce3b0aea1de4280851718c63a0223fc487000216c425c430f9c7605840878f5108fe462469c830f1e91144671d843d08a612c62508dca891f00042438e3b0eb245ac2478f3b183e1802247c17f091d128e14f8f3b091f03bc7a3430f8746013c187447f9c7605fc81c8f4f08fe03a418e8f49242e3f9c7a5855b082220d223fc17f1c76043c740847f1a7203a43be831d0eb23d240a484858ab63f9a23fce811c76043c8318f4923121cfc3a491f90ea63d2c280945681df03bc897439d87b60e721f6c43d08820f640298dca87b70e848df439d9e92168c7a7800d1a720b6c80a8f4c85b7482487e82da872b139c4ff403f807e31a21bfc4911f02382421e8dcb01ce12b2042c0851a710dbe8318d3886af342432042b99e9e34e420c86410a363d42145c1850e921d5440a908d256a0dbc7a34289a0c63d220e3c78701c247c20cbc49901b900e607880390f0e1c7439087290ed6027c95c8193087a21ba0cac28b1e8d05e64738a0a826714048df411188de456438a41018c8a3d3a07ad1310f0d032649190030e29029e28b81df230902760008084808b1114288403d800202147a490190a0237ac86291691e96) (ReplayFast.packedGroup 6 0x1e474740858c8201960048fff1db501260248d3900b63a047a580091db614042818f5100ca3ffc320406580123b6c2d98e3b007600547a68f4b073612040328f4f01da01cc38d87250f921f043f990ef0f7210a404584ae80cb3d2c0048edb002a3d348ab80650ab6118c3dc8dcb0f7e1f7a024ce3b1a7200ec02d8e81002a3d347a5839b0902002476d8f4911d6012428085031ea216cc0428f4f22ae156c3dc87df0f8a189a042c0151e9a120490480ed0e361c9491c87c10fe61edc438808b1f4d012602491d100f31f3c3e9901f0e4a21b45c2405b9d02016c7a7843d00cb002476d800100bb16d45a1405b887a00547a680091db6110421f8dcb1e92014c3ae83e702be3adc02d80ed22da34e202dc49b1c7600547a68f4b090201840048edb011e45b469c8641007601cc145871a807f119c03c927e801300547a68e3b00ca002424084831e963d4c01f805b1a7200ec634871b0e9201747a4921707423a040998c6280bb019400a8f4d001212047a5847b1e9e120c7a9803f1ea238ec02d8d39007631a4390876b0e3a1f0c38d90c7018a11e400084e707320f1421e84430846372c048873d01ba04c479a84a31e76057c94f91f31e05016e03280151e9a00242408f4b08f63d3c2418f5320c63d2402d85270289016e71d8f5109ce00547a68e81021a02da01fcf5100021ed469c8e1710d100260328f5100123d4c01f87b51a7202140048f5300ca3d4401f87b51a720a240048f5300ca3d4401f87b51a7210247a5807b028a372c28085270a223a0201fc0091ea63d1c0c180151e9a023c71d800100b634e401d80e9011200fa02dc0091ea63d1c000808d00ba016c044c73d05210176032808500c23d2c02e8e810a4e3d4471d92171fca3d2480b84e711ed016e0048f531e8e060c00a8f4d011e1cd439488150eca02240c18e3b02ce038463980ef0322095c79d837b0f1900267a38183002a3d340478e3b053200247a4809d1b96010407180e1017a0dbc01fc05b007d02f671d809d1b96059c07180091e923d1c14c818300ca3d4400a8f4d011e02f469c805b082242bc7a5877d242e3a0205ec009036902760048f4900ca3d4404e80bd000210642088f4f1e96118c968409d9e8e0a640c180151e9a023c71d807b1a72016c01d80e9007f41a463440099e8e0a640c180651ea200547a6808f1c76139c01f8d39013a002405bc08908861f5a04ec0151e9a023c0328f511e8e060c14c803f1a7238ec03d8dcb01c6110c9378734811b038c044403f80b6105c0749069007d0216070808880cb0214046806501c20224320406580020192046ce3b000202dc04e8d39007603a4039871d0e52023424585b1097210f423184b0811b02dc0708dcb00a63d3c0428f4b1c76027469c803b01d201cc38d87250fe61c7c2138091002a3d34240839b0f920fbc030808f00022054142819501ba3cec24c8f53011a19c479a810b095d027604e80b681c338ec0b38012816f02dc07180e91b9602f603d8d38816f038424580151e9a02147a5848107363d2408080bd00c2023c000877b0e6a0a1405b809101b902de00080b701c2122c71d8f49009200547a680851e9612041cd8101017a1c740398d3900c2023c3bd8735050a36a41c38dca81c300547a680851e9612041cd8f49020202f43f780e107de01840478f4f01e210fc7d381170ef61cd208bc5ff1c76012400a8f4d050a19c47a984990d1618f410285df1ee104067a480151e9a02147a584811c76168c2d88f4f01e210fc16d84ad1a721fbc39484a10111038600a8f4d010a3d2c1cd84810f9642ac3f880bd0b4616c47a780f1087e12b205ec7c31c76012400a8f4d000202e47a7848b097210f431340b98f8610fc31340b7810a3d2c00a8f4d1c76140428b8e8f016e3a02045c55b0cda4e7c7a940858002012c289839d010a00040258100810b144c24a83fd0002012c32a81d28097125409a40158096372c05c8edb1c76059c0098015032611fa025c04b092202f47a780b91db602147a480151c76022c28085130a2e3d2c740847d080e474405bd02118c5022e05b80b9002a32ac0458d3912462fa407085ab02ee2bbc2ba93cc81c3022c69c892301720b040bb85810b41022e05e8f4f08fa02147a4839700c2038405c8edb01e238ec0248421241248e438d87c90eaa1e7436481170b460b0475b808b021e05fc0b08857029245ac3838fcf09920b3c2e49040822f02f47a7847d00c202e476d80971c76000406e828501ce3adc2ba83e3086e00c401083b1024d039e045817f02c214f2070c0851e92101c05b40bd88fe005205cc0150172372c05e848708a616f205ecf4f01c202dc0428f49017a34e490487250fe61c6c3e4871f01da016c07080b91b9619440738e810276406400e8eb70116061c23e80851e92025c00090af050a03742498f53011a19c41468f35055a3cec085c43d25b9039e23e801501c202147a480bd1a72482438f80ed00b600042d982c103863adc142808b030a42ba070c0851e92038438d9209017a34e2070c501010a3d2400a87c90f3a144c7a540bd811202e60428f490172140407080bd1e96430c7a7801301ce11143ce847d080e057c85587f1048a4022070c0b90132005469c80e10a2634e428080851e92005471d8f4b11d615ec38d87c90e9247440628b850e9d))))) (q (q (q (ReplayFast.packedGroup 6 0x2892092c6cf1149047e6dc8d28822f19f4386410fa6ee1a1a085c4250286409c3cf90470ac504062e6865d00420f547ae8d89073e4b3449a80db086503d638089de81e310e473840ef80f6020c81b883681db0abc0ea8a6526d103ae72a86eb1cd903a61de81d919ca163a072c8cf1769038e3818eb481c30bcc1788087059a2742061c91f0085011e02389b100c301e433189b700c21c0486089ae80f301e44d88047a502011c4dc4079936e269c37d89b900f22694253862f1366258c404866b01c226ac36480c3104a209c3fb884127961c0434989a9135e0abc2c180c7130101e631789b312c607ec0ff899f00f2414c02dc3490486077a023c049008d012e0ef8325167d01262ef8879009e26cc02589b70092269c02d807f8b1231542a780850a1616fa027c5ff0c5501264d880490f2e26e2024c04912c626c403f80e5133d01264db89b100c2012400a80e3135203a44cf89a5077a2684169804f13561b3438089af0b0601a42a784f9136a130c2f0404980c201240258634809326c44b18049136e26941de84a70bd2207c3f58701135e01a42c989b5281626b2071c6cf09c6038c02589b28093269400a898103e2018407486cf0d7a21e402489af0b06153c2cb8c23136e18d42cc82af18aa02141be80dd0c32041c2df40e990f206aa072c0e5077a2692072c8090cd603944d9841f136e26d41f089ad0e02164c4d740e58cde4a249aa40e38b860f0495e88171046038c4d086f90cd603a4072899e81d32c1c94888e51369038e43c80e90c8626dc1a480e281d3170c4cf86cb05a61c4426284c71356166c4d640e58cde258a071c6fb1371038638092de81930bd41a940c58a3a004403a40bf862a04f205ec52106d60fac74440b99406282c21289fc816f301c52f40a7812224043e888b881470b7c68d409f9ff6375a04ec5cf0bf902560438ab2812741948748ca2811f287c842895e811b050c2b2408b8d76182a00ac53f002902160d085ba80fb129432b40798e06268a03bc369000500fe07d803e80eb021c6b389b90eee2742039c07b02f901961de807480c34a044dc405b8e0226ba025c04b135218bc4d8805b009e26aa02dc9a50d9e1404262853100b6269c98a8717136a14fc33e931d0395016e35c8585200614fc38b404f8b2e012e4d780498e0226da023c3b91345011601580950036025c0fb86610cb100f686285348077198444a4039882e106478a8fef1e3500564ca89b103aa25da009c58509e500368fe82c480131aa410f4005845238b4725822b19b9000600080051e92003469c80391c76144c28f8f5109f60112000c03900123b6c000801307fa0eac00a8f4f0b6a012c02381a4802b00547a680051e920e6471d800d1a7200ec20a920901721c72002c0390742001428083fd0027125401c4005807234240328f4f001a34e47a88419000a00f400980390742002476d80151e9a000428f89fd034a0b941f64005801a34e40328f4f01da005401c83771ea60e8471d803b000210f40248f51083201cc39287f30f763cec24a884f183e00140bc40499a1200e201ec3db0071004e01c83db007a019400a8e3b0b2247ac0248dcb201a004c2fa815f02ca0dc40ab8eb6809347ac01e85850072002476d8cab00a611ac89c911500123b6c063930e807b01947a78597001e284c2538a38807300f486180411e9634e401c8411014e3d4201cce3b007600f401c815f009200547a68f4b073601840048edb011e32ac07a8e8f017e372c3e9907502da1c9475b807716c6043c075870b024a3cec0e791151e0601446ee403d850e00e40048edb02be004c6e58f4f0082013c076803c809f00547a680491e963a3c3e987250072002476d815f0026372c0208e3b16c600f603e8d38807301247a580091db600547a68e3b00f23d3c01e90091a72190401d80ed007100f603c8f4f00823d2c00a8e3b1956168c02d80851b96004c0b28eb7007a013a042c923019211a45a0405b80f23d3c00a8f4d1e96120469c864100b501e60048edb0b6a002476d80010349016e0048edb002a3d3471d803b01da0b6c0398f490e4a1fcc256843d08821d746e540498a0201040ef813e808f3d44172861a80833d2c0048edb00023a0402480410a063d448a9815f00f6372c861801280833d2c00a8f4d07361204740805b00f20fd41b6874b0fba10a42e387b90ab61d443de87290eae3a3c00080470e7a3cd4020808b1e8e021475b808982ae056400e80311d0502161bd866b002a3d342ae91750d960c1c424404182be01040428eb68083057c0048edb1c76024c0b68c251b963cec02080e5013d0216000873d1e6a38ec08691d91e8d011e7a580151e9a0e6c2408e8100b601e41fa836d0e961f74214863d0ea21ef483a87291d1e012471d810d00c2002476d808f000232ac7a988e70ce6428478180470e1606b40448eb7030a0234045815f024a39f40e883550146094c0428dca811b0dec7a3837506aa095414d838a8117002476d80010119022603080151e9a023c71d810d0736011c38580091db61f743dc855b00023d1c0c48089011602360d491dd0b663d3c2068f50811738ec02390750e52002476d815f02da04946e581d1014502261bd837506aa47b482f408584e2445203cce3b0f9e407c2b840499d023d2c00a8f4d1c7634e401d8049010a) (ReplayFast.packedGroup 6 0x358204ac011039e019c18281c5099612dc7e6819910ca4c5c94c8b0105862ae45ba83410e660d0c360897d012a0ac454b4067839e00440cc830510ca071435f81a703a21acc16e8fcd05fa07a42fb85f905861bd409081b506e63f2460585532532019c2278b78836b004418281cf10ca07447e681c712760bf40f481a703c2048416185f905ba0b640aa84b7245e19140e181b51bbe2a649418379129907460e281d10aa60bdc18286cf0d7e07940f685ef0d6e381460441d1838a0bdc18286cf0d7e17bc1e841cf9eda0c120e5c1ff0dd600020e3d403002227c2056c311015a1bba0e2c30520020d2c9ce41c1843a34aa0dac1c1036a0a820e1c733010e40048c281a700cd07060e08d51044e3cf20e0c22316a506d600082251ab906b681b893082e3152c0e240578d7e06b40b8854d0da6015c0e092350912070c0da8f14838712240b886d30d7e105c78e81b585ea06d20e0c0570d7e349c6ac8d5105ea10246a98489036b481c22841ad915a06b402b86ed0da238940d8d235123906b645681ad036206d478a8f1b08163c5c882821f030506d62d88ab90542021c0da8f43044e01220dac61d194906c60d685b11aad06b6456849b156a0a840d88d27035a4a5a0d8c087082a3c540d68ca51e7a089c0c141ad8c5e34548df41a99bde37dc20b8ccc832b00ac00d81ee81eb381c024407f835201240ca89e10022011c03f81d913b2048438b89db13ca165c07a419593ca06544f3887f0e061c044e989df0b2e048400889db008e01fc4ec85310c5e06ac09089db13c60fac94b8049137604fc432819103fe01043758f6080ff011c03f89e1032a279c4f287030e02274c4ef8583018e23d44c289bb0c5e01240b689e280ff01fc4f381958df6279203fc0470352012403f89df0e02279203fc87f0b2e164c47a819513b627744dd89d7099201fc99a89e28353274c38189e4832b23d44dd80e90241064e574800083230cbc024418993da1c5c4f54161800e013e33390c0800f165c027899700920bac29f812110ee062481d8cbb0bd226642e083b5077e0ef44c6898b0b06153c30780070ad2308c1fe80c1096a058433e90930d8e40aa0c4c04f132e0124175853f104206243d490cb130a1ae42c98809103219ac4cc88ed11062b1c6c84189810e0cbc4c1418783b20bcc10684ed0f4d048610280b9a152283c35c80b9141622142e68a0d0e061c044f48a050d9e18bc2cb80111412011c0248187131205b44df86c70692033c0904187941a1c0c4f480b914161c0450287ad12960044023859314060944013806913aa02344ff40b9830e26fc0248a0d0172262485f870313d20814008804702da18bc5044187941a42fc31e87030e0227a4502820517720d24829862f17423dcc81440b9a17e221424f81ab137e081433290bf141a012435c863d0e0228142c98fd9017218bc57a8a08830b23bc02141798e0228920aec4551bf5045e10f804880cb033c3638d82809301244b7815d12fa25ac380853112ea165c4b8404992fa05e44bb811712da0614312804912f2061c35e815d0a5a060c02387010e0625d44b4896b0b2e160c2c9814b077a25c427c897312ce1ad4032847112f60e1400a418792fa0574296811712da060c0bc8977065601d4626804912f106164be815d0a5a1bec380870312fe25d44b481738d9e30dc0cf8539071d05764be862502ba045c36786b912da05e44bb87010e0625d44b4859312e605cc024854f0b2e1c2447a8979159225c435a8c5523363e544b5821300ca2f8c4bd41738b2625cc0c1817912ee25bc9d6920b2802161c4bd830d00290576312811702f225dc0ae892f12de13bc3ff87a90ff620740c1804702e6021c4b282cd05e2005450a832b02f225dc497896f12da15dc972897912f63134186896b07ae25f42db84a71cc105ce08b817912ee0574497896f09de1fec40e8183008e49cc986415d82ba25c48f58a1482bb05cc19581170306011c0ae897f0d8a13cc37281cd206905760b9832b022e25b40c18179006e25d4942854f159225cc0ae9161002a39ac212806912f505ce0c2817312e106168f5897520b62f520b9c179022e05cc31d86d1196e28520b9c50102f225dc0c2863702e6395a0c2c18300ea25b40bc897712f2170c49e896f009225f20aec183008e0bcc982817912ee17a41de896a822f1b5483c897f022e258433390c11429045e83c897f0d9e1ae40c2887504ae045c4b38809006e25d42c9849d02ba40fa08bd07912fe061450a8183008e0b3c1aa817912ee076c12b86cf1282164c2cb897312e213245b0806312f225ec33e81170cbe46fc3014185830a1424312418582f225dc0c2801912ce060c4b0897b0de2011a0c2c97d0df623444bf41838a5e00444b4417f8b0e031a0bcc17912f228542c98973030625b44be817f12e213244b584a707d63d044b78ab712f620b450a41839b1a28520bfc597142905e64be86fb0c5e25fa024c04912e21c044ba858320a105ce2a78722809328544be859312e6132455b897b19720cac38189690696012403488f512c214344b2416d865e134a0b1cca5108902fe08c80be80bb041402e416184c2313a003c67f000d05761738158829f13640a7414b8b26157a0a4c0550fd104d62c3854d038104ce8b49377010504b61a4905a82572ac45d541278a2a)) (q (ReplayFast.packedGroup 6 0xffc29584c309ae02a40b1823d008e01fc4a18b9f132102a6059915d0169000e01f86d3001a40041a590530d72000c0b28169031202a47c18199161e14ac08c81c683331b4c35c86b5099e06cc8c8846511320482054c18920a64004369834b02d20cac02f8199161e130c35a84d7244e011c374836100fe2e7c05441d1954e17f20ccc0f901221ae400e93430166199c15e8c0d26c202920c4c63520a640043698169031207441c486b90332199415e828103ba00bc7b4811903a637942e690d88333414c80086d302d206240e883890d7207740e985cd0331077658784d71faa169c37441d1a0a640041c486d30d7218d42fc85ef03a2074e26d8ad88313414c800834b0da605a435c805f03123e0c0e9900106961b4c82986350bf207745ca81d1961e489c0e841dd8da617bc80090531ba20d2c35c8e151a82078a0e9c6b91fe1074609081c50dd1071e0e38b0e8313017c0c4813909b604640e3d1bb1959062602f852b0d6a135c2678fd5036604840c486e8836717e49624189913204143e84169a06e01ec041808101fa007458784d71faa04844a286e882cb059400690672506000c800834b0656414c35c80470dd205a41c4805f039a0bcc3d38763067e070c9008489020a0fcc8324169a0020d2c0239053001a000c374803f20ce4a0c369832b0d720624427803107ee481c16582ef0f4e1d8c0e3809902d206cc1c741c7a0a61ba409081c3038a0e3c0ab810728e9071647e8bb10401070e445846f068906ce07c8363109e09a46d341898c0a213a054ca4103fe271a001c00301523fbc81b8cd91c86390420c8120815340dc66c8e431c7e104409040038152000c0978120800745a403d90c5218638e400181b304be389a054c0a902cb020c04080d1277502a60908e3d19b2105c721403fa0a6003c51a89c503fe219401f84bf0fea062201fd053138a28d40ff80a910ca003c0b2812f218600fa0b2d053138a02a451a81ff10ca40dc0078e4319b2104471f40a9946a414c80089c503fe00344a8834b008e003c0918a210152074c0e381c503a21e140ee8dcf02ca070c75d41dd9fa232946578163175e263a0e9c4010fea405a0e2d001001a003c4a8834b008e048c51080a924ea28d482989c503fe071c8ab81c4838f414c007886503350716800800f12a20d2c0238123144202a482981c7038a1e140e8c12f159236f429b8218838f40044a8834b008e048c0e18a20838b0f2465f41c3a4ea3f548d88709096d04d668185ed119102a681b807b010612fc86184fb01fa2f6c556403f9c82390c2098e3c807b40dc27f400d807e00f482990010526337c369813511a20e3c20e80a9001904d68b88133026a12dc31783d7040a06d682680c0809b07c402640a581820482026c4b70242028400a8d311e52105c799403d807a00fc52c8597112100fe800834b0656414c01f8509009a16348c8404d8cce198c02389c5131e28cc4238a36807f003c01e90010696414c51a862f008e271450980e9146500f682986b90bfe00fc31a85670cca1f5401e86ff0cf6071a01fc03f0326414c0da403f8bfe18d402684cb007e1ae482985ff0da63b1409981c2809b071482985ff0c6a45c435884db09ae132c02680a5033e362c82f81330386085c652801f27ba4a8a0e3c2170385029682985ff16e2013431a84cb09ae136c052803f8b2a00fa052caf900f6070a01fc5870cea46445f084bb014a00fa026c5ff0c6a132c3589053115e19743d6804d0102070a026c5ff0c6a01342fe90370385013602681c2838b17fc31a905322e2159c33d82170cca00f449681c3896e070c0ff862c838704842ff819b20ce0a9a0daca39138a05b44c741b39c82000c71f8a8f1c790666455800c832740041a580468313389415341839c5e38dc2098e348303118425b41718a62488a097ca430b72105c2088f56821b100420180330435039e657838a81b3048c4e140d78ee20ff2056c733040901be326868a80db1e4c0fc81a30a8620143e48e8f01ad017e06c842f045608947134057948a00de38189ee80170c1402b8347006e165c0054057a0aa0bf41828037002232e40e690c50306048402f82c303c2052402b405f860a00dc45686cf027e00448008b990b664314090859303061afc65c81e7039a06d429685a3180207a417c84d50c6a0b7440c845715fe4f3450d80ad025e0004763805f1cba3aac7738e8d1aba3dbc7cd8e511d7e207c0c0810d00de01b40d9828f01ce1f6418d847b083504be0088703032502b60c489f2806f0c140e286eb006d019e14f8808806f073c0e2830500ce00443178205033206d40e18037015a154c09785250a260b0c44e8149043d04be1828067002207140568553025e166c31782b311a22f442cf83d7279a0fe42ea412f815a00dc0e7830500ce00440da81c3000206643178205034e04bc68c8221044a3b547718abf0a0e2184139412f802208e40e340ad806e070c0e281cf060a019c0cc8011038e152c09781a7047206d40008d190442089476a80ad1dc504be9848171096e19140974037806e071a0e1c1cf0022071c3808192836b125c1824199a18a0bea0c9c97d139e0ccc4fc406780ce18d204ac09504464cf204ac5450001019e18281cf10ca071c0088067099612dc04a85f920ce2c047e6893b0c8a15ac0c9811f0442) (q (ReplayFast.packedGroup 6 0x7fc5b781c2801f40041a5800700060cac829800f01430dac02381211432273451482cd077614c4986400fa002001c024800320a6003c24d90c30142048405883eb076a4f74027892b042e07fc4a78e3f1a7a373426a880102ce0e2476e40b1a186126c00380490006414c09083eb009e07fc0978c9304310286861849b000e0124001905301f61e1405a801f042e04841f5812f03fe013e4e08f411385003e00380490006414c007807b014a01ec9ee924f042e03e426a81a2801f400400380490006414c007902f206e4f7410b812107d6066c26a81f90dd20e242f892470b4d003e09080c10eda45a41c7400d8432036c7574007a0020d2c02386b9001a1614801804f001a003c800834b0162001c06884b3010600540668120800f003480080b10142013c0079053000614042c2813f00920d2c19580b3002a37548fa8dfb059a3ddc00340b3816600342c284ff001a161435c8cd0816702c4006800f20a6400400185010b0a04fc02485bf071206843b681a311660a9440440b1814200342c280030a02405405885bf092a46fc0d092511e0902c680080030a020284027800d0b0a01241a5832b0d7212cc7128fe501ae1b4490382cb22ca048400a82ed0f4e1ff40038dfb02e2289a003c2ed0f4a207409080071212236451540a1801a013c33a86350da23ae461b850a813f1bc403f404f9b1a0032007d001069636340f8400d809e003c006804900061404800834b20a6186c04f80a1016202cc71b91f506d614841f581ff1e62043478540b383aa4f24727822b043a33a47538e42816318bc00a8e371e3a4f24157826681430034007804f013e000c28090010c360d2c8b480a10c5e446c53e8121002a34cc71b8f33019a099c20a868d028a494479640a1809e000c2809001001a186c007809f22d201241a59053195e048488d8a7d080603340cd81d504424f24674409f80061404800834b20ca07c43178401014202e453e809e8143000c2809001069641940f8862f0802414c65290c50092052430d812120e233a405e8d74809f235401fc0030a024f3a007d00106961ae42c687130996003c94788d501620e2462b8cad040d003e26590010d721c4c284804906960cac00a807f059e003c4ca89091331003e03f800f14a605ec52a400f859e358c2e288da801b40042c4803d0ad2000c280834b09fe0f3c58981f12322048400a8181237e0332001c0490326003c001800d0c5e295438092c6801b414c80080030da2003c317800d06960cac01f804f014202cc29091f5059a03b406c815d077e05840bc40d9801a000c00780b30da218bc8299001069600fc02780a1065647d416681d9162d02ce0ec80b3206e43148618183024102ce0068003001e013c80086d103b200fc829862f0142371c66b8ce92632338405988bf040902ce800803f009e0764195936d0efe08cc30a868f19d502860ec832b035a133c6e3936b126247ac46483b520c212dc02a85e9161e34c441086150f0634d43488232809f00fc0ec90530da2371c3178a0d009e133c0d6936b126247ac46484b700aa0284698404fa0020cac506834b009d00fe317900106960cac829803f141a273c0748a1d26d6013e1338a2d1722061a01fc1210da218bc80090530d7200fc26781d91b8e0cac9b5893120c20ed458785e907f6407441082cb24f500fe800834b0656414c0ec803f0bd220843d482f3254a2dba01fc62f08160efc20b8e5d13861a84515865f007e013c0bc403f8ba607640f8898d1e62083c30a8bb6801f40041959053001e064c01f81d9138a0b3417680e90f4a284c40e85e9076a0efc6de8a2081533cc479584071e6500fe001862f146500be02381d927ed000e00690010696414c35c803f0da6000c059802f218a00e4498836b0a4247d40ff82a7025e1224900860520ca06ec35140398bf218d2017c6d3005e00e405480f9057a09dc31a80d9073e335206ccaa7232102a606c802f0072414c1c780f70272069400e80a9016a09c486040d9871e00bc01c80f70c6a19945fd81d1018d00e6800802f0696414c01c836b2792011c5b7816d04cd00e6498936b11ad00be369900106960cac829802f055200e4079816306d64f240238119046a047403f8b570f4a1e04133823102da0364374411d86c60d7c08e859b02ad03ce0179053007203cc31a900122d21b4c1a590530d72446c09c803109b604d41ff85210d6e17ac2f686f50182041c0a34039805e400415e82bf20a60a4c669402f805e2ddc31a402f8da640041a59053007208d4017816302334f2402381d502321e9498d8b6e82331e449ea8266805f414c09c86b920a640041a586d3016600e40178de502320d82035c5cd0c6900be0798139005e007401884db026a093412980812792148406d879307fe1adc0fc85cd082210246fd8ca916d900e6800834b0656414c01c8de506c603cc03f81390da604d49e4852100d6011a09ac4db0062007409a893080731b4c800834b0656058c9e48baf0a42011c03581d500fe053c35a852b109e0084040826719860abc01c414f8da61ae41b2814f10e61adc26b8fd480d707545d782cf04ce0abc0768dc500d600e448a4163899e24c4833852a8167414c4324003807e1b4c006900106960cac82980031fa2329c10b8ca5043232bc00f802f00660d7c06780db0272) (ReplayFast.packedGroup 6 0x1aec2fb83050dea1bfc2c18368811b07341828047011a1e8c070408d811a028635d86651a2e291c40680691b1a3a2c05b91ff145d02360e68c6513f626746c6808d0b0e067c050809902f9028663289fb033e1e3c13282a9071d023650f899d0f1e1d8463289fb12be023c474816b0552062c1c74069a752294403480a70142295c32e86bb060a363437a808f16aa160c03b4069814e257c051807f0142295c32e86bb060a011c03a80691a2e28bc0468a46814f028452b80a714c1028e0508a5714c2028c053c7ad2651028e0508a5714c20c1401386bb0cba1bd4051808f16aa01dc2c19328814729840508a571b1a4ca2050c819060a011c05089d1059a296c02480752671028663289fb060a011c043931d02a2296c03f82cf267225fa045c1d912fd02162c9859b1891013e37d89b70d2a2a12026c46b02f900f698d897c807300e45fa804d00161af433086f5007a00e436c8009009d00f600d803c80fb03340cd821d04421e4c4fa81f88073152c8008039001600241a6404d80120134035c54b0072002ca04404d809a165c6dd80090db201342b0804f80160d3c216404d8b2e364c25b80091b26166c9e6800b0b2e03141a78435016e3e92022ce830ede0d8a01ec02b26ce013201ac897205a10543a24009801200d431d4009807a19947868009026e0b240224009801224fc5fd804f09ea031a027c03d0cca011601a9378807b00246404035806a1994022854b0012133c49f808b0be63c341914035a0a201142a58009007a1b8426786bd0de616242c5857d127e0e9c0278775006a13f4464404f8bba1a1400f81c8806b1b8430880a2801300d40228bf5009e19943ea804f006a1acc33285fd0c723d74040854900120b8c16f8c7102b601ac15e82bf1742334c30a8dbb014d01ae064839280a70bb44db404f8c7600d4022c54b126100d6171805301220b24027804505c20b8c0298091006a0e8403e8bf480a747ac3708053099e011417082e3010a00d41d0852b062a01ac82d863a810b01ac029936b118501ae17082df007a19942fc8ec280a71af427a80450a9600240be82e105c60b7c01e815500a61bd417082d71ce5014e7618667030213cc042404580120b8c17082df007a47ac035805500a613f402286f30a9606040be84f302aa021621a8a99152501ae267914e808b133c27c86f309fa24c2004d1eb0012069c8b88bf4801304b431d80451b260b8c16f86b3007a199462f82c90bfa14ec035838920da0022035c66518be1af41c581031fe101168f580450cca317c84b885a808b47ac022804f825a18ea026c6f303ea3c32022d309063100f63309269009a198401e86b3099e01148a78ff50ca60084434404d808a00f403e86b31eba18ea022c6610faa00f417082e30cc201147868035009a0e8403e86b3171a194c32a820323d613cc03581a70242063c027407d8dc2133c2a5884b20b501ae0228203025a3182027c66100d6013c043850704961bac463863080d712346cf404f80f635bc7fc404d807a0b841718661008a3c3401a8655099e31c418093ab05be17ec17182e11e1a00d4359851316f231dc37086f8808b00f4359800b009a4d9c022404d807a0b8402683010a961b844358638809b00f417082e300160b240fa403f85da011a01ec93f09ee01aa007c297009100363538b44801320e413f4007a0a60024444800d00121874003800f096e18bc01c83d70149002600480030a0200343179001218a001c01c83d7001e12dc1a586a3007900260048133001a40048298003007218bc003804906960282004c0030a02414c09f90010072012400780030a02003400483890c3600fc317800707ae0eb425b834b20a60dec02681210c8a028412b8aab108606a40af8adb022500fe0068007001e12dc317803907ae000c280861b20a601ec027813d007d013e01c800f00061404006807b000e12dc31783d7006200f201fc1210c8a0cd45558737054e0c2c027400d8072003c0038049000614048009053007e186c25b807d017219144e4800d149501f6829900100060124003800f0072140430d807d0e02283425b864514b2003628081ff07d63d940068fc480fb414c4e680070072000c8298701141a2e6c5cb807d098100fe800834b008e414c0018049000e003c01c80b1007e414c800834b00060124003800f00724fbc04240b1a0a640041a580030092001c0078039119a02160238a4b149200fe28091b510421ea42c7850e807b08148df80c0801b1ae430e800c8073003c01c857d007d00e60018501001e13e426893ce801f40040078583007a000c280905314d6012401c838923220214317929710ca3e0c0d14085a0a6400401c8293010a18d201cc00f0b06001c2df82110976155400785830b7e084400384bb019e000c280905314d600f406b85f1009202c43178219034600e456440b1801e160c10880070d724004001850120a629ac01e81730696035c2f8804909f207c426883af034621940a5861f2819003e003815300061404829813f000e012400190010696414c007862f01430f5c0238121014202cc05889c2816714c47318e5d139502c650880e9144d02860238dfb23ea076438b80e91421003e800834b000e012400185010656414c0078115202a100c08687f5080238940688021016a02840238121054e)))) (q (q (ReplayFast.packedGroup 6 0x30e37180a30c7102ee35d8bf9008502e62c986e3017206142cd8556817317e46384019970e002c00c8e58816f1bac41740b3808e18fc54a40b1a0ca2e5427040a381461b7c3448d430176198c2e580b3010e02c442a87a10186432c0e685fd076a02e42b380b70fee031437d8b25163903160ea9078818702e405d86630d761bfc54a40bb816602c442a87a1010e02ec02181cd2196137a05dc0b3010e02c442a87a10086073486580b70fee1bec5e18bc52796283205cc0b701660bac05888550f42021c05d8043039a02e205dc0b70dc602ec6c68c488177363437180bb016e2fda05dc6630b9602ec0e685fd07a60ed415d80b3016221543fb808704c6172c35d84e92062130c4588b64817702dc05982eb010e02c442a87a10173432c17986fb052902de05985cb018602c442a87a1039a021c865807e816b431481b85fc8167073c94040b18df6021c05885411cb102c604385970d2a350c37240a7810e0c5c1f440a38c2e4ffa050d2351aa50236091835905e101c60058669008e01c4197855880c31bac399404b8262202201bc0370016012c0308b668097001c2cb8037147e18bc0258a4112e6271c4328191039500f63758b7c806f29143818037014600f4511800b0092075c50183bf0bd220843d480471126264498d81ab138d00f605185df001600dc01e804903e2075c50186b917be2d1c58682c3011a0efc46c8f15014220841eb87a9158e163c5d98b89010e219a01ec0a3006e280c0058b6b123231445f68b27077e4d7441087a9035600f45d240a3948a012401b800b008e288c4f780a3010e0cbc4e340a394060efc0ec85e9103e1ff4003852d0c521c044338a3d12a601fc2c3919119662f82050c3dd1505023e2a78006806f291401b80070a9e023a04fc6eb000d006637e88550f420062031c063029a0cda047c7011479012e5d08349009502365618a9f161900fe3b6803e81170edc219408997a60fc412e8f12807f45a41c94019808e2bac01f4001803201d436b86db01ce00042c986cf0db61b5c044933b0115014e387805281170ecc09540898d9e164c36d86d7011625f45958088811707fc04540898e0204aa00cc6d70d9e18cc04686cf003202346c6838b0dae1b6c1c6819f0206039c279826b2276022404780998b5e031a047c1030dae1aac03a800b058a446c832829f056e10dc2028d4322ae16cc59d408d8d9e00e437e80750dae1b6c073808d165600040ff8ba8811b1b5c367808b94b61bf457240778d9e00e203ac00b00ea01c600584bd0d9e0cac043800b0092011c197887d085901a6005834c80c72e845dc86db2522054416f89290e7a15541b34039a7ca00660348305011a006401c8593016e018c4ce808f00e20da44408077019e034405d80f9086e007c7268e33049e0964723407180720064031808f00d2164c05b8a47143e257c52f8a6100e21a6c09084a708921f948238fd70282050c81f807e80e3298435e8063133a01a400c8593016e291c01c895f143e297c03883b523821f94415931111c2028c11b407194c200e400c8063011e01a42c980b7148e287c2a48a3b0992048425384490e321f92031c0690032164c05b8a1f14be018c0388a570b8a298409083bd0fce2a92038c583018d018e2c98a470032287c01c895f011a01a452f8305008e28bc1b4806314ae01d4332810b00fe02843d187f91f5a0bbc5ee89d105960ed470d92910bfa230497990871af9018e5178039060a006450f895f00d2297c023808b260100e62c9803914c2006450f808d00d2297c1828047148e018c51780710132296c4608121133a01241dd84a7055e075478a8fdd1e5102662638ab680e3291c0318a2f00d2006405b8a6118ca27ec0cf8587143e297c1da8121280e05dc9fd87e480c701a400c80b714c231944fd819f0b0e287c03883b50242501c3f29047284e018a038c039003202340348c6513f60f0c0d785fd291a067c2c386ad0d6a30dc038801f02ee093c1af857280e3067c5f09293071d018e0348019016e158c523403980d2297c52b8c6513f6067c2c38019143e2f840bb80990282018c01c8a2f0b26291c05b8070807331944fd8587033e05dc0a08be10132006450f8039014e28ec2c9806914be287c52380b70992112c9328fd680e30f0493b93de80c731944fd8587033e05dc0a08be1013201a452f8a570b8a006450f8305008e267419d835b00fe4cb409480b70a5a246c5a58af100e1006663289fb00d2297c182804700c61e644ce8d8d14ae006404f40638b0a0234182804700c6363452b80b30162400a059c06914be363452b8063060a011c4ce833b01c21e9440e80f48163022c64f406392be01a452f8305008e0da40118a57016201fc0318d93133902c60348a5f060a0da40118a570b8a47ac51d81210d7a1614801833b14c2178c40b88230c0e028e6c88a5a811b31944fd8305016202cc04686670f323a2c1b4408d839a0c14023808d10421ea4051808d10421ea40598c6513f602c40e68305008e02d41b48e8b04de09d494889d10dce4a9205ac08d102e411c50f80b118ca27ec0348a5f0b0e067c5f08177265a09e40a08a470faa4f7c517408d811a295c0e680691d56297a059c06914be023452b81cd060a011c94e80e08163023418281f0814f0ef450740a380fe01d4865408d811a) (ReplayFast.packedGroup 6 0x4842a7800d00ea13540304027801a164c2a686cf0a9e02c409080270076017e03a806080770f5c02a83710b0a199c1904027801a048403a85f900c1006e2a686cf01350036006858501290036013854d001a006c07c81070206034402f9251202a0ff4018832d00ea164c0ab86eb0075017e01381210016003400d80750a9a153c07c810701fe01841eb93dd205e18bc0bf829d0276010603a812100c21bac72d811f00824eb405e8382804f003400d80f9020e040c07f82bf01a2032c03388e30b2e009c94b9251015d009e09085bf0b061d34060902f248e0c0a00dc00d00ce006c00382c6803700342d58599024215342a78027003600b470c83fd012a0f6403a84bb00c1009e03380dc801b1b3c006827b0c96003405b805f09ba1ec406880cf14d2009c02f800d04f6165c06780d12002002c003834d0172389409292f305fe041406f85930d9e0564404806f013601241d281a312a102e605c80bb8d9e20243068617013632c205cc59305c206e440c91d4804f017c3d880cf11c600340138597015e048494b80c080bf16cc02f800d0b62042202fc00d016e01442c98081001a02dc05c81210eda165c08a903721864f1c00e8157155a153c00986650cc2017a05cc66701dd02864ac895d156e253203cc1c500bf256c4ab894f24162532006c00d0de616142c3858304fa248c05080b9000e4bcc00580790092017c07182668173166431783d7184e02be0da8120814316ac006c095001a01ec2a785970b6202841eb93dd0c5e28c437581168143048403a8061252e0196375861d022d010e5698634801b1ec42cc8043019e16ec006817f0c69010e60d8fbf01b9003e097879303f2240c7f18409038100363d88599000e165c2c9807b017246ac3c28de101f6037409084bb015e13fc2dd800700164a5c006813f014e010c007806500920e041238792801b001c94b9001001600341a64065814248d405e8cda801b003403240b9a34216fa013c027024102de379828280db068c036805f12a2048c03c402780d2164c3678597016e386c09288091faa009a05bc0690b2e1b3c13d864b019e02dc2eb809b101219f430b85e7065102de81b85970b3209ec92892f300fa0122034d001000e01a201cc0390175009e01c8026816700e41a840b18072079a056c0392589028e01c8214813f00e4266409b8072228204cc0391fb1025601c9002812700e45ad408b8072184a044c03923d1021601c91ca80ef00e496d4063807243fa02ec039074d016e01c81be80af00e435b405380721c4a028c0390de9013e01c86e110961ada022c57f0027004c02b4037877e0482014c02916f9004e0098037147a1c0452240398d7200060008038808709b47f486dc807b3c7c0ae8e2c8077146465e894c805301dc000c0010ac1009e16f86210d11006600386cf007a1db404f805d000e009c2d986cf003200ec432889f085600a201dcbb91742190c069868a805301243228071012a3dfa013c6cf0df2009c56f8446804f001c02d80070b661b3c03a8809100643ec014842b021e1bac014868701fa1b3c00386b90032002c3178615040a1ccc1eb90430a96009a014c6cf000e1ae4005802b003600a470288a705d218bc90186150eda02b2013c5b3276e154c2bc8c7120c2055200cc8190031008e5e9808915ce376a00cc63526ce18e405b8006802700e4000c0191076031c82e801303d605fc04280230002009c1c782bf04d60112000ca8d0002008c41d86db1742028c0628cd4804f2a346a1883b0032031c82e80530025008e00c883b01324172000c0191076031c82e801302fe3634371800b26ce196c01381a10a76008c67b834f0001009e00c883b20ba4d9c32d86e300163bd2011c83b26ce417400c865b004e17346c686650d7602140118c2b007644d448b82a30aaa065a01dc00b0115008e2188f810075006641d800b0032132c5798043009e165c0438023167a0142027c83b0032132c57980430b2e008c02740518dc6026a027c00b0171010e005883b0032132c027833d00c6030c6a186691cb221543d090a90df626dc4be870f26d2010a027caf3107600642658023001641940318af31076006433180cd0d7602140f381ef07a601448aa8585009e17bc058404f810a242a021cb1d0a2a29ea00cc0190b2e350c41d8063009e010c029c1cd1016014a027c83b0032010c0e6800b010e2ee45d085970146024c0598d431ee6433402740b380c600642cb8085019a20ec35d80430126079c45b800b0191024e41d80190b2e028c5dc806300860334042800b0166335408080928167160c2cb8ba10016034c1529065172a1a5c35a93211689006600c80631076010c0e680b30a66035a00cc0631076010c00581cd019a1aec059801900162e540ca852d1a86133c0df8c3b09f502ce41d804300c6073404383e5016502c60058b950161035e59e80b28163079c0588b2280c703345be883b0d76018c291404f856a013a066c6d7194103268328d88818b0a7c1c740538016396442a86fb0f42014a05dc00b076e10ea042c797010a164c565405380a626da05cd33b0dfa1bec16a8a910662049c50640b380161a5405940858d7602ec04285f7264902162c980b90016031405c86e3010a02ec0e6859300161bf416a8a250c8e0bcc34c8dfc818b1bf416a8f551449)) (q (ReplayFast.packedGroup 6 0x34001802913be003c51286cf000e14b409187ab18a61e9c3fe84eb098a004c00e890f11f10066000838d033e006401188d10996142401589df1492264c00786f1149900ae000838d0032142426588d100461c04007807f14ba266c3788a54801f002c02340038002001c001800f09ea0142001c001005600040038075001e1bac0478003252e18d40048fc9096d009e00082130c5e4e3200ac6671e1a30ac055401180e225f2007c007011e1bac00784b70b122c4c53e8fff0721003e0188019000601d400386eb0056003c0048655237d003e0188027000e454c00183db000e13d4317808f002201d4375802b076a003c589805303e2005401680411a5100b6557802d12fa188c037401583e201d400a400f800e13d4317808f002201d437584f12336003c3228f23005e0122018c0070dd60e32013c0070dd6023c06880cf019608bc0b7838c802b00547914009804e0022015c0070dd600fa013c0271aba00d47cc4027807a00c46af402580863942010c667008a11ca00fc1cd0119000e000806b000600042a5862f00b206b400f8549202e12dc42780a4803f00042a580030c5e15b426783d5079a17b423a802b1e6e013c70540099f3a358401c8fa08007002c000854b000601342c18937009a000482d84cf0a96007c00486f3004e162401084f70c69008637086b305be013c3408092803f01342c180010a96000c00486e1010e007c16582df17e600840128046803f007c000854b0dc2133c02b80330bba022c404403380ba405a00fc0010a96133c00f8033119101368288000802f419400b404399ba00e47294041806a3c8201ec407024100e62058120806b103c0904031882a0482016c4ab0241004e2ce8012804f15f4009402580e20822011c00d0e71000e28080028043002c011870515362aa40108aba8047002c02380e5154200860ed90cb0f4a20c4078401d8b36004a00dc4a50241005e33183cb0139003e99081f4801b003c0908017004a007402f800f0a9a46fc01080332532006c00e800d0dd618bc30e81f3022d006e00e8025002e003c090854d00ea018400d802d237d006e033859901ba03e400e8025001e16cc00b81210a9a01848df8031004e05d4007854f0016009400e80170242018494c801b001a1bac31781f1007100762cc8e19003a019ca33401d801e01ec012801b0b5616cc2a7800d00161bac8628035003a01d404180810046033c00f8073049e0e7c01cc015007900d6007854d0229007600786eb0092003c03d80250b66005c090854f001a002c0388081045a00749e4802702e9009600d800f0a9e0f5c2d593628037005c006801b019e009401a818d0072403462a85e4807301dc01ac0250036003c2a780170b5616cc2cc81210a9a00342c98055006a40142368715202a017a01ac0cf02421b3c32f8c4502b200d480a843b007200840438ff900c100d600581210d9e04442378339008200841fe80150069009600d80cf001e153c00b88dd004a198c0214041816235da012c025001e005c090854d2786401480a807b00bd009600785ab0b66013404c401b801e153c00b88dd0b66166406e8de9001e153c00b88dd0b32037400d800f0dd616ac2cc801702421534006800b03e20104012929924a2141423780f900c900960f88075004901062c9903701020444010809f0875006e3318055001e34242a7800b002e15342c986cf0c5e17e42f6801b016a028c0204055801e005c090800d115218bc38a929900bd009600a811e802f16c4007c069001e165c1ed9001001e165c3678017023604ec04d80bf003a17b40424017801a001c161800f0b2e40dc00b85a30092018c02d80250b0a16b49c888d700161b8c084805500fa01b202dc809001e16bc02d861700a31794028406f96622bec4338b0480b740044048ded0b6a01240079037002e016a031c049101240040079037002e161c01285b51bda067402a805b80fa048202ac8091006185c02a4025809220240078597206e005c003800d0b261b3c00585bf0f1a3f9c09080470a4a186400a81d50c5e17b44c781a3054a17d4979865919a9003e2cb800f209a4a5c007c049001a001c1618025002e003c09040559462082c6d2400fa002002c003834d001e029c18980bb0c6a0e7c6c1403b95f6048c58e4025804a165c08a40258eda430c01240278b26491c0be8156804b1bdc2df85830b2e1d349238587001a2fa467c8017001604844a280250d4a02a40138f2908123cba013c40d08263c9a012c593151200345f48017000e004c367862f073e17f416186b30ba20d8445b8027175e0284012402794f229bc53d8ab714ed005e00686cf00162e5483281f10bf2005c02a80a50b2e44ec5998088802f45bc0068007001607c416181210bf2419431792010a4a06c2006c00d002e009c2d68062804f202400b85ad018e005c2cb805b004e00348a4803b2002001c2c980130d9e002c9c18cad0276048431a867d0d0e12d4059923b02ae01bc0db940880df4a1c03c405b8b6a005e006800b002e01543518597237d01563178597252d005e01d800d004e001c367800b014a01542fc86a303ea016c0de806f015a16bc03180170c6901be3a685bf0b060f7a01dd0c50019009e00690c50b62153401392970c5e00342a680270b32002c35183fc804f003401380630b0a) (q (ReplayFast.packedGroup 4 0x27e4001c001000e1bac01580110002002c00a80130c5e07c4004802b0046001c296800301d6003c7914003800200540068a7d00061db41c940038002002c00a80130c5e07c4015897d18aa008c0018005043e003c56f861d004e3c8478f80391a51004e000802b0c6a25f40048015001a0064005800304ce395425b8a7d2186005c002920102920092007c00f0016000c0918ae300750026015849b0026006c00f802d0012000c5164009800200ac00780230052001c29681230d32002434e869f05960b3c38784eb17424b2c3fd866b03f62b7c414860917910026000800f0046048c00a802b00260064003852d0016368417783b5006e1e9c3fe904b2516011400e862f002e198c5f584770e2a002200ec01d18d5007e01580110002003c011802b000630c409180291782004c003852d109a36c400e8c32802b004c00a801b00610056000802f0056008c0018029001e001c29680330122025c06980d5121a241c4788021002a0b3c00f4033905e0002018c02b000600640058267000200bc01580070a5a25f403880ea805f000400684b71626117c1b98001001a012c2458f96805b01c4015897c8047008c015c7010025008e00c895c8027008c0158075002500ae000800d0032299a011c001001a1b3c00c8071002622d421640138002) (ReplayFast.packedGroup 0 0x40018a4f0e0a0012000c00d0001000e0018904800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35846 : (runProg 6 (evenMask 217) (s35846,get4 s35846 0) p35846).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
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
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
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
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  intro h12 h64 h74 h76 h79 h84 h94 h95 h100 h111 h116 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s35846 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3716,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z928,(R (R (R Z4840 u12 12) u76 76) u100 100),Z928,Z928⟩,⟨(R Z1815 u100 100),(R (R Z5660 u100 100) u120 120),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2629,(R Z7049 u74 74),Z2629,Z2629⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R (R Z4000 u12 12) u76 76),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R Z1127 u94 94),(R Z4979 u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1990 7),(R Z5840 u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2864,Z7217,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z367 71),(R Z4508 u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1346,(R Z5219 u120 120),Z1346,Z1346⟩,⟨Z2189,Z6764,Z2189,Z2189⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7490,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4768 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1614,Z5424,Z1614,Z1614⟩,⟨(R u126 Z2384 126),(R Z6886 u74 74),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3512,Z7693,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3783,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z973,(R (R Z4859 u12 12) u76 76),Z973,Z973⟩,⟨Z1871,(R (R Z5690 u100 100) u120 120),Z1871,Z1871⟩,⟨Z2652,(R Z7075 u74 74),Z2652,Z2652⟩⟩,⟨⟨Z270,(R (R Z4034 u12 12) u76 76),Z270,Z270⟩,⟨(R u71 Z1167 71),(R Z5066 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2036,(R Z6138 u74 74),Z2036,Z2036⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7283,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z436 u74 74),Z4660,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R Z1388 u95 95),Z5277,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u111 Z2228 111),Z6789,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3355,Z7524,Z3355,Z3355⟩⟩,⟨⟨Z804,(R (R Z4785 u12 12) u76 76),Z804,Z804⟩,⟨(R u65 Z1689 65),(R Z5478 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u111 (R Z2449 u79 79) 111),Z6918,(R u111 (R Z2449 u79 79) 111),(R u111 (R Z2449 u79 79) 111)⟩,⟨Z3564,Z7749,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3828,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1053,(R (R Z4878 u12 12) u76 76),Z1053,Z1053⟩,⟨Z1928,Z5736,Z1928,Z1928⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7102 u74 74),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4136 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1229 u84 84),(R (R Z5115 u84 84) u100 100),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2082 u100 100) u120 120),Z6716,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨Z3018,Z7357,Z3018,Z3018⟩⟩,⟨⟨Z599,(R (R (R Z4733 u12 12) u76 76) u84 84),Z599,Z599⟩,⟨(R Z1415 u12 12),(R Z5337 u120 120),(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨Z2259,Z6813,Z2259,Z2259⟩,⟨Z3413,Z7582,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4802 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1729,(R Z5539 u120 120),Z1729,Z1729⟩,⟨Z2507,Z6941,Z2507,Z2507⟩,⟨Z3620,Z7804,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3875,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z4901 u12 12) u76 76) u120 120),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1962,(R Z5793 u120 120),Z1962,Z1962⟩,⟨(R u126 Z2807 126),(R Z7147 u74 74),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4304 u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1276 121),(R Z5150 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2131,(R Z6740 u74 74),Z2131,Z2131⟩,⟨(R u121 Z3060 121),Z7427,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z653,(R (R (R Z4751 u12 12) u76 76) u84 84),Z653,Z653⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),Z5383,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z6843,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3454,Z7614,Z3454,Z3454⟩⟩,⟨⟨Z895,(R (R Z4820 u12 12) u76 76),Z895,Z895⟩,⟨(R Z1764 u100 100),Z5613,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6988,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3733,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z943,(R (R (R Z4844 u12 12) u76 76) u100 100),Z943,Z943⟩,⟨Z1820,(R (R Z5669 u100 100) u120 120),Z1820,Z1820⟩,⟨(R Z2635 u52 52),(R Z7058 u74 74),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4008 u12 12) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1135 7),Z5012,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2010 71),(R Z5847 u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u127 Z2869 127),Z7243,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z386,Z4548,Z386,Z386⟩,⟨Z1355,Z5237,Z1355,Z1355⟩,⟨(R Z2210 u47 47),Z6769,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3318,Z7496,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4772 u12 12) u76 76) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1649,Z5435,Z1649,Z1649⟩,⟨(R u126 Z2391 126),(R Z6890 u74 74),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3521,Z7708,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3789,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z981,(R (R Z4863 u12 12) u76 76),Z981,Z981⟩,⟨Z1894,(R (R Z5699 u100 100) u120 120),Z1894,Z1894⟩,⟨Z2658,(R Z7083 u74 74),Z2658,Z2658⟩⟩,⟨⟨Z288,(R (R Z4042 u12 12) u76 76),Z288,Z288⟩,⟨Z1182,(R Z5075 u84 84),Z1182,Z1182⟩,⟨Z2044,Z6374,Z2044,Z2044⟩,⟨(R u121 Z2953 121),Z7297,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z464 u12 12),Z4668,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R Z1393 u95 95),Z5290,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u111 Z2234 111),Z6796,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨Z3373,Z7541,Z3373,Z3373⟩⟩,⟨⟨(R Z808 u79 79),(R (R Z4789 u12 12) u76 76),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨(R u65 Z1698 65),(R Z5491 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u64 Z2474 64),(R Z6923 u95 95),(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3570,Z7759,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3835,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1064,(R (R Z4883 u12 12) u76 76),Z1064,Z1064⟩,⟨(R (R Z1948 u46 46) u54 54),Z5754,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2748,(R Z7114 u74 74),Z2748,Z2748⟩⟩,⟨⟨(R u7 Z317 7),(R Z4160 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5127 u84 84) u100 100),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u57 Z2095 57),Z6723,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3032 57),Z7378,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z621,(R (R Z4738 u12 12) u76 76),Z621,Z621⟩,⟨Z1427,Z5348,Z1427,Z1427⟩,⟨Z2269,Z6822,Z2269,Z2269⟩,⟨Z3422,Z7589,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4806 u12 12) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1743,(R Z5578 u120 120),Z1743,Z1743⟩,⟨(R u57 Z2522 57),Z6955,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3642⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3939,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1105,(R Z4915 u84 84),Z1105,Z1105⟩,⟨Z1968,Z5800,Z1968,Z1968⟩,⟨(R Z2821 u120 120),(R Z7158 u74 74),(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4358 u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1282,(R Z5163 u84 84),Z1282,Z1282⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6744 u74 74),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3107,Z7446,Z3107,Z3107⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z4755 u12 12) u76 76) u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1554,Z5392,Z1554,Z1554⟩,⟨(R u111 Z2323 111),(R Z6852 u95 95),(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨Z3471,Z7633,Z3471,Z3471⟩⟩,⟨⟨Z908,(R (R (R Z4826 u12 12) u76 76) u100 100),Z908,Z908⟩,⟨Z1771,Z5623,Z1771,Z1771⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6996,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3739,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z961,(R (R Z4849 u12 12) u76 76),Z961,Z961⟩,⟨Z1827,(R Z5675 u100 100),Z1827,Z1827⟩,⟨(R u116 Z2643 116),(R Z7063 u74 74),(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4016 u12 12) u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5039 u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u111 (R u71 Z2018 71) 111),(R Z5869 u120 120),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨Z2888,Z7252,Z2888,Z2888⟩⟩,⟨⟨(R u1 Z398 1),(R Z4610 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1363,(R Z5249 u100 100),Z1363,Z1363⟩,⟨Z2219,Z6775,Z2219,Z2219⟩,⟨Z3323,Z7508,Z3323,Z3323⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4776 u12 12) u76 76),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R Z1657 u95 95) u128 128),(R Z5447 u100 100),(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩,⟨(R u111 Z2428 111),(R Z6894 u74 74),(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3531,Z7723,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3806,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z992 u52 52),(R (R Z4869 u12 12) u76 76),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z1909,(R Z5714 u120 120),Z1909,Z1909⟩,⟨(R (R u116 (R Z2713 u100 100) 116) u120 120),(R Z7088 u74 74),(R (R u116 (R Z2713 u100 100) 116) u120 120),(R (R u116 (R Z2713 u100 100) 116) u120 120)⟩⟩,⟨⟨Z293,Z4088,Z293,Z293⟩,⟨Z1197,(R (R Z5085 u84 84) u120 120),Z1197,Z1197⟩,⟨Z2055,Z6542,Z2055,Z2055⟩,⟨(R u121 Z2961 121),Z7302,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4699 u120 120),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1398,(R Z5300 u120 120),Z1398,Z1398⟩,⟨Z2244,Z6801,Z2244,Z2244⟩,⟨Z3380,Z7548,Z3380,Z3380⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4793 u12 12) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1704 65),(R Z5506 u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u111 Z2485 111),Z6928,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3591,(R Z7771 u95 95),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1073,(R (R Z4887 u12 12) u76 76),Z1073,Z1073⟩,⟨Z1953,(R Z5765 u120 120),Z1953,Z1953⟩,⟨Z2764,(R Z7129 u74 74),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z322 71),(R Z4176 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1244 57),(R (R Z5132 u84 84) u100 100),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2115 121),(R Z6731 u74 74),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3046 121),Z7398,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z635,(R (R Z4742 u12 12) u76 76),Z635,Z635⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5354 u100 100),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2289 u100 100),Z6831,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3428,Z7593,Z3428,Z3428⟩⟩,⟨⟨Z869,(R (R Z4811 u12 12) u76 76),Z869,Z869⟩,⟨Z1756,(R Z5591 u100 100),Z1756,Z1756⟩,⟨(R u121 Z2542 121),Z6972,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3649⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z3978 u12 12) u76 76) u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1112,Z4927,Z1112,Z1112⟩,⟨Z1973,(R Z5814 u120 120),Z1973,Z1973⟩,⟨Z2832,Z7174,Z2832,Z2832⟩⟩,⟨⟨(R u7 Z343 7),(R Z4412 u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5172 u84 84),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2164,Z6751,Z2164,Z2164⟩,⟨(R u126 Z3205 126),(R Z7456 u95 95),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z687,(R (R (R Z4759 u12 12) u76 76) u84 84),Z687,Z687⟩,⟨Z1565,Z5398,Z1565,Z1565⟩,⟨(R u111 Z2332 111),Z6863,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3495,Z7646,Z3495,Z3495⟩⟩,⟨⟨(R Z912 u84 84),(R (R Z4831 u12 12) u76 76),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1789,Z5632,Z1789,Z1789⟩,⟨Z2593,Z7012,Z2593,Z2593⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3776,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z968 u84 84),(R (R Z4854 u12 12) u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1836,(R (R Z5684 u100 100) u120 120),Z1836,Z1836⟩,⟨(R u116 Z2647 116),(R Z7070 u74 74),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z247,(R (R Z4026 u12 12) u76 76),Z247,Z247⟩,⟨(R u7 Z1149 7),(R Z5059 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u111 (R u71 Z2023 71) 111),Z6014,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R u57 Z2941 57),Z7268,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4640 u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1376,Z5266,Z1376,Z1376⟩,⟨Z2223,Z6783,Z2223,Z2223⟩,⟨Z3341,Z7516,Z3341,Z3341⟩⟩,⟨⟨(R Z784 u12 12),(R (R Z4780 u12 12) u76 76),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u1 Z1666 1),Z5462,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u127 (R u111 Z2435 111) 127),(R Z6900 u74 74),(R u127 (R u111 Z2435 111) 127),(R u127 (R u111 Z2435 111) 127)⟩,⟨Z3547,Z7741,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3823,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1044,(R (R (R Z4873 u12 12) u76 76) u120 120),Z1044,Z1044⟩,⟨Z1922,(R Z5729 u120 120),Z1922,Z1922⟩,⟨(R (R u116 (R (R Z2717 u84 84) u100 100) 116) u120 120),(R Z7096 u74 74),(R (R u116 (R (R Z2717 u84 84) u100 100) 116) u120 120),(R (R u116 (R (R Z2717 u84 84) u100 100) 116) u120 120)⟩⟩,⟨⟨Z297,Z4116,Z297,Z297⟩,⟨Z1206,(R (R Z5099 u84 84) u120 120),Z1206,Z1206⟩,⟨(R Z2078 u100 100),Z6634,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7325,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z4712 u120 120),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1405,Z5319,Z1405,Z1405⟩,⟨Z2250,Z6808,Z2250,Z2250⟩,⟨Z3386,Z7574,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4797 u12 12) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1720,(R Z5524 u100 100),Z1720,Z1720⟩,⟨Z2493,Z6936,Z2493,Z2493⟩,⟨Z3609,(R Z7787 u95 95),Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z88,Z3862,Z88,Z88⟩,⟨Z1077,(R (R (R Z4895 u12 12) u76 76) u120 120),Z1077,Z1077⟩,⟨Z1957,(R Z5783 u120 120),Z1957,Z1957⟩,⟨(R Z2770 u125 125),(R (R Z7140 u74 74) u95 95),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4244 u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1268 121),(R Z5141 u84 84),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2123 121),(R Z6735 u74 74),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7412,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R Z649 u79 79),(R (R Z4746 u12 12) u76 76),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5370 u120 120),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6835,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3445,Z7607,Z3445,Z3445⟩⟩,⟨⟨Z879,(R (R Z4816 u12 12) u76 76),Z879,Z879⟩,⟨(R Z1760 u100 100),(R Z5605 u120 120),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2550 121),Z6978,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3658⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z3988 u12 12) u76 76),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1121,Z4933,Z1121,Z1121⟩,⟨Z1977,(R Z5829 u120 120),Z1977,Z1977⟩,⟨(R Z2850 u63 63),Z7202,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4476 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1337 u74 74) u94 94),Z5201,(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨(R Z2185 u74 74),Z6756,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128),Z7469,(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z702 u94 94),(R (R (R Z4763 u12 12) u76 76) u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1579 u63 63),(R Z5409 u120 120),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2346 u125 125),Z6874,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3503,Z7681,Z3503,Z3503⟩⟩,⟨⟨(R Z916 u84 84),(R (R (R Z4835 u12 12) u76 76) u120 120),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1805,(R Z5640 u120 120),Z1805,Z1805⟩,⟨(R u116 Z2602 116),Z7030,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3719,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z938,(R (R (R Z4841 u12 12) u76 76) u100 100),Z938,Z938⟩,⟨(R Z1816 u100 100),(R Z5661 u100 100),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2632,(R Z7054 u74 74),Z2632,Z2632⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z4002 u12 12) u76 76) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R Z1128 u94 94),Z4983,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1993 7),Z5841,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u127 Z2865 127),Z7220,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u71 Z368 71),Z4524,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1349,Z5220,Z1349,Z1349⟩,⟨Z2198,Z6766,Z2198,Z2198⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7491,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4769 u12 12) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u64 Z1616 64),(R Z5428 u120 120),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u126 Z2386 126),(R Z6887 u74 74),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3515,(R Z7698 u95 95),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3784,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z975,(R (R Z4860 u12 12) u76 76),Z975,Z975⟩,⟨Z1874,(R Z5691 u100 100),Z1874,Z1874⟩,⟨Z2655,(R Z7077 u74 74),Z2655,Z2655⟩⟩,⟨⟨Z272,(R (R Z4036 u12 12) u76 76),Z272,Z272⟩,⟨(R u71 Z1171 71),(R Z5069 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2038,Z6206,Z2038,Z2038⟩,⟨(R u121 Z2949 121),Z7293,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z459,(R Z4662 u120 120),Z459,Z459⟩,⟨(R Z1389 u95 95),Z5278,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2230,Z6793,Z2230,Z2230⟩,⟨Z3357,Z7526,Z3357,Z3357⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R (R Z4786 u12 12) u76 76),(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨(R u65 Z1692 65),Z5481,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2454,Z6919,Z2454,Z2454⟩,⟨Z3566,Z7750,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3829,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1054,(R (R Z4879 u12 12) u76 76),Z1054,Z1054⟩,⟨Z1931,(R Z5744 u120 120),Z1931,Z1931⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7103 u74 74),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4144 u84 84) u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5119 u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2083,Z6717,Z2083,Z2083⟩,⟨(R u57 Z3020 57),Z7358,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z609,(R (R Z4734 u12 12) u76 76),Z609,Z609⟩,⟨(R Z1420 u12 12),(R Z5340 u100 100),(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨Z2263,Z6814,Z2263,Z2263⟩,⟨Z3415,Z7583,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4803 u12 12) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1732,(R Z5548 u120 120),Z1732,Z1732⟩,⟨(R u57 Z2509 57),Z6942,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3633,Z7808,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3881,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4904 u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1963,Z5794,Z1963,Z1963⟩,⟨(R u126 Z2815 126),(R Z7148 u74 74),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4305,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1277 121),(R Z5151 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2136,(R Z6741 u74 74),Z2136,Z2136⟩,⟨Z3071,Z7434,Z3071,Z3071⟩⟩,⟨⟨Z654,(R (R (R Z4752 u12 12) u76 76) u84 84),Z654,Z654⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),(R Z5387 u120 120),(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z6844,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3456,Z7617,Z3456,Z3456⟩⟩,⟨⟨Z897,(R (R Z4821 u12 12) u76 76),Z897,Z897⟩,⟨Z1765,Z5615,Z1765,Z1765⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6993,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3735,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z954,(R (R (R Z4845 u12 12) u76 76) u100 100),Z954,Z954⟩,⟨Z1822,(R Z5670 u100 100),Z1822,Z1822⟩,⟨(R Z2638 u52 52),(R (R Z7059 u74 74) u95 95),(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4010 u12 12) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1137 7),Z5013,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u111 (R u71 Z2012 71) 111),Z5848,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R Z2874 u120 120),Z7244,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z387,Z4554,Z387,Z387⟩,⟨Z1358,Z5238,Z1358,Z1358⟩,⟨(R Z2212 u47 47),(R Z6770 u95 95),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3319,Z7497,Z3319,Z3319⟩⟩,⟨⟨Z758,(R (R Z4773 u12 12) u76 76),Z758,Z758⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),(R Z5440 u120 120),(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩,⟨(R u126 Z2393 126),(R Z6891 u74 74),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3522,Z7713,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3801,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z982,(R (R Z4864 u12 12) u76 76),Z982,Z982⟩,⟨Z1897,(R (R Z5702 u100 100) u120 120),Z1897,Z1897⟩,⟨Z2659,(R Z7084 u74 74),Z2659,Z2659⟩⟩,⟨⟨Z289,(R (R Z4044 u12 12) u76 76),Z289,Z289⟩,⟨Z1191,(R (R Z5076 u84 84) u100 100),Z1191,Z1191⟩,⟨Z2047,Z6410,Z2047,Z2047⟩,⟨(R u121 Z2955 121),(R Z7298 u95 95),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z509,(R Z4684 u120 120),Z509,Z509⟩,⟨Z1394,Z5292,Z1394,Z1394⟩,⟨Z2239,Z6798,Z2239,Z2239⟩,⟨Z3375,Z7542,Z3375,Z3375⟩⟩,⟨⟨(R (R Z809 u76 76) u79 79),(R (R Z4790 u12 12) u76 76),(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨(R u65 Z1700 65),Z5492,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u111 Z2481 111),Z6924,(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨Z3574,Z7762,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3837,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1067,(R (R Z4884 u12 12) u76 76),Z1067,Z1067⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5758 u120 120),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2757,(R Z7118 u74 74),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z318 71),(R Z4162 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1235,(R (R Z5128 u84 84) u100 100),Z1235,Z1235⟩,⟨(R u57 Z2097 57),Z6724,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3033 57),Z7379,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z625,(R (R (R Z4739 u12 12) u76 76) u100 100),Z625,Z625⟩,⟨Z1433,(R Z5349 u120 120),Z1433,Z1433⟩,⟨Z2271,Z6825,Z2271,Z2271⟩,⟨Z3424,Z7590,Z3424,Z3424⟩⟩,⟨⟨Z859,(R (R Z4807 u12 12) u76 76),Z859,Z859⟩,⟨Z1744,(R Z5587 u100 100),Z1744,Z1744⟩,⟨(R u121 Z2535 121),Z6961,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3644⟩⟩,⟨⟨⟨Z141,Z3947,Z141,Z141⟩,⟨Z1106,Z4921,Z1106,Z1106⟩,⟨Z1969,(R Z5804 u120 120),Z1969,Z1969⟩,⟨Z2825,(R Z7159 u74 74),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z340 7),(R Z4360 u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1288,(R Z5165 u84 84),Z1288,Z1288⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6747 u74 74),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u116 Z3117 116),Z7448,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R (R Z4756 u12 12) u76 76) u84 84) u100 100),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1556,(R Z5394 u120 120),Z1556,Z1556⟩,⟨(R u111 Z2325 111),Z6856,(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨Z3472,Z7638,Z3472,Z3472⟩⟩,⟨⟨Z909,(R (R Z4828 u12 12) u76 76),Z909,Z909⟩,⟨Z1773,Z5628,Z1773,Z1773⟩,⟨(R u116 Z2587 116),(R Z7002 u95 95),(R u116 Z2587 116),(R u116 Z2587 116)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3756,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z964 u84 84),(R (R Z4850 u12 12) u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1829,(R (R Z5677 u100 100) u120 120),Z1829,Z1829⟩,⟨(R u116 Z2644 116),(R Z7064 u74 74),(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4020 u12 12) u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1145 7),Z5040,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2019 71),(R Z5958 u74 74),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2901 u52 52) u54 54),Z7253,(R (R Z2901 u52 52) u54 54),(R (R Z2901 u52 52) u54 54)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4612 u120 120),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1369,(R Z5250 u100 100),Z1369,Z1369⟩,⟨(R u111 Z2220 111),Z6779,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨Z3326,Z7512,Z3326,Z3326⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4777 u12 12) u76 76),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5451 u100 100) u120 120),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u127 (R u111 Z2430 111) 127),(R Z6895 u74 74),(R u127 (R u111 Z2430 111) 127),(R u127 (R u111 Z2430 111) 127)⟩,⟨Z3534,Z7726,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3808,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z996 u52 52),(R (R Z4870 u12 12) u76 76),(R Z996 u52 52),(R Z996 u52 52)⟩,⟨Z1919,(R Z5722 u120 120),Z1919,Z1919⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u120 120),(R Z7089 u74 74),(R (R u116 (R Z2714 u84 84) 116) u120 120),(R (R u116 (R Z2714 u84 84) 116) u120 120)⟩⟩,⟨⟨Z294,Z4092,Z294,Z294⟩,⟨Z1200,(R Z5089 u84 84),Z1200,Z1200⟩,⟨Z2058,Z6550,Z2058,Z2058⟩,⟨(R u121 Z2962 121),Z7303,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4700 u120 120),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1399,(R Z5307 u120 120),Z1399,Z1399⟩,⟨Z2245,Z6802,Z2245,Z2245⟩,⟨Z3382,Z7557,Z3382,Z3382⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4794 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1706,Z5513,Z1706,Z1706⟩,⟨(R u111 Z2487 111),Z6932,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3593,(R Z7772 u95 95),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3858,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1074,(R (R Z4890 u12 12) u76 76),Z1074,Z1074⟩,⟨Z1954,Z5766,Z1954,Z1954⟩,⟨(R Z2766 u125 125),(R Z7130 u74 74),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4178 u84 84) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1248 57),(R (R Z5134 u84 84) u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2117 121),(R Z6732 u74 74),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3047 121),Z7400,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z644,(R (R Z4743 u12 12) u76 76),Z644,Z644⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5356 u100 100),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R (R Z2290 u76 76) u100 100),Z6832,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3430,Z7596,Z3430,Z3430⟩⟩,⟨⟨Z873,(R (R Z4813 u12 12) u76 76),Z873,Z873⟩,⟨Z1757,(R Z5594 u100 100),Z1757,Z1757⟩,⟨(R u121 Z2544 121),Z6974,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3651⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z3979 u12 12) u76 76) u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1114,Z4930,Z1114,Z1114⟩,⟨Z1974,Z5818,Z1974,Z1974⟩,⟨Z2838,Z7175,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z344 7),(R Z4423 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5175 u84 84) u120 120),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2167,Z6752,Z2167,Z2167⟩,⟨(R u126 Z3207 126),Z7461,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z693,(R (R (R Z4760 u12 12) u76 76) u84 84),Z693,Z693⟩,⟨Z1574,(R Z5400 u120 120),Z1574,Z1574⟩,⟨(R u111 Z2334 111),Z6864,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3498,Z7647,Z3498,Z3498⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z4832 u12 12) u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1790,Z5634,Z1790,Z1790⟩,⟨Z2596,Z7017,Z2596,Z2596⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3778,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z969,(R (R Z4855 u12 12) u76 76),Z969,Z969⟩,⟨(R Z1839 u52 52),(R Z5685 u100 100),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u116 Z2648 116),(R Z7072 u74 74),(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨Z267,(R (R Z4028 u12 12) u76 76),Z267,Z267⟩,⟨(R u71 Z1158 71),(R Z5060 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2030,(R Z6030 u74 74),Z2030,Z2030⟩,⟨(R u57 Z2945 57),Z7272,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4644,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1377,Z5270,Z1377,Z1377⟩,⟨Z2224,Z6785,Z2224,Z2224⟩,⟨Z3351,Z7517,Z3351,Z3351⟩⟩,⟨⟨Z798,(R (R (R Z4781 u12 12) u76 76) u120 120),Z798,Z798⟩,⟨(R u1 Z1672 1),(R Z5470 u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u127 (R u111 Z2439 111) 127),Z6901,(R u127 (R u111 Z2439 111) 127),(R u127 (R u111 Z2439 111) 127)⟩,⟨Z3550,Z7742,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3824,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1046,(R (R Z4874 u12 12) u76 76),Z1046,Z1046⟩,⟨Z1923,Z5730,Z1923,Z1923⟩,⟨(R (R u116 (R (R Z2718 u84 84) u100 100) 116) u120 120),(R Z7097 u74 74),(R (R u116 (R (R Z2718 u84 84) u100 100) 116) u120 120),(R (R u116 (R (R Z2718 u84 84) u100 100) 116) u120 120)⟩⟩,⟨⟨Z298,(R Z4124 u84 84),Z298,Z298⟩,⟨Z1207,(R Z5102 u84 84),Z1207,Z1207⟩,⟨(R (R Z2079 u100 100) u120 120),Z6638,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7328,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),Z4716,(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨Z1407,Z5320,Z1407,Z1407⟩,⟨Z2253,Z6810,Z2253,Z2253⟩,⟨Z3388,Z7578,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4799 u12 12) u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1723,(R Z5526 u100 100),Z1723,Z1723⟩,⟨Z2495,(R Z6937 u95 95),Z2495,Z2495⟩,⟨Z3610,Z7798,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3864,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1079,(R (R Z4896 u12 12) u76 76),Z1079,Z1079⟩,⟨Z1959,Z5784,Z1959,Z1959⟩,⟨(R Z2771 u125 125),(R (R Z7141 u74 74) u95 95),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z332 71),Z4248,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1270 121),(R Z5142 u84 84),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2125 121),(R Z6737 u74 74),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7413,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z650,(R (R Z4747 u12 12) u76 76),Z650,Z650⟩,⟨(R (R Z1472 u30 30) u61 61),Z5371,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2295,(R Z6839 u95 95),Z2295,Z2295⟩,⟨Z3446,Z7608,Z3446,Z3446⟩⟩,⟨⟨Z882,(R (R Z4817 u12 12) u76 76),Z882,Z882⟩,⟨(R Z1761 u100 100),Z5606,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u121 Z2551 121),Z6982,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3661⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z3990 u12 12) u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1123 u94 94),(R Z4934 u120 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1981 7),(R Z5832 u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2851 u63 63),Z7204,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4480 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1339 u74 74) u94 94),(R Z5205 u120 120),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨(R Z2186 u74 74),Z6757,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7470,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R (R (R Z4764 u12 12) u76 76) u84 84),(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1606,(R Z5412 u120 120),Z1606,Z1606⟩,⟨(R u126 Z2377 126),Z6877,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3505,Z7689,Z3505,Z3505⟩⟩,⟨⟨Z917,(R (R Z4836 u12 12) u76 76),Z917,Z917⟩,⟨Z1808,(R Z5647 u120 120),Z1808,Z1808⟩,⟨Z2605,(R Z7037 u74 74),Z2605,Z2605⟩,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3725,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z940,(R (R (R Z4842 u12 12) u76 76) u100 100),Z940,Z940⟩,⟨Z1817,(R Z5663 u100 100),Z1817,Z1817⟩,⟨Z2633,(R Z7055 u74 74),Z2633,Z2633⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z4004 u12 12) u76 76) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1129,(R Z4992 u100 100),Z1129,Z1129⟩,⟨(R u7 Z1996 7),(R Z5844 u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 Z2866 127),Z7232,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 Z369 71),Z4535,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1352,(R Z5232 u120 120),Z1352,Z1352⟩,⟨Z2204,Z6767,Z2204,Z2204⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7494,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4770 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1623,(R Z5431 u100 100),Z1623,Z1623⟩,⟨(R u126 Z2388 126),(R Z6888 u74 74),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3517,Z7705,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3786,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z976,(R (R Z4861 u12 12) u76 76),Z976,Z976⟩,⟨Z1879,(R (R Z5695 u100 100) u120 120),Z1879,Z1879⟩,⟨Z2656,(R Z7078 u74 74),Z2656,Z2656⟩⟩,⟨⟨Z284,(R (R (R Z4038 u12 12) u76 76) u120 120),Z284,Z284⟩,⟨(R u71 Z1174 71),(R (R Z5070 u84 84) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2041,Z6266,Z2041,Z2041⟩,⟨(R u121 Z2951 121),Z7294,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4664 u120 120),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1390 u95 95),(R Z5282 u120 120),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u111 Z2232 111),Z6794,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3359,(R Z7532 u95 95),Z3359,Z3359⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R (R (R Z4787 u12 12) u76 76) u100 100),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨(R u65 Z1694 65),(R Z5485 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2472,Z6920,Z2472,Z2472⟩,⟨Z3568,Z7754,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3830,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1058,(R (R (R Z4880 u12 12) u76 76) u120 120),Z1058,Z1058⟩,⟨Z1937,Z5748,Z1937,Z1937⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7107 u74 74),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4146 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5124 u84 84) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u57 Z2086 57),Z6719,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3021 57),Z7370,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z615,(R (R Z4735 u12 12) u76 76),Z615,Z615⟩,⟨Z1421,Z5342,Z1421,Z1421⟩,⟨(R Z2264 u12 12),Z6818,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3417,Z7584,Z3417,Z3417⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4804 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1734,(R Z5556 u120 120),Z1734,Z1734⟩,⟨(R u57 Z2512 57),Z6948,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3635,Z7823,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3895 u12 12) u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4905 u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1965,Z5798,Z1965,Z1965⟩,⟨(R u126 Z2816 126),(R Z7153 u74 74),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4307,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1279 121),(R Z5155 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2145,(R Z6742 u74 74),Z2145,Z2145⟩,⟨(R (R Z3095 u52 52) u58 58),Z7437,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨Z657,(R (R (R Z4753 u12 12) u76 76) u84 84),Z657,Z657⟩,⟨(R (R Z1498 u94 94) u125 125),Z5388,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6848 u95 95),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3469,Z7623,Z3469,Z3469⟩⟩,⟨⟨Z899,(R (R (R Z4823 u12 12) u76 76) u120 120),Z899,Z899⟩,⟨Z1767,Z5617,Z1767,Z1767⟩,⟨(R (R Z2584 u52 52) u58 58),Z6994,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3737,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z956,(R (R (R (R Z4846 u12 12) u76 76) u100 100) u120 120),Z956,Z956⟩,⟨Z1823,(R Z5673 u100 100),Z1823,Z1823⟩,⟨(R u116 Z2640 116),(R Z7060 u74 74),(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4012 u12 12) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1139 7),Z5021,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2013 71),(R Z5850 u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u64 Z2886 64),Z7249,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4580 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1359,Z5239,Z1359,Z1359⟩,⟨(R u111 Z2216 111),Z6772,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨Z3321,Z7502,Z3321,Z3321⟩⟩,⟨⟨Z761,(R (R Z4774 u12 12) u76 76),Z761,Z761⟩,⟨(R (R (R Z1655 u94 94) u95 95) u128 128),Z5441,(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R (R Z1655 u94 94) u95 95) u128 128)⟩,⟨(R u126 Z2394 126),(R (R Z6892 u74 74) u95 95),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3524,Z7714,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3803,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z984,(R (R (R Z4865 u12 12) u76 76) u120 120),Z984,Z984⟩,⟨Z1900,(R Z5703 u100 100),Z1900,Z1900⟩,⟨Z2665,(R Z7085 u74 74),Z2665,Z2665⟩⟩,⟨⟨Z291,(R Z4052 u84 84),Z291,Z291⟩,⟨Z1193,(R Z5080 u84 84),Z1193,Z1193⟩,⟨Z2052,Z6422,Z2052,Z2052⟩,⟨(R u121 Z2956 121),Z7299,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z514 u12 12),Z4686,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1395,(R Z5295 u120 120),Z1395,Z1395⟩,⟨Z2242,Z6799,Z2242,Z2242⟩,⟨Z3376,Z7545,Z3376,Z3376⟩⟩,⟨⟨Z811,(R (R Z4791 u12 12) u76 76),Z811,Z811⟩,⟨(R u65 Z1701 65),(R Z5503 u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u111 Z2482 111),Z6925,(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨Z3585,Z7765,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3840,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1070,(R (R Z4885 u12 12) u76 76),Z1070,Z1070⟩,⟨Z1951,Z5759,Z1951,Z1951⟩,⟨Z2758,(R Z7122 u74 74),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z319 71),(R Z4168 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1239 57),(R (R Z5129 u84 84) u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2099 57),Z6726,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3034 57),Z7388,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z631,(R (R Z4740 u12 12) u76 76),Z631,Z631⟩,⟨(R (R Z1441 u76 76) u84 84),Z5350,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2274,Z6829,Z2274,Z2274⟩,⟨Z3425,Z7591,Z3425,Z3425⟩⟩,⟨⟨Z864,(R (R Z4808 u12 12) u76 76),Z864,Z864⟩,⟨Z1746,(R Z5588 u100 100),Z1746,Z1746⟩,⟨(R u121 Z2538 121),Z6964,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3645⟩⟩,⟨⟨⟨Z157,(R (R Z3974 u12 12) u76 76),Z157,Z157⟩,⟨Z1108,(R Z4925 u100 100),Z1108,Z1108⟩,⟨Z1971,(R Z5808 u120 120),Z1971,Z1971⟩,⟨Z2826,(R Z7163 u74 74),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z341 7),Z4364,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5169 u84 84) u120 120),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6748,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R Z3120 u128 128),Z7449,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z680,(R (R (R Z4757 u12 12) u76 76) u84 84),Z680,Z680⟩,⟨Z1558,Z5395,Z1558,Z1558⟩,⟨Z2328,Z6858,Z2328,Z2328⟩,⟨Z3489,Z7639,Z3489,Z3489⟩⟩,⟨⟨Z910,(R (R Z4829 u12 12) u76 76),Z910,Z910⟩,⟨Z1787,(R Z5629 u120 120),Z1787,Z1787⟩,⟨(R u116 Z2589 116),Z7009,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3763,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z966 u84 84),(R (R Z4852 u12 12) u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1831,(R Z5678 u100 100),Z1831,Z1831⟩,⟨(R u116 Z2645 116),(R Z7068 u74 74),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4022 u12 12) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5054 u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u111 (R u71 Z2021 71) 111),Z5962,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R u57 Z2939 57),Z7265,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4614,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1370,(R Z5251 u100 100),Z1370,Z1370⟩,⟨(R u111 Z2221 111),Z6780,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨Z3328,Z7514,Z3328,Z3328⟩⟩,⟨⟨Z782,(R (R Z4778 u12 12) u76 76),Z782,Z782⟩,⟨Z1659,Z5457,Z1659,Z1659⟩,⟨(R u111 Z2432 111),(R Z6896 u74 74),(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3545,(R Z7736 u95 95),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3818,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,(R (R Z4871 u12 12) u76 76),Z1023,Z1023⟩,⟨Z1920,Z5723,Z1920,Z1920⟩,⟨(R (R u116 (R (R Z2715 u84 84) u100 100) 116) u120 120),(R Z7090 u74 74),(R (R u116 (R (R Z2715 u84 84) u100 100) 116) u120 120),(R (R u116 (R (R Z2715 u84 84) u100 100) 116) u120 120)⟩⟩,⟨⟨Z295,Z4096,Z295,Z295⟩,⟨Z1203,(R Z5095 u84 84),Z1203,Z1203⟩,⟨Z2071,Z6602,Z2071,Z2071⟩,⟨(R u121 Z2963 121),Z7320,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z519,Z4703,Z519,Z519⟩,⟨Z1401,Z5308,Z1401,Z1401⟩,⟨Z2247,Z6805,Z2247,Z2247⟩,⟨Z3384,Z7568,Z3384,Z3384⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4795 u12 12) u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1712,Z5514,Z1712,Z1712⟩,⟨(R u111 Z2489 111),Z6933,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3594,(R Z7777 u95 95),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3859,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1075,(R (R (R Z4891 u12 12) u76 76) u120 120),Z1075,Z1075⟩,⟨Z1955,(R Z5771 u120 120),Z1955,Z1955⟩,⟨(R Z2767 u125 125),(R Z7132 u74 74),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4180 u84 84) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1250 57),(R (R (R Z5135 u84 84) u100 100) u120 120),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2119 121),(R Z6733 u74 74),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3048 121),Z7401,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z646 u79 79),(R (R Z4744 u12 12) u76 76),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1447,(R (R Z5360 u100 100) u120 120),Z1447,Z1447⟩,⟨(R (R Z2292 u76 76) u100 100),Z6833,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3441,(R Z7598 u95 95),Z3441,Z3441⟩⟩,⟨⟨Z875,(R (R (R Z4814 u12 12) u76 76) u100 100),Z875,Z875⟩,⟨Z1758,(R (R Z5595 u100 100) u120 120),Z1758,Z1758⟩,⟨(R u121 Z2547 121),Z6976,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3653⟩⟩,⟨⟨⟨Z164,(R (R (R Z3980 u12 12) u76 76) u84 84),Z164,Z164⟩,⟨Z1115,Z4931,Z1115,Z1115⟩,⟨Z1975,(R Z5820 u120 120),Z1975,Z1975⟩,⟨Z2848,Z7176,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z361 71),(R Z4469 u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1316,(R Z5176 u84 84),Z1316,Z1316⟩,⟨Z2173,Z6753,Z2173,Z2173⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7463,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R (R (R Z4761 u12 12) u76 76) u84 84),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨(R Z1577 u63 63),Z5401,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u111 Z2336 111),Z6865,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3500,(R Z7654 u95 95),Z3500,Z3500⟩⟩,⟨⟨(R Z914 u84 84),(R (R Z4833 u12 12) u76 76),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1791,(R Z5635 u120 120),Z1791,Z1791⟩,⟨(R u116 Z2598 116),Z7018,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3780,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z971,(R (R (R Z4856 u12 12) u76 76) u120 120),Z971,Z971⟩,⟨(R Z1843 u52 52),(R Z5687 u100 100),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u116 Z2649 116),(R (R Z7073 u74 74) u95 95),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z268,(R (R Z4030 u12 12) u76 76),Z268,Z268⟩,⟨(R u71 Z1161 71),(R (R Z5061 u84 84) u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2031,Z6074,Z2031,Z2031⟩,⟨(R u57 Z2946 57),Z7273,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4654,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1381,(R Z5274 u120 120),Z1381,Z1381⟩,⟨Z2225,Z6786,Z2225,Z2225⟩,⟨Z3352,Z7518,Z3352,Z3352⟩⟩,⟨⟨Z799,(R (R Z4782 u12 12) u76 76),Z799,Z799⟩,⟨(R u1 Z1674 1),Z5471,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u127 (R u111 Z2441 111) 127),Z6909,(R u127 (R u111 Z2441 111) 127),(R u127 (R u111 Z2441 111) 127)⟩,⟨Z3551,Z7743,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3825,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1047,(R (R Z4876 u12 12) u76 76),Z1047,Z1047⟩,⟨Z1924,Z5733,Z1924,Z1924⟩,⟨Z2719,(R Z7099 u74 74),Z2719,Z2719⟩⟩,⟨⟨(R u7 Z304 7),(R Z4128 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1210,(R (R Z5103 u84 84) u100 100),Z1210,Z1210⟩,⟨(R Z2080 u120 120),(R Z6713 u74 74),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7333,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4722 u120 120),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1409,(R Z5324 u120 120),Z1409,Z1409⟩,⟨Z2254,Z6811,Z2254,Z2254⟩,⟨Z3390,Z7580,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4800 u12 12) u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1724,(R Z5528 u100 100),Z1724,Z1724⟩,⟨Z2498,Z6938,Z2498,Z2498⟩,⟨Z3611,Z7799,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3866,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1082,(R (R (R Z4898 u12 12) u76 76) u120 120),Z1082,Z1082⟩,⟨Z1960,(R Z5786 u120 120),Z1960,Z1960⟩,⟨(R u126 Z2803 126),(R Z7145 u74 74),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4292,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u121 Z1271 121),(R (R Z5145 u84 84) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2126 121),(R Z6738 u74 74),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3058 121),Z7416,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z651 u79 79),(R (R (R Z4748 u12 12) u76 76) u120 120),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1490,Z5375,Z1490,Z1490⟩,⟨Z2313,Z6840,Z2313,Z2313⟩,⟨Z3447,Z7612,Z3447,Z3447⟩⟩,⟨⟨Z887,(R (R Z4818 u12 12) u76 76),Z887,Z887⟩,⟨(R Z1762 u100 100),Z5608,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2556,Z6985,Z2556,Z2556⟩,Z3663⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z3992 u12 12) u76 76),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1124 u94 94),Z4946,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1984 7),Z5833,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u127 Z2862 127),Z7208,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4495 u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1340 u74 74) u94 94),Z5206,(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨(R Z2187 u74 74),Z6759,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7479,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R (R Z704 u74 74) u94 94),(R (R (R (R Z4765 u12 12) u76 76) u84 84) u120 120),(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨Z1611,Z5413,Z1611,Z1611⟩,⟨(R u126 Z2380 126),(R Z6884 u74 74),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3506,Z7690,Z3506,Z3506⟩⟩,⟨⟨Z922,(R (R (R Z4838 u12 12) u76 76) u100 100),Z922,Z922⟩,⟨(R Z1813 u100 100),Z5648,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2611,(R Z7039 u74 74),Z2611,Z2611⟩,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3729,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z942,(R (R (R Z4843 u12 12) u76 76) u100 100),Z942,Z942⟩,⟨Z1819,(R Z5665 u100 100),Z1819,Z1819⟩,⟨(R Z2634 u52 52),(R Z7056 u74 74),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z194,(R (R Z4006 u12 12) u76 76),Z194,Z194⟩,⟨(R u7 Z1132 7),(R (R Z4999 u100 100) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2007 71),Z5845,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u127 Z2868 127),Z7241,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4544 u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1353,(R Z5235 u100 100),Z1353,Z1353⟩,⟨Z2209,Z6768,Z2209,Z2209⟩,⟨Z3317,Z7495,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4771 u12 12) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u64 Z1626 64),Z5433,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u126 Z2390 126),(R Z6889 u74 74),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3519,Z7707,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3787,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z978,(R (R Z4862 u12 12) u76 76),Z978,Z978⟩,⟨Z1893,(R Z5696 u100 100),Z1893,Z1893⟩,⟨Z2657,(R Z7082 u74 74),Z2657,Z2657⟩⟩,⟨⟨Z287,(R (R (R Z4040 u12 12) u76 76) u120 120),Z287,Z287⟩,⟨(R Z1177 u95 95),(R Z5071 u84 84),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2042,Z6322,Z2042,Z2042⟩,⟨(R u121 Z2952 121),Z7295,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z462 u12 12),Z4666,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1392 u95 95),(R Z5289 u120 120),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u111 Z2233 111),Z6795,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3372,Z7539,Z3372,Z3372⟩⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R (R Z4788 u12 12) u76 76),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨(R u65 Z1695 65),Z5486,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u64 Z2473 64),Z6922,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3569,Z7755,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3833,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1060,(R (R Z4881 u12 12) u76 76),Z1060,Z1060⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5750 u120 120),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7112 u74 74),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4148 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5125 u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u57 Z2089 57),Z6720,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3022 57),Z7373,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z620,(R (R Z4736 u12 12) u76 76),Z620,Z620⟩,⟨Z1424,Z5344,Z1424,Z1424⟩,⟨(R Z2266 u12 12),(R Z6820 u95 95),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3420,(R Z7588 u95 95),Z3420,Z3420⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4805 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1735,(R Z5569 u120 120),Z1735,Z1735⟩,⟨(R u57 Z2518 57),Z6949,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3641,Z7826,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3903 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1103,(R Z4914 u84 84),Z1103,Z1103⟩,⟨Z1966,(R Z5799 u120 120),Z1966,Z1966⟩,⟨(R u126 Z2818 126),(R Z7154 u74 74),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4308,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1280 121),(R Z5158 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2151,(R Z6743 u74 74),Z2151,Z2151⟩,⟨(R u116 Z3105 116),Z7445,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z663,(R (R (R Z4754 u12 12) u76 76) u84 84),Z663,Z663⟩,⟨(R (R Z1499 u95 95) u125 125),Z5391,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R u111 Z2322 111),(R Z6849 u95 95),(R u111 Z2322 111),(R u111 Z2322 111)⟩,⟨Z3470,Z7626,Z3470,Z3470⟩⟩,⟨⟨Z907,(R (R Z4824 u12 12) u76 76),Z907,Z907⟩,⟨Z1770,(R Z5622 u120 120),Z1770,Z1770⟩,⟨(R (R Z2585 u54 54) u58 58),Z6995,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3738,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z958,(R (R (R Z4847 u12 12) u76 76) u100 100),Z958,Z958⟩,⟨Z1825,(R Z5674 u100 100),Z1825,Z1825⟩,⟨(R u116 Z2642 116),(R Z7061 u74 74),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4014 u12 12) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5026 u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2016 71),(R Z5860 u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u64 Z2887 64),Z7250,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4596,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1361,Z5243,Z1361,Z1361⟩,⟨Z2217,Z6774,Z2217,Z2217⟩,⟨Z3322,Z7505,Z3322,Z3322⟩⟩,⟨⟨Z774,(R (R Z4775 u12 12) u76 76),Z774,Z774⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),(R Z5445 u100 100),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨Z2396,(R Z6893 u74 74),Z2396,Z2396⟩,⟨Z3530,Z7718,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3805,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z987,(R (R Z4866 u12 12) u76 76),Z987,Z987⟩,⟨Z1903,(R (R Z5705 u100 100) u120 120),Z1903,Z1903⟩,⟨(R u116 Z2694 116),(R Z7087 u74 74),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z292,Z4080,Z292,Z292⟩,⟨Z1195,(R Z5081 u84 84),Z1195,Z1195⟩,⟨Z2053,Z6538,Z2053,Z2053⟩,⟨(R u121 Z2957 121),Z7300,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z515 u12 12),Z4695,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1396,Z5296,Z1396,Z1396⟩,⟨Z2243,Z6800,Z2243,Z2243⟩,⟨Z3378,Z7547,Z3378,Z3378⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4792 u12 12) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1703 65),Z5504,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u111 Z2484 111),Z6927,(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3589,(R Z7769 u95 95),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3841,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1072,(R (R (R Z4886 u12 12) u76 76) u120 120),Z1072,Z1072⟩,⟨Z1952,Z5761,Z1952,Z1952⟩,⟨Z2761,(R Z7124 u74 74),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z321 71),(R Z4172 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1242 57),(R (R Z5131 u84 84) u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2112 121),Z6727,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7391,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z632,(R (R Z4741 u12 12) u76 76),Z632,Z632⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5352 u100 100),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2280,(R Z6830 u95 95),Z2280,Z2280⟩,⟨Z3427,Z7592,Z3427,Z3427⟩⟩,⟨⟨Z866,(R (R (R Z4810 u12 12) u76 76) u120 120),Z866,Z866⟩,⟨Z1755,(R Z5589 u100 100),Z1755,Z1755⟩,⟨(R u121 Z2541 121),Z6967,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3647⟩⟩,⟨⟨⟨Z160,(R (R Z3976 u12 12) u76 76),Z160,Z160⟩,⟨Z1109,Z4926,Z1109,Z1109⟩,⟨Z1972,(R Z5811 u120 120),Z1972,Z1972⟩,⟨Z2828,Z7173,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z342 7),Z4408,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5170 u84 84),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6750,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 Z3204 126),(R Z7454 u95 95),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z682,(R (R (R Z4758 u12 12) u76 76) u84 84),Z682,Z682⟩,⟨Z1564,Z5397,Z1564,Z1564⟩,⟨Z2330,Z6859,Z2330,Z2330⟩,⟨Z3491,Z7644,Z3491,Z3491⟩⟩,⟨⟨(R Z911 u84 84),(R (R Z4830 u12 12) u76 76),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1788,Z5630,Z1788,Z1788⟩,⟨(R u116 Z2590 116),Z7011,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3775,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z967 u84 84),(R (R Z4853 u12 12) u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1833,(R Z5680 u100 100),Z1833,Z1833⟩,⟨(R u116 Z2646 116),(R Z7069 u74 74),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4024 u12 12) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5058 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2022 71),Z6002,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2940 57),Z7267,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4631,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1375,(R (R Z5255 u100 100) u120 120),Z1375,Z1375⟩,⟨(R u111 Z2222 111),Z6782,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨Z3335,Z7515,Z3335,Z3335⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4779 u12 12) u76 76),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u1 Z1663 1),(R Z5461 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u127 (R u111 Z2433 111) 127),(R Z6897 u74 74),(R u127 (R u111 Z2433 111) 127),(R u127 (R u111 Z2433 111) 127)⟩,⟨Z3546,(R Z7737 u95 95),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z35,Z3821,Z35,Z35⟩,⟨Z1032,(R (R Z4872 u12 12) u76 76),Z1032,Z1032⟩,⟨Z1921,Z5725,Z1921,Z1921⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),(R Z7091 u74 74),(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩⟩,⟨⟨Z296,(R Z4112 u120 120),Z296,Z296⟩,⟨Z1205,(R Z5098 u84 84),Z1205,Z1205⟩,⟨(R (R Z2077 u100 100) u120 120),Z6614,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7322,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z535,Z4704,Z535,Z535⟩,⟨Z1403,(R Z5310 u120 120),Z1403,Z1403⟩,⟨Z2248,Z6807,Z2248,Z2248⟩,⟨Z3385,Z7572,Z3385,Z3385⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z4796 u12 12) u76 76) u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1713,(R Z5522 u100 100),Z1713,Z1713⟩,⟨Z2491,Z6934,Z2491,Z2491⟩,⟨Z3606,(R Z7778 u95 95),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3861,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1076,(R (R Z4892 u12 12) u76 76),Z1076,Z1076⟩,⟨Z1956,Z5772,Z1956,Z1956⟩,⟨(R Z2769 u125 125),(R Z7133 u74 74),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4184 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1265 121),(R Z5138 u84 84),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2121 121),(R Z6734 u74 74),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7404,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R Z647 u79 79),(R (R Z4745 u12 12) u76 76),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1461,Z5366,Z1461,Z1461⟩,⟨(R (R Z2293 u76 76) u100 100),Z6834,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3443,Z7605,Z3443,Z3443⟩⟩,⟨⟨Z877,(R (R Z4815 u12 12) u76 76),Z877,Z877⟩,⟨(R Z1759 u100 100),Z5601,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u121 Z2548 121),Z6977,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3656⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z3984 u12 12) u76 76),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1118,Z4932,Z1118,Z1118⟩,⟨Z1976,Z5821,Z1976,Z1976⟩,⟨(R Z2849 u63 63),Z7195,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4473 u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1336 u94 94),Z5200,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2183,Z6754,Z2183,Z2183⟩,⟨(R u127 (R u111 Z3254 111) 127),Z7464,(R u127 (R u111 Z3254 111) 127),(R u127 (R u111 Z3254 111) 127)⟩⟩,⟨⟨(R (R Z701 u74 74) u94 94),(R (R (R Z4762 u12 12) u76 76) u84 84),(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨(R Z1578 u63 63),(R Z5405 u120 120),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2339,Z6870,Z2339,Z2339⟩,⟨Z3501,Z7668,Z3501,Z3501⟩⟩,⟨⟨Z915,(R (R Z4834 u12 12) u76 76),Z915,Z915⟩,⟨Z1802,Z5636,Z1802,Z1802⟩,⟨(R u116 Z2599 116),Z7027,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3782,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z972,(R (R Z4857 u12 12) u76 76),Z972,Z972⟩,⟨(R Z1844 u52 52),(R Z5689 u100 100),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2651,(R Z7074 u74 74),Z2651,Z2651⟩⟩,⟨⟨Z269,(R (R Z4032 u12 12) u76 76),Z269,Z269⟩,⟨(R u71 Z1165 71),(R Z5065 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2035,(R Z6114 u74 74),Z2035,Z2035⟩,⟨(R u57 Z2947 57),Z7274,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4655,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1387,Z5275,Z1387,Z1387⟩,⟨(R u111 Z2226 111),Z6788,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3353,Z7523,Z3353,Z3353⟩⟩,⟨⟨Z800,(R (R Z4784 u12 12) u76 76),Z800,Z800⟩,⟨(R u1 Z1675 1),Z5474,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u127 (R u111 Z2444 111) 127),Z6910,(R u127 (R u111 Z2444 111) 127),(R u127 (R u111 Z2444 111) 127)⟩,⟨Z3563,Z7744,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3827,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1049,(R (R Z4877 u12 12) u76 76),Z1049,Z1049⟩,⟨Z1925,(R Z5735 u120 120),Z1925,Z1925⟩,⟨Z2735,(R Z7100 u74 74),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z306 7),(R Z4131 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1222,(R Z5111 u84 84),Z1222,Z1222⟩,⟨(R (R Z2081 u100 100) u120 120),Z6715,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7354,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R Z4724 u120 120),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨Z1412,Z5325,Z1412,Z1412⟩,⟨Z2256,Z6812,Z2256,Z2256⟩,⟨Z3412,Z7581,Z3412,Z3412⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4801 u12 12) u76 76) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1726,(R (R Z5529 u100 100) u120 120),Z1726,Z1726⟩,⟨(R Z2506 u128 128),Z6939,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3613,Z7803,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3868,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1088,(R (R Z4899 u12 12) u76 76),Z1088,Z1088⟩,⟨Z1961,Z5789,Z1961,Z1961⟩,⟨(R u126 Z2806 126),(R Z7146 u74 74),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z334,Z4300,Z334,Z334⟩,⟨(R u121 Z1274 121),(R Z5148 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2128 121),(R (R Z6739 u74 74) u95 95),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3059 121),Z7418,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z652,(R (R Z4749 u12 12) u76 76),Z652,Z652⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),(R Z5379 u120 120),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z6841,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3449,Z7613,Z3449,Z3449⟩⟩,⟨⟨Z889,(R (R Z4819 u12 12) u76 76),Z889,Z889⟩,⟨Z1763,Z5609,Z1763,Z1763⟩,⟨Z2560,Z6987,Z2560,Z2560⟩,Z3665⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z3996 u12 12) u76 76),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1126 u94 94),(R Z4976 u120 120),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1987 7),(R Z5835 u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2863,Z7216,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z366 71),(R Z4500 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1341,Z5214,Z1341,Z1341⟩,⟨(R Z2188 u74 74),Z6760,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7482,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4766 u12 12) u76 76) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1612,(R Z5415 u120 120),Z1612,Z1612⟩,⟨(R u126 Z2382 126),(R Z6885 u74 74),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3509,Z7692,Z3509,Z3509⟩⟩,⟨⟨Z926,(R (R (R Z4839 u12 12) u76 76) u100 100),Z926,Z926⟩,⟨(R Z1814 u100 100),(R Z5650 u120 120),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2613,(R Z7048 u74 74),Z2613,Z2613⟩,Z3715⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35846 ok35846)
