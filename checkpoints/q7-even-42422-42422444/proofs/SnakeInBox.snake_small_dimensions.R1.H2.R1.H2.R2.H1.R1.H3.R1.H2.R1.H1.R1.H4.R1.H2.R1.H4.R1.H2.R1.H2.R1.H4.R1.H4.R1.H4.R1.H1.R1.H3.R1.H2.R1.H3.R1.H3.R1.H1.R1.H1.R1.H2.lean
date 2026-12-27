import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s29048 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 963886877818667092) (lf 548869) (lf 548869)) (node (lf 3691405347) (lf 136353804124246) (lf 3691405347) (lf 3691405347)) (node (lf 119311441748119) (lf 1035945568885276758) (lf 119311441748119) (lf 119311441748119)) (node (lf 3244301) (lf 7969732112650693017622) (lf 3244301) (lf 3244301))) (node (node (lf 918828891447050372) (lf 125351036878872) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105015911276699) (lf 100062001020980) (lf 105015911276699) (lf 105015911276699)) (node (lf 999920078253867162) (lf 6789068426640514777096) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3539277) (lf 7674737335355692335136) (lf 3539277) (lf 3539277))) (node (node (lf 48932092846089) (lf 1026906483658752028) (lf 48932092846089) (lf 48932092846089)) (node (lf 1468229559387750471) (lf 9150539923744552026166) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 15503777959) (lf 8191246156226359771144) (lf 15503777959) (lf 15503777959)) (node (lf 100064886702104) (lf 7969876238833885413418) (lf 100064886702104) (lf 100064886702104))) (node (node (lf 10773132750418740527108) (lf 14630469684) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8707854109071898083468) (lf 8634103152771341254720) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007251) (lf 5903633724897170210836) (lf 2007251) (lf 2007251)) (lf 981879286095626284))) (node (node (node (lf 1597603) (lf 1117012563415990362) (lf 1597603) (lf 1597603)) (node (lf 34638441930791) (lf 1026915279751774252) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076798002144061472918) (lf 1117021358502264928) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3277083) (lf 8191183113528157863958) (lf 3277083) (lf 3277083))) (node (node (lf 14161207443) (lf 112155286896664) (lf 14161207443) (lf 14161207443)) (node (lf 106115691323553) (lf 1116998268757737524) (lf 106115691323553) (lf 106115691323553)) (node (lf 14967070927) (lf 7674521149379438624776) (lf 14967070927) (lf 14967070927)) (node (lf 3178841) (lf 7305739405685070168100) (lf 3178841) (lf 3178841))) (node (node (lf 18143888236565) (lf 864776895194464284) (lf 18143888236565) (lf 18143888236565)) (node (lf 48933703852101) (lf 918836583665827898) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407546245323) (lf 7305577262904345001996) (lf 131407546245323) (lf 131407546245323)) (node (lf 10470088732) (lf 7969930285327948841008) (lf 10470088732) (lf 10470088732))) (node (node (lf 1035927981061849222) (lf 128655075131446) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 184724396580936) (lf 1053958868151468104) (lf 184724396580936) (lf 184724396580936)) (node (lf 7986798679) (lf 6272613642368306118676) (lf 7986798679) (lf 7986798679)) (lf 837769595577647158))) (node (node (node (lf 10000375941) (lf 774704900767711256) (lf 10000375941) (lf 10000375941)) (node (lf 105015642742935) (lf 8412580083304722071596) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426865737) (lf 1103489670912180246) (lf 66526426865737) (lf 66526426865737)) (node (lf 3391797) (lf 7305631313796454940698) (lf 3391797) (lf 3391797))) (node (node (lf 116558702747794) (lf 125351037239320) (lf 116558702747794) (lf 116558702747794)) (node (lf 15235342531) (lf 117654187327540) (lf 15235342531) (lf 15235342531)) (node (lf 7181492323) (lf 7674584199774221926408) (lf 7181492323) (lf 7181492323)) (node (lf 3359079) (lf 7453250308979743342630) (lf 3359079) (lf 3359079))) (node (node (lf 121506572181645) (lf 9150539909450900865052) (lf 121506572181645) (lf 121506572181645)) (node (lf 129207314800843) (lf 105559559307328) (lf 129207314800843) (lf 129207314800843)) (node (lf 1941709) (lf 7969687071156861091852) (lf 1941709) (lf 1941709)) (node (lf 11543863340) (lf 7969885257028256448574) (lf 11543863340) (lf 11543863340))) (node (node (lf 1351106279510458404) (lf 12885688384) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14698569875) (lf 1117019159478976584) (lf 14698569875) (lf 14698569875)) (node (lf 16712130745) (lf 7674674278363839266836) (lf 16712130745) (lf 16712130745)) (lf 1053944576715079738))) (node (node (node (lf 9195012228) (lf 14227767320) (lf 9195012228) (lf 9195012228)) (node (lf 66524816023605) (lf 7896161321232462676012) (lf 66524816023605) (lf 66524816023605)) (node (lf 16644776148) (lf 1103490773510832196) (lf 16644776148) (lf 16644776148)) (node (lf 3342661) (lf 7305676353091263610912) (lf 3342661) (lf 3342661))) (node (node (lf 31337759301653) (lf 126454307012636) (lf 31337759301653) (lf 31337759301653)) (node (lf 125907840311491) (lf 8043645207327418089526) (lf 125907840311491) (lf 125907840311491)) (node (lf 15369789637) (lf 7231952413996934955016) (lf 15369789637) (lf 15369789637)) (node (lf 3408249) (lf 7674737338654227218470) (lf 3408249) (lf 3408249))) (node (node (lf 12886220956) (lf 11543314476) (lf 12886220956) (lf 12886220956)) (node (lf 121510062301387) (lf 8486457142587358347328) (lf 121510062301387) (lf 121510062301387)) (node (lf 1958097) (lf 7453250294686092181516) (lf 1958097) (lf 1958097)) (lf 14362435670)) (node (node (lf 401447) (lf 119860458373196) (lf 401447) (lf 401447)) (node (lf 119311307415701) (lf 8412679184486756958292) (lf 119311307415701) (lf 119311307415701)) (node (lf 991329) (lf 6789095455934860443670) (lf 991329) (lf 991329)) (lf 117656804573256)))) (node (node (node (node (lf 1138821) (lf 1026937272601968724) (lf 1138821) (lf 1138821)) (node (lf 12550824099) (lf 136354072559706) (lf 12550824099) (lf 12550824099)) (node (lf 119311441649815) (lf 9150639020528540401750) (lf 119311441649815) (lf 119311441649815)) (node (lf 3195157) (lf 7453232285785140805654) (lf 3195157) (lf 3195157))) (node (node (lf 1695879) (lf 100060390408216) (lf 1695879) (lf 1695879)) (node (lf 104466155454618) (lf 102259413696564) (lf 104466155454618) (lf 104466155454618)) (node (lf 14832853205) (lf 7674512142180183867400) (lf 14832853205) (lf 14832853205)) (node (lf 3342673) (lf 6789149506826970382372) (lf 3342673) (lf 3342673))) (node (node (lf 1270046982634954770) (lf 7084369465202851627036) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 127008023109831) (lf 981884780768084022) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076870067985174806694) (lf 8191327221019652587528) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 112159246352408) (lf 7674755355251759988778) (lf 112159246352408) (lf 112159246352408))) (node (node (lf 125905692565637) (lf 15704342580) (lf 125905692565637) (lf 125905692565637)) (node (lf 16040730831) (lf 9150639008433912496192) (lf 16040730831) (lf 16040730831)) (node (lf 2023603) (lf 7010438369321756573716) (lf 2023603) (lf 2023603)) (lf 1035922481624170540))) (node (node (node (lf 1409359877) (lf 126452897726560) (lf 1409359877) (lf 1409359877)) (node (lf 34638307581975) (lf 7896026213243641315372) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106603593) (lf 1103472077786349576) (lf 48934106603593) (lf 48934106603593)) (node (lf 3490077) (lf 7674728322658879438870) (lf 3490077) (lf 3490077))) (node (node (lf 1220629) (lf 125351037042712) (lf 1220629) (lf 1220629)) (node (lf 106115624206496) (lf 119852807815220) (lf 106115624206496) (lf 106115624206496)) (node (lf 53332690018337) (lf 5903651732698609958920) (lf 53332690018337) (lf 53332690018337)) (node (lf 3440987) (lf 8781478931584518651940) (lf 3440987) (lf 3440987))) (node (node (lf 1279039888305635348) (lf 8486367050803601473564) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12101460473106039095364) (lf 1035930175722291258) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 131407411765419) (lf 8191020978444014092300) (lf 131407411765419) (lf 131407411765419)) (node (lf 819740903416971292) (lf 7453367412465659838520) (lf 819740903416971292) (lf 819740903416971292))) (node (node (lf 129205167038635) (lf 112162668904506) (lf 129205167038635) (lf 129205167038635)) (node (lf 5839167571) (lf 1053959967663112264) (lf 5839167571) (lf 5839167571)) (node (lf 16712130791) (lf 7674566191972782178324) (lf 16712130791) (lf 16712130791)) (lf 954863185621057590))) (node (node (node (lf 13221666949) (lf 954848888546885656) (lf 13221666949) (lf 13221666949)) (node (lf 9076653869361651925158) (lf 918828887084433452) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287234073) (lf 1103490771094913056) (lf 53332287234073) (lf 53332287234073)) (node (lf 3522869) (lf 8191102050933888303130) (lf 3522869) (lf 3522869))) (node (node (lf 1237015) (lf 1117018059967332376) (lf 1237015) (lf 1237015)) (node (lf 1613893) (lf 125351037239348) (lf 1613893) (lf 1613893)) (node (lf 15369789603) (lf 7305658325498614562824) (lf 15369789603) (lf 15369789603)) (node (lf 3457387) (lf 7231952430489609371686) (lf 3457387) (lf 3457387))) (node (node (lf 990878240020267148) (lf 8634058096983858167836) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8634058124478226456714) (lf 1116998268757803072) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 15906480301) (lf 7305631306099873546252) (lf 15906480301) (lf 15906480301)) (node (lf 12214951990) (lf 7969930296323065118788) (lf 12214951990) (lf 12214951990))) (node (node (lf 130304007577771) (lf 136352327729216) (lf 130304007577771) (lf 130304007577771)) (node (lf 48933972369429) (lf 963882476886474828) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007261) (lf 7674728321559367811092) (lf 2007261) (lf 2007261)) (lf 963875882433953856))) (node (node (node (lf 1400971) (lf 15301640216) (lf 1400971) (lf 1400971)) (node (lf 12886417590) (lf 8486457131592242069548) (lf 12886417590) (lf 12886417590)) (node (lf 1558297154224275482) (lf 1103500669249847366) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260743) (lf 7231952427191074488352) (lf 3260743) (lf 3260743))) (node (node (lf 48930482233367) (lf 7084324429206577840156) (lf 48930482233367) (lf 48930482233367)) (node (lf 125907840311429) (lf 9150449851752004452406) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906676901) (lf 7969822176946659196936) (lf 15906676901) (lf 15906676901)) (node (lf 3506553) (lf 6789194546121779052586) (lf 3506553) (lf 3506553))) (node (node (lf 11208532131) (lf 119858310889516) (lf 11208532131) (lf 11208532131)) (node (lf 112713566560397) (lf 8412679173491640680512) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941681) (lf 7969786150348663422988) (lf 1941681) (lf 1941681)) (lf 1138784)) (node (node (lf 516139) (lf 136353133035596) (lf 516139) (lf 516139)) (node (lf 9002984002601856041108) (lf 1026937269984690260) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3195139) (lf 6272613643467817746454) (lf 3195139) (lf 3195139)) (lf 9328918600)))) (node (node (node (node (lf 1204359) (lf 1117009265149542484) (lf 1204359) (lf 1204359)) (node (lf 29140480991253) (lf 16643981408) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804653068487) (lf 9150612001129799385178) (lf 135804653068487) (lf 135804653068487)) (node (lf 3211543) (lf 7231916392896497319958) (lf 3211543) (lf 3211543))) (node (node (lf 1812111379) (lf 105557948629016) (lf 1812111379) (lf 1812111379)) (node (lf 106115691405495) (lf 918839882200645684) (lf 106115691405495) (lf 106115691405495)) (node (lf 14832803997) (lf 6051207670890045292552) (lf 14832803997) (lf 14832803997)) (node (lf 3473749) (lf 7453250307880231714852) (lf 3473749) (lf 3473749))) (node (node (lf 120407060603027) (lf 8486322014807327686684) (lf 120407060603027) (lf 120407060603027)) (node (lf 1035945575865442438) (lf 1053942375477149750) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 2040037) (lf 5903624713299868942348) (lf 2040037) (lf 2040037)) (node (lf 117656804573208) (lf 7231952435987167510576) (lf 117656804573208) (lf 117656804573208))) (node (node (lf 125355399856260) (lf 12214403126) (lf 125355399856260) (lf 125355399856260)) (node (lf 14966972615) (lf 112156629106760) (lf 14966972615) (lf 14966972615)) (node (lf 1108019663920054450) (lf 5903651739295679725588) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 105562176487476))) (node (node (node (lf 2483134469) (lf 136348770959456) (lf 2483134469) (lf 2483134469)) (node (lf 105015777091763) (lf 7084387488397454164012) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526963769431) (lf 1103463281961631756) (lf 66526963769431) (lf 66526963769431)) (node (lf 3277089) (lf 7674755344256643710998) (lf 3277089) (lf 3277089))) (node (node (lf 46732801187861) (lf 963886874261880856) (lf 46732801187861) (lf 46732801187861)) (node (lf 5033730115) (lf 112156629106740) (lf 5033730115) (lf 5033730115)) (node (lf 6510288977) (lf 7010483398720960593928) (lf 6510288977) (lf 6510288977)) (node (lf 3440993) (lf 7674728330355460833316) (lf 3440993) (lf 3440993))) (node (node (lf 88521223397517) (lf 1116978477548503068) (lf 88521223397517) (lf 88521223397517)) (node (lf 1486237360156401730) (lf 954865382027067450) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 1071986469458493610) (lf 7674521151578461880332) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 981870489734168604) (lf 7674737348549831868472) (lf 981870489734168604) (lf 981870489734168604))) (node (node (lf 1053944578930204810) (lf 126456320278586) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 14430150867) (lf 1117012562409111624) (lf 14430150867) (lf 14430150867)) (node (lf 2023639) (lf 7231871355800711905300) (lf 2023639) (lf 2023639)) (lf 100064887046198))) (node (node (node (lf 1237127) (lf 1116978477548142616) (lf 1237127) (lf 1237127)) (node (lf 9076653868811560468630) (lf 1053936877918814252) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103972048106303450790821912) (lf 1103500666968145956) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3440955) (lf 7674737332057157451802) (lf 3440955) (lf 3440955))) (node (node (lf 1252047977019793426) (lf 100066027552796) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 55530505183301) (lf 1053967664244621364) (lf 55530505183301) (lf 55530505183301)) (node (lf 15772442819) (lf 7231889363602151653384) (lf 15772442819) (lf 15772442819)) (node (lf 3359091) (lf 7969822193439333613606) (lf 3359091) (lf 3359091))) (node (node (lf 53328528777241) (lf 1116978477548699676) (lf 53328528777241) (lf 53328528777241)) (node (lf 44535388921925) (lf 918839883542921280) (lf 44535388921925) (lf 44535388921925)) (node (lf 1958123) (lf 7231862344203410636812) (lf 1958123) (lf 1958123)) (node (lf 12886040640) (lf 8781623065464292442182) (lf 12886040640) (lf 12886040640))) (node (node (lf 130304007577741) (lf 14630469704) (lf 130304007577741) (lf 130304007577741)) (node (lf 1531270608053633044) (lf 1026932871938179148) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16577847487) (lf 7969885233938512265236) (lf 16577847487) (lf 16577847487)) (lf 1026926277485690944))) (node (node (node (lf 1206988891270258692) (lf 94561490010136) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 136352328261814) (lf 9150548925446248644652) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610379350219) (lf 5682227753418909384712) (lf 122610379350219) (lf 122610379350219)) (node (lf 3490121) (lf 7969822190140798730272) (lf 3490121) (lf 3490121))) (node (node (lf 18143619751945) (lf 774704904257503260) (lf 18143619751945) (lf 18143619751945)) (node (lf 1026932878448541828) (lf 1026920777310076982) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 61029808136231) (lf 7305793433487435923464) (lf 61029808136231) (lf 61029808136231)) (node (lf 3416479) (lf 7674638261661448142890) (lf 3416479) (lf 3416479))) (node (node (lf 11476983971) (lf 128654404042796) (lf 11476983971) (lf 11476983971)) (node (lf 121510062301325) (lf 8412697187890150195264) (lf 121510062301325) (lf 121510062301325)) (node (lf 974931) (lf 7969822179145682452492) (lf 974931) (lf 974931)) (lf 15704612970)) (node (node (lf 909375) (lf 126458065109076) (lf 909375) (lf 909375)) (node (lf 52232775721031) (lf 8634103163766457532500) (lf 52232775721031) (lf 52232775721031)) (node (lf 3383707) (lf 7674566193072293806102) (lf 3383707) (lf 3383707)) (lf 954875280517398604)))) (node (node (node (node (lf 1335435) (lf 119855827910746) (lf 1335435) (lf 1335435)) (node (lf 11363446580124630417428) (lf 864785690750517292) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 9076798002144061571270) (lf 1053967664244621408) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3408153) (lf 7231952421693516349462) (lf 3408153) (lf 3408153))) (node (node (lf 12013707411) (lf 105559559241752) (lf 12013707411) (lf 12013707411)) (node (lf 105565935583414) (lf 105559559241780) (lf 105565935583414) (lf 105565935583414)) (node (lf 53332690034775) (lf 7010438362724686807048) (lf 53332690034775) (lf 53332690034775)) (node (lf 3408215) (lf 7231916400593078714404) (lf 3408215) (lf 3408215))) (node (node (lf 981870491076804746) (lf 7822257242551085383708) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 40136939708425) (lf 864793387868880954) (lf 40136939708425) (lf 40136939708425)) (node (lf 1630363545429098570) (lf 6493920523659648335884) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 9328918552) (lf 7305793455477668479024) (lf 9328918552) (lf 9328918552))) (node (node (lf 100066766635142) (lf 119858981978166) (lf 100066766635142) (lf 100066766635142)) (node (lf 53331750395977) (lf 1117004865827602504) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023543) (lf 6789095454835348815892) (lf 2023543) (lf 2023543)) (lf 9328918580))) (node (node (node (lf 9463472261) (lf 1117019160485757030) (lf 9463472261) (lf 9463472261)) (node (lf 105015777091735) (lf 7822284272944942678060) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426882073) (lf 1103489670777962516) (lf 66526426882073) (lf 66526426882073)) (node (lf 3440941) (lf 6051252716781923729434) (lf 3440941) (lf 3440941))) (node (node (lf 117108525670547) (lf 1117009263874179096) (lf 117108525670547) (lf 117108525670547)) (node (lf 14161584323) (lf 116554675683380) (lf 14161584323) (lf 14161584323)) (node (lf 1859683) (lf 7969714090555602108424) (lf 1859683) (lf 1859683)) (node (lf 3424613) (lf 7969903257133114802212) (lf 3424613) (lf 3424613))) (node (node (lf 121506572230797) (lf 8043735265026314502172) (lf 121506572230797) (lf 121506572230797)) (node (lf 120410282221763) (lf 918839882200711232) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906726117) (lf 6272586616372495335436) (lf 15906726117) (lf 15906726117)) (node (lf 1026906486007955484) (lf 7969930289725995352120) (lf 1026906486007955484) (lf 1026906486007955484))) (node (node (lf 26941055131685) (lf 112163071557696) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698602707) (lf 136347495694408) (lf 14698602707) (lf 14698602707)) (node (lf 16577650871) (lf 7969759133148945661972) (lf 16577650871) (lf 16577650871)) (lf 954865384912748602))) (node (node (node (lf 145137145552900) (lf 12482723864) (lf 145137145552900) (lf 145137145552900)) (node (lf 66524279136309) (lf 918828888426643500) (lf 66524279136309) (lf 66524279136309)) (node (lf 14564376788) (lf 1103490772168654896) (lf 14564376788) (lf 14564376788)) (node (lf 3547567) (lf 6789149504627947126816) (lf 3547567) (lf 3547567))) (node (node (lf 963870385950048390) (lf 117658213859356) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 97926090784102505085681668) (lf 837769592691966006) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 195719848542276) (lf 6789194527430081380360) (lf 195719848542276) (lf 195719848542276)) (node (lf 3506547) (lf 7453340380972290916390) (lf 3506547) (lf 3506547))) (node (node (lf 1297089471455658008) (lf 9150638988642703196188) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 1495239061920104516) (lf 7896161332227578953792) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16040943847) (lf 7305658327697637818380) (lf 16040943847) (lf 16040943847)) (lf 13691347020)) (node (node (lf 1062946280693907596) (lf 15704342600) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 121510330785941) (lf 9150611993433217990732) (lf 121510330785941) (lf 121510330785941)) (node (lf 16510730430) (lf 8191327227616722354196) (lf 16510730430) (lf 16510730430)) (lf 1116998270033264704))) (node (node (node (lf 112711552835717) (lf 105557411659800) (lf 112711552835717) (lf 112711552835717)) (node (lf 1414164371814629418) (lf 1116987273641721900) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122610245066907) (lf 5534689829625983565832) (lf 122610245066907) (lf 122610245066907)) (node (lf 3342667) (lf 7305793446681575456800) (lf 3342667) (lf 3342667))) (node (node (lf 48929945329673) (lf 85766739230748) (lf 48929945329673) (lf 48929945329673)) (node (lf 1630279) (lf 9150503894947532996662) (lf 1630279) (lf 1630279)) (node (lf 15504007335) (lf 8781532959386884407304) (lf 15504007335) (lf 15504007335)) (node (lf 1105944) (lf 7453340383171314171946) (lf 1105944) (lf 1105944))) (node (node (lf 15235113123) (lf 589876) (lf 15235113123) (lf 15235113123)) (node (lf 8117504253868195217548) (lf 1035933474257371200) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 679987) (lf 7969876222341210996748) (lf 679987) (lf 679987)) (lf 837764098019508268)) (node (node (lf 1466419) (lf 14362083414) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151174) (lf 9150639019429028773972) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3260681) (lf 6272631657866327261206) (lf 3260681) (lf 3260681)) (lf 1035940073810214988))))) (node (node (node (node (node (lf 548883) (lf 981901276328181844) (lf 548883) (lf 548883)) (node (lf 12550856883) (lf 14630518874) (lf 12550856883) (lf 12550856883)) (node (lf 122610110881991) (lf 1053959967663194198) (lf 122610110881991) (lf 122610110881991)) (node (lf 3260685) (lf 6789149499130388987926) (lf 3260685) (lf 3260685))) (node (node (lf 918828892453707914) (lf 126450682724376) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 105015911211163) (lf 1026920777309929524) (lf 105015911211163) (lf 105015911211163)) (node (lf 999920078253801626) (lf 7010429355525432049672) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3211601) (lf 7969885240535582031904) (lf 3211601) (lf 3211601))) (node (node (lf 84628054252200188107210772) (lf 1035913683047710748) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1468229559387742274) (lf 963870382258569270) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 131407143526599) (lf 8781541966586139164680) (lf 131407143526599) (lf 131407143526599)) (node (lf 102263909990424) (lf 7453376411968333201450) (lf 102263909990424) (lf 102263909990424))) (node (node (lf 10773348923200854310916) (lf 786484) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14027448523) (lf 9150611986836148224064) (lf 14027448523) (lf 14027448523)) (node (lf 2007219) (lf 6124994653782087483412) (lf 2007219) (lf 2007219)) (lf 94567060471852))) (node (node (node (lf 7158066364012550996100) (lf 1117012563684425818) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 34638441930775) (lf 1053936877918650412) (lf 34638441930775) (lf 34638441930775)) (node (lf 9076798001593970114710) (lf 9150621013826612281444) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326235) (lf 7969849206241004863510) (lf 3326235) (lf 3326235))) (node (node (lf 12013756563) (lf 116553870278680) (lf 12013756563) (lf 12013756563)) (node (lf 106115288670369) (lf 112155286896692) (lf 106115288670369) (lf 106115288670369)) (node (lf 14967038159) (lf 7969669054559328321544) (lf 14967038159) (lf 14967038159)) (node (lf 3227993) (lf 7453313358275015016484) (lf 3227993) (lf 3227993))) (node (node (lf 18143888236557) (lf 7527136358968959959068) (lf 18143888236557) (lf 18143888236557)) (node (lf 44535120437257) (lf 981886979388538938) (lf 44535120437257) (lf 44535120437257)) (node (lf 130307900137643) (lf 7453151215494289850380) (lf 130307900137643) (lf 130307900137643)) (node (lf 10470121500) (lf 7305766438277950718008) (lf 10470121500) (lf 10470121500))) (node (node (lf 1400875) (lf 136351656640566) (lf 1400875) (lf 1400875)) (node (lf 14027448525) (lf 1117009263874179144) (lf 14027448525) (lf 14027448525)) (node (lf 7986798647) (lf 6789122476433113088020) (lf 7986798647) (lf 7986798647)) (lf 864791193073483830))) (node (node (node (lf 11074117765) (lf 819740897712504856) (lf 11074117765) (lf 11074117765)) (node (lf 135802505322663) (lf 8486367059599694495788) (lf 135802505322663) (lf 135802505322663)) (node (lf 48933972287513) (lf 1103490770423824406) (lf 48933972287513) (lf 48933972287513)) (node (lf 3424565) (lf 7674566195271317061658) (lf 3424565) (lf 3424565))) (node (node (lf 116558232961156) (lf 126450683084824) (lf 116558232961156) (lf 116558232961156)) (node (lf 14161633475) (lf 1117010363385823284) (lf 14161633475) (lf 14161633475)) (node (lf 15504023779) (lf 7969732104954111623176) (lf 15504023779) (lf 15504023779)) (node (lf 3457383) (lf 6789194543922755797030) (lf 3457383) (lf 3457383))) (node (node (lf 720662262378037388) (lf 8043744272225569259548) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 129207314768067) (lf 1026926274868215872) (lf 129207314768067) (lf 129207314768067)) (node (lf 1941677) (lf 6051252709085342334988) (lf 1941677) (lf 1941677)) (node (lf 1105972) (lf 7674737355146901635140) (lf 1105972) (lf 1105972))) (node (node (lf 1351104630041640972) (lf 125357211287616) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8043744303020015894674) (lf 1117021358502264904) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16711884985) (lf 7969822183543728963604) (lf 16711884985) (lf 16711884985)) (lf 1116994971498381370))) (node (node (node (lf 1122438) (lf 14362001432) (lf 1122438) (lf 1122438)) (node (lf 66524279119897) (lf 8043735273822407524396) (lf 66524279119897) (lf 66524279119897)) (node (lf 1794139) (lf 1103496271069052996) (lf 1794139) (lf 1794139)) (node (lf 3162439) (lf 7453250305681208459296) (lf 3162439) (lf 3162439))) (node (node (lf 48929945346069) (lf 128653330300956) (lf 48929945346069) (lf 48929945346069)) (node (lf 125908377182403) (lf 864791190456238134) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369789605) (lf 7305739390291907379208) (lf 15369789605) (lf 15369789605)) (node (lf 3424633) (lf 7969885243834116915238) (lf 3424633) (lf 3424633))) (node (node (lf 1573025) (lf 112161729380396) (lf 1573025) (lf 1573025)) (node (lf 114912724082829) (lf 8634031095177303195712) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958065) (lf 7674611223571009454092) (lf 1958065) (lf 1958065)) (lf 14630838362)) (node (node (lf 516145) (lf 13690994764) (lf 516145) (lf 516145)) (node (lf 121510330671253) (lf 9150548947436481200212) (lf 121510330671253) (lf 121510330671253)) (node (lf 991297) (lf 7674539171474529533974) (lf 991297) (lf 991297)) (lf 117657073008712)))) (node (node (node (node (lf 1204357) (lf 1035944471856726100) (lf 1204357) (lf 1204357)) (node (lf 12550824083) (lf 15301640288) (lf 12550824083) (lf 12550824083)) (node (lf 135804250415255) (lf 1026940568519573594) (lf 135804250415255) (lf 135804250415255)) (node (lf 3227925) (lf 7674593214670058078230) (lf 3227925) (lf 3227925))) (node (node (lf 13825556614) (lf 100062001020952) (lf 13825556614) (lf 13825556614)) (node (lf 104466155389082) (lf 102261024309300) (lf 104466155389082) (lf 104466155389082)) (node (lf 14832853197) (lf 7969660047360073564168) (lf 14832853197) (lf 14832853197)) (node (lf 3375445) (lf 7231871364596804927524) (lf 3375445) (lf 3375445))) (node (node (lf 1270064574820999186) (lf 819740898920677404) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 963883583311200390) (lf 9150566945342316298294) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1892581) (lf 8781623031379431981064) (lf 1892581) (lf 1892581)) (node (lf 112159514787864) (lf 7969903260431649685546) (lf 112159514787864) (lf 112159514787864))) (node (node (lf 94569074278532) (lf 16643981364) (lf 94569074278532) (lf 94569074278532)) (node (lf 13893198023) (lf 954875276826345544) (lf 13893198023) (lf 13893198023)) (node (lf 1859795) (lf 7305586274501646270484) (lf 1859795) (lf 1859795)) (lf 1053936880133685292))) (node (node (node (lf 2483101701) (lf 128651921014880) (lf 2483101701) (lf 2483101701)) (node (lf 65424633159703) (lf 819749696624312364) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526426882133) (lf 1103483072902791176) (lf 66526426882133) (lf 66526426882133)) (node (lf 3522845) (lf 7969876227838769135638) (lf 3522845) (lf 3522845))) (node (node (lf 29139004497941) (lf 136347495497752) (lf 29139004497941) (lf 29139004497941)) (node (lf 106115221553312) (lf 6443040820) (lf 106115221553312) (lf 106115221553312)) (node (lf 6510338129) (lf 6051252706886319079432) (lf 6510338129) (lf 6510338129)) (node (lf 3473755) (lf 7305766427282834440228) (lf 3473755) (lf 3473755))) (node (node (lf 1279039888305635340) (lf 8633941003393546321948) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12101460473106039078920) (lf 1116994970222919738) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 129207851638955) (lf 8781316788803793485836) (lf 129207851638955) (lf 129207851638955)) (node (lf 864776899422322716) (lf 7674728341350577111096) (lf 864776899422322716) (lf 864776899422322716))) (node (node (lf 129205167022243) (lf 117660227125306) (lf 129205167022243) (lf 129205167022243)) (node (lf 6107603027) (lf 1117010363385823304) (lf 6107603027) (lf 6107603027)) (node (lf 16712130775) (lf 7969714097152671875092) (lf 16712130775) (lf 16712130775)) (lf 954863185889493046))) (node (node (node (lf 13221798021) (lf 85768349646872) (lf 13221798021) (lf 13221798021)) (node (lf 9076653869361651925142) (lf 954857684640268332) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769369) (lf 1103483074781839396) (lf 66526963769369) (lf 66526963769369)) (node (lf 3359031) (lf 7453250302382673575962) (lf 3359031) (lf 3359031))) (node (node (lf 47832447000599) (lf 1117021358502264856) (lf 47832447000599) (lf 47832447000599)) (node (lf 42336097181763) (lf 126450683084852) (lf 42336097181763) (lf 42336097181763)) (node (lf 15772475619) (lf 7453232278088559411208) (lf 15772475619) (lf 15772475619)) (node (lf 3506539) (lf 7305739406784581795878) (lf 3506539) (lf 3506539))) (node (node (lf 990879889489035404) (lf 1026906483659112476) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8634058123378647646346) (lf 7822338327135587500096) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1957999) (lf 7674566187574735667212) (lf 1957999) (lf 1957999)) (node (lf 12483354682) (lf 8781623064364780814404) (lf 12483354682) (lf 12483354682))) (node (node (lf 95119232770189) (lf 13690830920) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933972254741) (lf 9150548943038434689100) (lf 48933972254741) (lf 48933972254741)) (node (lf 1941725) (lf 7969876226739257507860) (lf 1941725) (lf 1941725)) (lf 981890281211904064))) (node (node (node (lf 1663115) (lf 15435874328) (lf 1663115) (lf 1663115)) (node (lf 136352328261814) (lf 8634031084182186917932) (lf 136352328261814) (lf 136352328261814)) (node (lf 1558297154224209946) (lf 1103500669920936016) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3342663) (lf 7305739403486046912544) (lf 3342663) (lf 3342663))) (node (node (lf 31337759301641) (lf 774704902646890524) (lf 31337759301641) (lf 31337759301641)) (node (lf 125908377182341) (lf 918834384642572342) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369543845) (lf 7231979435594699227144) (lf 15369543845) (lf 15369543845)) (node (lf 3539321) (lf 7231916403891613597738) (lf 3539321) (lf 3539321))) (node (node (lf 11476967587) (lf 11543511084) (lf 11476967587) (lf 11476967587)) (node (lf 121509793849485) (lf 8634040102376557953088) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906513073) (lf 7231952416195958210572) (lf 15906513073) (lf 15906513073)) (lf 15301927012)) (node (node (lf 909355) (lf 117661971955796) (lf 909355) (lf 909355)) (node (lf 9003002017000365523092) (lf 1035944469373648980) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3227907) (lf 6789122477532624715798) (lf 3227907) (lf 3227907)) (lf 125353654517832)))) (node (node (node (node (lf 1335431) (lf 981902375839809622) (lf 1335431) (lf 1335431)) (node (lf 31339638464533) (lf 136354743648356) (lf 31339638464533) (lf 31339638464533)) (node (lf 122609976533143) (lf 9150621008329054142554) (lf 122609976533143) (lf 122609976533143)) (node (lf 3227927) (lf 7305703369191469744150) (lf 3227927) (lf 3227927))) (node (node (lf 1812127763) (lf 918839882200645656) (lf 1812127763) (lf 1812127763)) (node (lf 12953575611) (lf 954868679756480564) (lf 12953575611) (lf 12953575611)) (node (lf 14832738461) (lf 6124994647185017716744) (lf 14832738461) (lf 14832738461)) (node (lf 3490133) (lf 7674611236765148987428) (lf 3490133) (lf 3490133))) (node (node (lf 120409073885339) (lf 8633895967397272535068) (lf 120409073885339) (lf 120409073885339)) (node (lf 8486466157489704943750) (lf 1116992771199860790) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16644882660) (lf 6051198665889813790732) (lf 16644882660) (lf 16644882660)) (node (lf 117657073008664) (lf 7305739412282139934768) (lf 117657073008664) (lf 117657073008664))) (node (node (lf 1026915284114751620) (lf 112162400469046) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16040714439) (lf 1026932871938015304) (lf 16040714439) (lf 16040714439)) (node (lf 2040053) (lf 6051225691885624573972) (lf 2040053) (lf 2040053)) (lf 116557561364532))) (node (node (node (lf 4630618117) (lf 1035953267949748324) (lf 4630618117) (lf 4630618117)) (node (lf 101717107957927) (lf 7822257251347178405932) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287348761) (lf 1103472078054785036) (lf 53332287348761) (lf 53332287348761)) (node (lf 3326241) (lf 7969903249436533407766) (lf 3326241) (lf 3326241))) (node (node (lf 83417800140907063963435012) (lf 116554675683352) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 5033746499) (lf 1053954470104891444) (lf 5033746499) (lf 5033746499)) (node (lf 53332287299617) (lf 7231844327605877866504) (lf 53332287299617) (lf 53332287299617)) (node (lf 3514795) (lf 7969876235535350530084) (lf 3514795) (lf 3514795))) (node (node (lf 121506840682651) (lf 8633995046589074866204) (lf 121506840682651) (lf 121506840682651)) (node (lf 1486246156249423938) (lf 963872581281824826) (lf 1486246156249423938) (lf 1486246156249423938)) (node (lf 1062978719843958954) (lf 7969669056758351577100) (lf 1062978719843958954) (lf 1062978719843958954)) (node (lf 981870490002604060) (lf 7969885253729721565240) (lf 981870490002604060) (lf 981870490002604060))) (node (node (lf 8633913990596238000266) (lf 128655343566906) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14698586323) (lf 125351037239368) (lf 14698586323) (lf 14698586323)) (node (lf 2023607) (lf 7305658332095684329492) (lf 2023607) (lf 2023607)) (lf 1035927978913873974))) (node (node (node (lf 1368199) (lf 11543085080) (lf 1368199) (lf 1368199)) (node (lf 1515577) (lf 1116987273641525292) (lf 1515577) (lf 1515577)) (node (lf 103972048137830297449857048) (lf 1103483074916057126) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3473723) (lf 6789140497428692369440) (lf 3473723) (lf 3473723))) (node (node (lf 118209782145171) (lf 105563585773596) (lf 118209782145171) (lf 118209782145171)) (node (lf 55531042054213) (lf 1117018059967332404) (lf 55531042054213) (lf 55531042054213)) (node (lf 15772442787) (lf 7305676339897124077576) (lf 15772442787) (lf 15772442787)) (node (lf 3391859) (lf 8191183122324250886182) (lf 3391859) (lf 3391859))) (node (node (lf 53330676293661) (lf 8634103132980131954716) (lf 53330676293661) (lf 53330676293661)) (node (lf 44535388921869) (lf 8412634137495366893632) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040943823) (lf 7969732107153134878732) (lf 16040943823) (lf 16040943823)) (lf 1105992)) (node (node (lf 130303739076749) (lf 786504) (lf 130303739076749) (lf 130303739076749)) (node (lf 1531272257522401300) (lf 1035940071327137868) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16577716415) (lf 8191246162823429537812) (lf 16577716415) (lf 16577716415)) (lf 1035933476472012864))) (node (node (node (lf 1207006483456303108) (lf 864785690750451736) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 16644571321) (lf 981879283209945132) (lf 16644571321) (lf 16644571321)) (node (lf 122610379350171) (lf 5903588682303826657288) (lf 122610379350171) (lf 122610379350171)) (node (lf 3162443) (lf 8191183119025716002848) (lf 3162443) (lf 3162443))) (node (node (lf 31338296188949) (lf 8633850931400998748188) (lf 31338296188949) (lf 31338296188949)) (node (lf 1026937276495052932) (lf 1116992771199664182) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13208400242012121219142) (lf 7674728314962298044424) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3383707) (lf 7969786166841337839658) (lf 3383707) (lf 3383707))) (node (node (lf 12013854883) (lf 136350985551916) (lf 12013854883) (lf 12013854883)) (node (lf 121509793800333) (lf 8634058116775067467840) (lf 121509793800333) (lf 121509793800333)) (node (lf 974899) (lf 8191183108030599725068) (lf 974899) (lf 974899)) (lf 16644104312)) (node (node (lf 1450033) (lf 128657088397396) (lf 1450033) (lf 1450033)) (node (lf 52232775720983) (lf 9150611997831264501844) (lf 52232775720983) (lf 52232775720983)) (node (lf 3178761) (lf 7969714098252183502870) (lf 3178761) (lf 3178761)) (lf 963882479772155980)))) (node (node (node (node (lf 1597579) (lf 119856096346202) (lf 1597579) (lf 1597579)) (node (lf 1387137825643986964) (lf 918828887084269612) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 8191327264458147414166) (lf 1117018059967332448) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3522841) (lf 7305739397988488773654) (lf 3522841) (lf 3522841))) (node (node (lf 14161191059) (lf 1026926274868150296) (lf 14161191059) (lf 14161191059)) (node (lf 1581121) (lf 1026926274868150324) (lf 1581121) (lf 1581121)) (node (lf 1576312652513886294) (lf 7231799291609604079624) (lf 1576312652513886294) (lf 1576312652513886294)) (node (lf 3424599) (lf 7674638258362913259556) (lf 3424599) (lf 3424599))) (node (node (lf 981886983818403978) (lf 7896044218846057807900) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 48933703852103) (lf 7896071256936496496698) (lf 48933703852103) (lf 48933703852103)) (node (lf 1630363545429098538) (lf 6789068428839538032652) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 126452897726488) (lf 7969876242132420296752) (lf 126452897726488) (lf 126452897726488))) (node (node (lf 126455045701766) (lf 12214599734) (lf 126455045701766) (lf 126455045701766)) (node (lf 1513262256791060552) (lf 963886874261880904) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 8121147495) (lf 7305604288900155785236) (lf 8121147495) (lf 8121147495)) (lf 128652189450292))) (node (node (node (lf 10000343173) (lf 1117021359509012586) (lf 10000343173) (lf 10000343173)) (node (lf 135802102669479) (lf 7896071249239915102252) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287332425) (lf 1103490770289606676) (lf 53332287332425) (lf 53332287332425)) (node (lf 3457325) (lf 6125039693076896153626) (lf 3457325) (lf 3457325))) (node (node (lf 117108525670533) (lf 117654187327512) (lf 117108525670533) (lf 117108525670533)) (node (lf 15235326147) (lf 1026937269984591924) (lf 15235326147) (lf 15235326147)) (node (lf 6913040483) (lf 6789140484234552836104) (lf 6913040483) (lf 6913040483)) (node (lf 3457381) (lf 7969930278730879074340) (lf 3457381) (lf 3457381))) (node (node (lf 88521223348365) (lf 954848889352650780) (lf 88521223348365) (lf 88521223348365)) (node (lf 129206375243971) (lf 954868679756546112) (lf 129206375243971) (lf 129206375243971)) (node (lf 15906726093) (lf 6789095450437302304780) (lf 15906726093) (lf 15906726093)) (node (lf 1026906486276390940) (lf 8781623057767711047736) (lf 1026906486276390940) (lf 1026906486276390940))) (node (node (lf 26941055131661) (lf 116561118134336) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430134467) (lf 1035953265466703944) (lf 14430134467) (lf 14430134467)) (node (lf 2039929) (lf 7305703368091958116372) (lf 2039929) (lf 2039929)) (lf 981886982677020730))) (node (node (node (lf 1188989885655097348) (lf 12885426200) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 35737953558553) (lf 8412634126500250615852) (lf 35737953558553) (lf 35737953558553)) (node (lf 136354006221012) (lf 1103500667773452336) (lf 136354006221012) (lf 136354006221012)) (node (lf 3178821) (lf 7231871362397781671968) (lf 3178821) (lf 3178821))) (node (node (lf 117659959222406) (lf 119857237147676) (lf 117659959222406) (lf 117659959222406)) (node (lf 97926681079912863791333380) (lf 9150422830154240180278) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 195719848542244) (lf 7231916385199915925512) (lf 195719848542244) (lf 195719848542244)) (node (lf 3539315) (lf 8191210143922015158310) (lf 3539315) (lf 3539315))) (node (node (lf 12886220956) (lf 11543150636) (lf 12886220956) (lf 12886220956)) (node (lf 1495237412451287052) (lf 8043735284817523802176) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16040943823) (lf 8191102043237306908684) (lf 16040943823) (lf 16040943823)) (lf 14228185172)) (node (node (lf 1062944631225090188) (lf 16643981384) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 117112149942421) (lf 9150621000632472748108) (lf 117112149942421) (lf 117112149942421)) (node (lf 16510599358) (lf 5903651740395191353366) (lf 16510599358) (lf 16510599358)) (lf 112159514787912))) (node (node (node (lf 112711552966797) (lf 4832264216) (lf 112711552966797) (lf 112711552966797)) (node (lf 1414164371814629402) (lf 9150611975841031946284) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122610245001371) (lf 5682263782215928414216) (lf 122610245001371) (lf 122610245001371)) (node (lf 3440973) (lf 7674728328156437577760) (lf 3440973) (lf 3440973))) (node (node (lf 48932092846101) (lf 954848888547082268) (lf 48932092846101) (lf 48932092846101)) (node (lf 56630687899719) (lf 7896161326730020814902) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040911047) (lf 7453376393276635529224) (lf 16040911047) (lf 16040911047)) (node (lf 1138712) (lf 7305793452179133595690) (lf 1138712) (lf 1138712))) (node (node (lf 8338730055520019054755) (lf 13690830900) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8707800064226900869260) (lf 1053947873035288640) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1666396739890462770) (lf 7674737324360576057356) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 918828891312324652)) (node (node (lf 3691421747) (lf 125358687682646) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151126) (lf 981902372954128470) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326217) (lf 7231862349700968775702) (lf 3326217) (lf 3326217)) (lf 1117004866834595916))))) (node (node (node (node (node (lf 1161964990027153412) (lf 116557293027412) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 12282388643) (lf 125358956118106) (lf 12282388643) (lf 12282388643)) (node (lf 122610110881943) (lf 1117010363385905238) (lf 122610110881943) (lf 122610110881943)) (node (lf 3326221) (lf 7231871356900223533078) (lf 3326221) (lf 3326221))) (node (node (lf 7527046286980775231620) (lf 136347495333912) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 102816351084699) (lf 1116992771199516724) (lf 102816351084699) (lf 102816351084699)) (node (lf 990912328639266970) (lf 7231790284410349322248) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3244369) (lf 7969930276531855818784) (lf 3244369) (lf 3244369))) (node (node (lf 1269787) (lf 1053928081825628188) (lf 1269787) (lf 1269787)) (node (lf 118211393151171) (lf 8412679167994082541622) (lf 118211393151171) (lf 118211393151171)) (node (lf 131407143526567) (lf 7969930263337716285448) (lf 131407143526567) (lf 131407143526567)) (node (lf 9060286488) (lf 7674737340853250474026) (lf 9060286488) (lf 9060286488))) (node (node (lf 10773348927598900822020) (lf 15301640244) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14027448519) (lf 8634112159970596012096) (lf 14027448519) (lf 14027448519)) (node (lf 2023651) (lf 6272568606372032331796) (lf 2023651) (lf 2023651)) (lf 94567328907308))) (node (node (node (lf 1089541) (lf 125353386082400) (lf 1089541) (lf 1089541)) (node (lf 31339772698647) (lf 1116987273641361452) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777753) (lf 9150639028225121796196) (lf 1777753) (lf 1777753)) (node (lf 3375389) (lf 8191210135125922136086) (lf 3375389) (lf 3375389))) (node (node (lf 14161240211) (lf 117653516124184) (lf 14161240211) (lf 14161240211)) (node (lf 106115624272048) (lf 116553870278708) (lf 106115624272048) (lf 106115624272048)) (node (lf 122610177982670) (lf 8191029983444245594120) (lf 122610177982670) (lf 122610177982670)) (node (lf 3277145) (lf 7674674287159932289060) (lf 3277145) (lf 3277145))) (node (node (lf 15944730714125) (lf 864776896805077020) (lf 15944730714125) (lf 15944730714125)) (node (lf 48933166948361) (lf 102261024423994) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407411962059) (lf 7674512144379207122956) (lf 131407411962059) (lf 131407411962059)) (node (lf 774704907143184412) (lf 8191210153817619808312) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 3959791659) (lf 105565599039546) (lf 3959791659) (lf 3959791659)) (node (lf 14027440332) (lf 117654187327560) (lf 14027440332) (lf 14027440332)) (node (lf 7986667575) (lf 7231844334202947633172) (lf 7986667575) (lf 7986667575)) (lf 100064618414134))) (node (node (node (lf 13221601413) (lf 864776894657298456) (lf 13221601413) (lf 13221601413)) (node (lf 135802505322647) (lf 8633941012189639344172) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426865689) (lf 1103500666028621846) (lf 66526426865689) (lf 66526426865689)) (node (lf 3473717) (lf 7969714100451206758426) (lf 3473717) (lf 3473717))) (node (node (lf 954848892909928580) (lf 136347495694360) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 15235375299) (lf 119853210615860) (lf 15235375299) (lf 15235375299)) (node (lf 15772459235) (lf 6789149491433807593480) (lf 15772459235) (lf 15772459235)) (node (lf 3359083) (lf 7453277330577507614758) (lf 3359083) (lf 3359083))) (node (node (lf 990879889489084564) (lf 9150548916650155622428) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8043708269824413548682) (lf 1035933474257174592) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906676941) (lf 6272613637970259607564) (lf 15906676941) (lf 15906676941)) (node (lf 1138740) (lf 7969885260326791331908) (lf 1138740) (lf 1138740))) (node (node (lf 97318390292645) (lf 126456722931776) (lf 97318390292645) (lf 97318390292645)) (node (lf 1744981) (lf 954875277631717452) (lf 1744981) (lf 1744981)) (node (lf 1121531563521802424) (lf 7969849205141493235732) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 105562176553024))) (node (node (node (lf 1155211) (lf 14630469656) (lf 1155211) (lf 1155211)) (node (lf 66524816023577) (lf 954857685445673004) (lf 66524816023577) (lf 66524816023577)) (node (lf 52232909840411) (lf 1103500669115629636) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211591) (lf 7674611234566125731872) (lf 3211591) (lf 3211591))) (node (node (lf 18143619768329) (lf 136349911810076) (lf 18143619768329) (lf 18143619768329)) (node (lf 125908377247941) (lf 8412580088802280210486) (lf 125908377247941) (lf 125908377247941)) (node (lf 125909316706469) (lf 7453313342881852227592) (lf 125909316706469) (lf 125909316706469)) (node (lf 3449251) (lf 8781559997477323096102) (lf 3449251) (lf 3449251))) (node (node (lf 2617548835) (lf 116559775957036) (lf 2617548835) (lf 2617548835)) (node (lf 121509793849541) (lf 9150539929242110165056) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040730801) (lf 7969759128750899150860) (lf 16040730801) (lf 16040730801)) (lf 14630871130)) (node (node (lf 909361) (lf 125358016593996) (lf 909361) (lf 909361)) (node (lf 9003002018649834406084) (lf 981901273442500692) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 794689) (lf 8191048005539336503318) (lf 794689) (lf 794689)) (lf 119856096297032)))) (node (node (node (node (lf 1335429) (lf 1053958870366240852) (lf 1335429) (lf 1335429)) (node (lf 837769598262853778) (lf 15435874400) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 122609976631495) (lf 1053962166686449754) (lf 122609976631495) (lf 122609976631495)) (node (lf 3277077) (lf 7969741119849947774998) (lf 3277077) (lf 3277077))) (node (node (lf 1204243) (lf 1116992771199516696) (lf 1204243) (lf 1204243)) (node (lf 102816283967642) (lf 1116994970222805044) (lf 102816283967642) (lf 102816283967642)) (node (lf 14832853149) (lf 5682272789415183171592) (lf 14832853149) (lf 14832853149)) (node (lf 3391829) (lf 6789167521225479897124) (lf 3391829) (lf 3391829))) (node (node (lf 1270064576834265106) (lf 7527091322972686172188) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 1035941177349128326) (lf 1026920777310273590) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16711999717) (lf 5534689831825006821388) (lf 16711999717) (lf 16711999717)) (node (lf 116557292929048) (lf 8191264189316566958122) (lf 116557292929048) (lf 116557292929048))) (node (node (lf 125355869642914) (lf 102266795671606) (lf 125355869642914) (lf 125355869642914)) (node (lf 14966972619) (lf 963882476215304264) (lf 14966972619) (lf 14966972619)) (node (lf 1859763) (lf 7969669061156398088212) (lf 1859763) (lf 1859763)) (lf 1116987274916986924))) (node (node (node (lf 4630585349) (lf 128652189450336) (lf 4630585349) (lf 4630585349)) (node (lf 93696104730989123407855638) (lf 8412535047308448284716) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106603545) (lf 1103490769484300296) (lf 48934106603545) (lf 48934106603545)) (node (lf 3211553) (lf 7674737329858134196246) (lf 3211553) (lf 3211553))) (node (node (lf 46731190542357) (lf 963882476215304216) (lf 46731190542357) (lf 46731190542357)) (node (lf 1597507) (lf 125351037042740) (lf 1597507) (lf 1597507)) (node (lf 53332689952801) (lf 6125039683181291503624) (lf 53332689952801) (lf 53332689952801)) (node (lf 3490139) (lf 7305793448880598712356) (lf 3490139) (lf 3490139))) (node (node (lf 1279038238836817932) (lf 9150449837458353291292) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1663051) (lf 9150503897146556252218) (lf 1663051) (lf 1663051)) (node (lf 1071986469458690250) (lf 5682272791614206427148) (lf 1071986469458690250) (lf 1071986469458690250)) (node (lf 954848892238331932) (lf 7969876246530466807864) (lf 954848892238331932) (lf 954848892238331932))) (node (node (lf 837764100167843978) (lf 119859250413626) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 6107619411) (lf 119853210615880) (lf 6107619411) (lf 6107619411)) (node (lf 16712130743) (lf 7969732111551181389844) (lf 16712130743) (lf 16712130743)) (lf 981884783653765174))) (node (node (node (lf 7231862348606289805445) (lf 1026906483658555416) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 9076626847213796245654) (lf 963864884029227052) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426767385) (lf 1103489671851704356) (lf 66526426767385) (lf 66526426767385)) (node (lf 3522871) (lf 8191183115727181119514) (lf 3522871) (lf 3522871))) (node (node (lf 47832446984211) (lf 94568469331996) (lf 47832446984211) (lf 47832446984211)) (node (lf 55531042021443) (lf 128649974775860) (lf 55531042021443) (lf 55531042021443)) (node (lf 15504007363) (lf 7969741112153366380552) (lf 15504007363) (lf 15504007363)) (node (lf 3285391) (lf 7453313359374526644262) (lf 3285391) (lf 3285391))) (node (node (lf 1318945) (lf 1035913683048071196) (lf 1318945) (lf 1318945)) (node (lf 8634058124478159274122) (lf 7896125303430559924288) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449960551) (lf 7969714092754625363980) (lf 7449960551) (lf 7449960551)) (node (lf 12483387450) (lf 7969930297422576746566) (lf 12483387450) (lf 12483387450))) (node (node (lf 130303739125901) (lf 14227767368) (lf 130303739125901) (lf 130303739125901)) (node (lf 1531272257522516036) (lf 981896875395989580) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 16376496348) (lf 8781532965983954173972) (lf 16376496348) (lf 16376496348)) (lf 105562445185088))) (node (node (node (lf 1155085) (lf 15704342552) (lf 1155085) (lf 1155085)) (node (lf 136352328261814) (lf 9150539918246993887276) (lf 136352328261814) (lf 136352328261814)) (node (lf 1558295504352788506) (lf 5460866824533992112136) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3408201) (lf 7453313356075991760928) (lf 3408201) (lf 3408201))) (node (node (lf 48929945346057) (lf 7527046286976412385308) (lf 48929945346057) (lf 48929945346057)) (node (lf 1026937276964839618) (lf 954863182198407222) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 9003074083391570215076) (lf 7305766411889671651336) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3187075) (lf 7305703380186586021930) (lf 3187075) (lf 3187075))) (node (node (lf 12013838499) (lf 125355869110316) (lf 12013838499) (lf 12013838499)) (node (lf 121510062301381) (lf 9150548936441364922432) (lf 121510062301381) (lf 121510062301381)) (node (lf 1712305) (lf 7453313345080875483148) (lf 1712305) (lf 1712305)) (lf 15301959780)) (node (node (lf 516135) (lf 14227865684) (lf 516135) (lf 516135)) (node (lf 9003002018649834291348) (lf 1053958868151566420) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3260675) (lf 7231844335302459260950) (lf 3260675) (lf 3260675)) (lf 128652189450312)))) (node (node (node (node (lf 1597575) (lf 117656804655190) (lf 1597575) (lf 1597575)) (node (lf 1387139475112869924) (lf 136354877866086) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 135804653068439) (lf 9150639022727563657306) (lf 135804653068439) (lf 135804653068439)) (node (lf 3277079) (lf 7674638250666331865110) (lf 3277079) (lf 3277079))) (node (node (lf 10134659219) (lf 954868679756480536) (lf 10134659219) (lf 10134659219)) (node (lf 12953575607) (lf 963875879145439284) (lf 12953575607) (lf 12953575607)) (node (lf 995415378645057692) (lf 6493929528659879837704) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 3539285) (lf 7969759141945038684196) (lf 3539285) (lf 3539285))) (node (node (lf 120409073868947) (lf 9150404801462079504412) (lf 120409073868947) (lf 120409073868947)) (node (lf 44535120453701) (lf 9150611981338590085174) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925227) (lf 6124985642184786214924) (lf 1925227) (lf 1925227)) (node (lf 119856096296984) (lf 8191183127821809025072) (lf 119856096296984) (lf 119856096296984))) (node (node (lf 125355869642884) (lf 116560447045686) (lf 125355869642884) (lf 125355869642884)) (node (lf 16040845519) (lf 1035940071326974024) (lf 16040845519) (lf 16040845519)) (node (lf 2007269) (lf 6125012668180596998164) (lf 2007269) (lf 2007269)) (lf 117657073008692))) (node (node (node (lf 2483200005) (lf 1117018060974129252) (lf 2483200005) (lf 2483200005)) (node (lf 101717107957911) (lf 864785691287486508) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426882121) (lf 1103490769752735756) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195173) (lf 7969930271034297679894) (lf 3195173) (lf 3195173))) (node (node (lf 83418980732527781374738436) (lf 1026937269984591896) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 13356277955) (lf 1117004865827602484) (lf 13356277955) (lf 13356277955)) (node (lf 6510223393) (lf 7305631303900850290696) (lf 6510223393) (lf 6510223393)) (node (lf 3375461) (lf 7674737337554715590692) (lf 3375461) (lf 3375461))) (node (node (lf 86322065875085) (lf 9150503880653881835548) (lf 86322065875085) (lf 86322065875085)) (node (lf 120410416455883) (lf 1053944574500405306) (lf 120410416455883) (lf 120410416455883)) (node (lf 1071985919098699946) (lf 8191029985643268849676) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 85770967449628) (lf 8781541992974418231352) (lf 85770967449628) (lf 85770967449628))) (node (node (lf 1053944578863022218) (lf 136351925076026) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14295916739) (lf 126450683084872) (lf 14295916739) (lf 14295916739)) (node (lf 16577781975) (lf 7453232284685629177876) (lf 16577781975) (lf 16577781975)) (lf 1053942377691824182))) (node (node (node (lf 1630343) (lf 426008) (lf 1630343) (lf 1630343)) (node (lf 35737953558581) (lf 7822338316140471222316) (lf 35737953558581) (lf 35737953558581)) (node (lf 136903762043093) (lf 1103490771497566246) (lf 136903762043093) (lf 136903762043093)) (node (lf 3506491) (lf 7305649331493499338784) (lf 3506491) (lf 3506491))) (node (node (lf 100065692762246) (lf 10469572636) (lf 100065692762246) (lf 100065692762246)) (node (lf 55531042086981) (lf 1053968763756265524) (lf 55531042086981) (lf 55531042086981)) (node (lf 8634112179769926238370) (lf 7453250292487068925960) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3424627) (lf 8781478932684030279718) (lf 3424627) (lf 3424627))) (node (node (lf 53330676293657) (lf 9150611967044938924060) (lf 53330676293657) (lf 53330676293657)) (node (lf 42336231399437) (lf 8633995066380284166208) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958119) (lf 6789149493632830849036) (lf 1958119) (lf 1958119)) (lf 1138760)) (node (node (lf 792728653582860428) (lf 15301640264) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 119311307530437) (lf 1053954470105055308) (lf 119311307530437) (lf 119311307530437)) (node (lf 16040845503) (lf 8781541973183208931348) (lf 16040845503) (lf 16040845503)) (lf 1053947874981527616))) (node (node (node (lf 1207006484530044932) (lf 954857684640038936) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 1531963) (lf 9150566939844758159404) (lf 1531963) (lf 1531963)) (node (lf 121510733373595) (lf 6789032397843495747592) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195211) (lf 8781478929385495396384) (lf 3195211) (lf 3195211))) (node (node (lf 48930482233365) (lf 9150359765465805717532) (lf 48930482233365) (lf 48930482233365)) (node (lf 8412670172895966150788) (lf 918834385984782390) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13208400238163494748198) (lf 7969876220142187741192) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 85770966892568) (lf 7453313361573549899818) (lf 85770966892568) (lf 85770966892568))) (node (node (lf 15235080355) (lf 12214255668) (lf 15235080355) (lf 15235080355)) (node (lf 130305886822541) (lf 9150566950839874437184) (lf 130305886822541) (lf 130305886822541)) (node (lf 811091) (lf 7305793435686459179020) (lf 811091) (lf 811091)) (lf 16644137080)) (node (node (lf 12953460909) (lf 136353669906516) (lf 12953460909) (lf 12953460909)) (node (lf 48934106488855) (lf 8634112170965712289876) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211529) (lf 8191075027137100775446) (lf 3211529) (lf 3211529)) (lf 112159514951756)))) (node (node (node (node (lf 1335443) (lf 1026940571136852058) (lf 1335443) (lf 1335443)) (node (lf 1387139475112755220) (lf 954857684640104492) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 9076798002144061571222) (lf 1053968763756265568) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3162395) (lf 7674674279463350894614) (lf 3162395) (lf 3162395))) (node (node (lf 10403111059) (lf 1053947873035026456) (lf 10403111059) (lf 10403111059)) (node (lf 106115691389105) (lf 1035933474257109044) (lf 106115691389105) (lf 106115691389105)) (node (lf 122610245099727) (lf 7305586267904576503816) (lf 122610245099727) (lf 122610245099727)) (node (lf 3490135) (lf 7969786163542802956324) (lf 3490135) (lf 3490135))) (node (node (lf 981886983751221386) (lf 837755299040804892) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 44535120453641) (lf 8412580091001303466042) (lf 44535120453641) (lf 44535120453641)) (node (lf 1630363545428901930) (lf 7010429357724455305228) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 128652189450264) (lf 7674737344151785357360) (lf 128652189450264) (lf 128652189450264))) (node (node (lf 1035927981061849222) (lf 125356540198966) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 184723389907016) (lf 116554675683400) (lf 184723389907016) (lf 184723389907016)) (node (lf 8121147479) (lf 7674539170375017906196) (lf 8121147479) (lf 8121147479)) (lf 136348502523956))) (node (node (node (lf 11074084997) (lf 1117021359777448042) (lf 11074084997) (lf 11074084997)) (node (lf 105015642841255) (lf 8043645201829859950636) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526963769429) (lf 1103500665894404116) (lf 66526963769429) (lf 66526963769429)) (node (lf 3522861) (lf 6272613645666841002010) (lf 3522861) (lf 3522861))) (node (node (lf 85771907383428) (lf 1117010363385823256) (lf 85771907383428) (lf 85771907383428)) (node (lf 13624729795) (lf 1035944469373550644) (lf 13624729795) (lf 13624729795)) (node (lf 7181475939) (lf 7231862342004387381256) (lf 7181475939) (lf 7181475939)) (node (lf 3506533) (lf 8781623046772594769956) (lf 3506533) (lf 3506533))) (node (node (lf 121506840682645) (lf 8412670146501176623132) (lf 121506840682645) (lf 121506840682645)) (node (lf 129207314784459) (lf 963875879145504832) (lf 129207314784459) (lf 129207314784459)) (node (lf 15906726061) (lf 7305604284502109274124) (lf 15906726061) (lf 15906726061)) (node (lf 1053928084040663068) (lf 7305793463174249873470) (lf 1053928084040663068) (lf 1053928084040663068))) (node (node (lf 24741897609229) (lf 117660629778496) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430134419) (lf 1053967664244621384) (lf 14430134419) (lf 14430134419)) (node (lf 1693419988264353848) (lf 7969786154746709934100) (lf 1693419988264353848) (lf 1693419988264353848)) (lf 102263910301754))) (node (node (node (lf 145140366778372) (lf 589848) (lf 145140366778372) (lf 145140366778372)) (node (lf 66524279136281) (lf 8633995055385167888428) (lf 66524279136281) (lf 66524279136281)) (node (lf 136354006221012) (lf 1103490772705525816) (lf 136354006221012) (lf 136354006221012)) (node (lf 3195205) (lf 7305658338692754096160) (lf 3195205) (lf 3195205))) (node (node (lf 18143619768341) (lf 10469769244) (lf 18143619768341) (lf 18143619768341)) (node (lf 97926681115943860034904068) (lf 7527136373262611120182) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1603336999258325028) (lf 7305703361494888349704) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3252619) (lf 7305793449980110340134) (lf 3252619) (lf 3252619))) (node (node (lf 1319068) (lf 100067101294636) (lf 1319068) (lf 1319068)) (node (lf 1495239061920055308) (lf 954868680561950784) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1958125) (lf 6789167508031340363788) (lf 1958125) (lf 1958125)) (lf 14228217940)) (node (node (lf 1062946280693858444) (lf 116561923440716) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 121510599237829) (lf 9150639015030982262860) (lf 121510599237829) (lf 121510599237829)) (node (lf 15973728446) (lf 6051225692985136201750) (lf 15973728446) (lf 15973728446)) (lf 116557292929096))) (node (node (node (lf 774704907278172292) (lf 116553870114840) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1414162721943142426) (lf 9150638997438796218412) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 120410684874907) (lf 5903624711100845686792) (lf 120410684874907) (lf 120410684874907)) (node (lf 3457357) (lf 7969876233336327274528) (lf 3457357) (lf 3457357))) (node (node (lf 31338296188937) (lf 963856087936040988) (lf 31338296188937) (lf 31338296188937)) (node (lf 1468220762355195970) (lf 954863183003811894) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 16040911015) (lf 7674737322161552801800) (lf 16040911015) (lf 16040911015)) (node (lf 94567328481304) (lf 7453367404769078444074) (lf 94567328481304) (lf 94567328481304))) (node (node (lf 1351717) (lf 14227767348) (lf 1351717) (lf 1351717)) (node (lf 8707854109071898132620) (lf 1116998268757999680) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023669) (lf 7969885229540465754124) (lf 2023669) (lf 2023669)) (lf 954857688331354156)) (node (node (lf 3959857203) (lf 126458199326806) (lf 3959857203) (lf 3959857203)) (node (lf 122610110882003) (lf 9150566962934502342742) (lf 122610110882003) (lf 122610110882003)) (node (lf 3178765) (lf 7305649325995941199894) (lf 3178765) (lf 3178765)) (lf 1117004867103031372))))) (node (node (node (node (node (lf 1106053) (lf 116557561462868) (lf 1106053) (lf 1106053)) (node (lf 12282388627) (lf 126458467762266) (lf 12282388627) (lf 12282388627)) (node (lf 135804250415303) (lf 9150611998930776129622) (lf 135804250415303) (lf 135804250415303)) (node (lf 3178773) (lf 7305658333195195957270) (lf 3178773) (lf 3178773))) (node (node (lf 1695883) (lf 864791188308672536) (lf 1695883) (lf 1695883)) (node (lf 104466155454634) (lf 864793387331960884) (lf 104466155454634) (lf 104466155454634)) (node (lf 999919527894007962) (lf 7305577260705321746440) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260753) (lf 8191327234213792120864) (lf 3260753) (lf 3260753))) (node (node (lf 50031738724379) (lf 1116978477548339228) (lf 50031738724379) (lf 50031738724379)) (node (lf 127008023044291) (lf 9150548930943806783542) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407143297191) (lf 8191291192222633558024) (lf 131407143297191) (lf 131407143297191)) (node (lf 9328721944) (lf 7969885246033140170794) (lf 9328721944) (lf 9328721944))) (node (node (lf 125905692565667) (lf 15435874356) (lf 125905692565667) (lf 125905692565667)) (node (lf 14966989007) (lf 9150620994035402981440) (lf 14966989007) (lf 14966989007)) (node (lf 2023635) (lf 6789077440436839301140) (lf 2023635) (lf 2023635)) (lf 1026915282369413164))) (node (node (node (lf 872488965) (lf 125353654517856) (lf 872488965) (lf 872488965)) (node (lf 30239992635415) (lf 7084369473998944649260) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287348821) (lf 1103464381204840456) (lf 53332287348821) (lf 53332287348821)) (node (lf 3440925) (lf 7305793441184017317910) (lf 3440925) (lf 3440925))) (node (node (lf 7748434236364146507923) (lf 6443040792) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115624272032) (lf 117653516124212) (lf 106115624272032) (lf 106115624272032)) (node (lf 53332690018385) (lf 8781325793804024987656) (lf 53332690018385) (lf 53332690018385)) (node (lf 3359067) (lf 7969822192339821985828) (lf 3359067) (lf 3359067))) (node (node (lf 18143888187405) (lf 8412580074508629049372) (lf 18143888187405) (lf 18143888187405)) (node (lf 48933703852041) (lf 1026922976333332538) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407411962027) (lf 7969660049559096819724) (lf 131407411962027) (lf 131407411962027)) (node (lf 85771235524636) (lf 7305793459875714990136) (lf 85771235524636) (lf 85771235524636))) (node (node (lf 58827831877675) (lf 12482838586) (lf 58827831877675) (lf 58827831877675)) (node (lf 1728595) (lf 1026938369496236104) (lf 1728595) (lf 1728595)) (node (lf 2040055) (lf 7305631310497920057364) (lf 2040055) (lf 2040055)) (lf 918834388870463542))) (node (node (node (lf 11074183301) (lf 85766739034136) (lf 11074183301) (lf 11074183301)) (node (lf 7010591510958326464662) (lf 9150449846254446313516) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769417) (lf 1103490770692259866) (lf 66526963769417) (lf 66526963769417)) (node (lf 3506485) (lf 6789149501329412243482) (lf 3506485) (lf 3506485))) (node (node (lf 116558702747780) (lf 1053967664244621336) (lf 116558702747780) (lf 116558702747780)) (node (lf 8338874188302428700867) (lf 1117012562409111604) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369789635) (lf 7231871349203642138632) (lf 15369789635) (lf 15369789635)) (node (lf 3441003) (lf 7010591501604692099110) (lf 3441003) (lf 3441003))) (node (node (lf 990879889489084556) (lf 8486484144393913319452) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8634004080183119200394) (lf 1053947873035092032) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906676909) (lf 6789122472035066576908) (lf 15906676909) (lf 15906676909)) (node (lf 12214919222) (lf 8781541999571487998020) (lf 12214919222) (lf 12214919222))) (node (node (lf 97318390292621) (lf 128655746220096) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933972369477) (lf 9150539935839179931724) (lf 48933972369477) (lf 48933972369477)) (node (lf 2007277) (lf 7305793440084505690132) (lf 2007277) (lf 2007277)) (lf 954868683179196480))) (node (node (node (lf 1269899) (lf 786456) (lf 1269899) (lf 1269899)) (node (lf 136902151184567) (lf 8412670155297269645356) (lf 136902151184567) (lf 136902151184567)) (node (lf 1558297154224275530) (lf 1103496271203270726) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227975) (lf 7305703374689027883040) (lf 3227975) (lf 3227975))) (node (node (lf 31338296188951) (lf 774704901304713244) (lf 31338296188951) (lf 31338296188951)) (node (lf 117111747289221) (lf 8633941017687197483062) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676933) (lf 7674674271766769500168) (lf 15906676933) (lf 15906676933)) (node (lf 3473785) (lf 7969930279830390702118) (lf 3473785) (lf 3473785))) (node (node (lf 2886000675) (lf 117659287601196) (lf 2886000675) (lf 2886000675)) (node (lf 130305886871749) (lf 963875879816708160) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941713) (lf 6789194529629104635916) (lf 1941713) (lf 1941713)) (lf 1106016)) (node (node (lf 352295) (lf 126457528238156) (lf 352295) (lf 352295)) (node (lf 9003002018649834406036) (lf 9150566961834990714964) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3162371) (lf 6051252714582900473878) (lf 3162371) (lf 3162371)) (lf 9060483144)))) (node (node (node (node (lf 1597573) (lf 1117009264881107028) (lf 1597573) (lf 1597573)) (node (lf 31339638579221) (lf 15704342624) (lf 31339638579221) (lf 31339638579221)) (node (lf 122609976631447) (lf 1117012562409160794) (lf 122609976631447) (lf 122609976631447)) (node (lf 3162391) (lf 7453250300183650320406) (lf 3162391) (lf 3162391))) (node (node (lf 1543675923) (lf 102259413696536) (lf 1543675923) (lf 1543675923)) (node (lf 1564735) (lf 105557948629044) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 5903633718300100444168) (lf 14832804045) (lf 14832804045)) (node (lf 3424597) (lf 7231889378995314442276) (lf 3424597) (lf 3424597))) (node (node (lf 102814874558611) (lf 819740900531290140) (lf 102814874558611) (lf 102814874558611)) (node (lf 1035945575395639430) (lf 1035927976699232310) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2040039) (lf 5682263784414951669772) (lf 2040039) (lf 2040039)) (node (lf 116557561364504) (lf 8781559999676346351658) (lf 116557561364504) (lf 116557561364504))) (node (node (lf 1026915284114751620) (lf 105565330604086) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16040714443) (lf 981896874993221704) (lf 16040714443) (lf 16040714443)) (node (lf 1728691) (lf 8191029990041315360788) (lf 1728691) (lf 1728691)) (lf 100064886702132))) (node (node (node (lf 1409392645) (lf 136348502524000) (lf 1409392645) (lf 1409392645)) (node (lf 93696104703966975552176150) (lf 9150404810258172526636) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 53332287348809) (lf 1103500665089097736) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244321) (lf 7969885235038023893014) (lf 3244321) (lf 3244321))) (node (node (lf 46732801155093) (lf 1117004865827602456) (lf 46732801155093) (lf 46732801155093)) (node (lf 4765294659) (lf 136347495497780) (lf 4765294659) (lf 4765294659)) (node (lf 6510338081) (lf 6789122469836043321352) (lf 6510338081) (lf 6510338081)) (node (lf 3277151) (lf 7453367401470543560740) (lf 3277151) (lf 3277151))) (node (node (lf 88521223397525) (lf 85768350007324) (lf 88521223397525) (lf 88521223397525)) (node (lf 58829979623499) (lf 7896161328929044070458) (lf 58829979623499) (lf 58829979623499)) (node (lf 1071986469458690218) (lf 7231799293808627335180) (lf 1071986469458690218) (lf 1071986469458690218)) (node (lf 963856091493089308) (lf 7453376419664914595896) (lf 963856091493089308) (lf 963856091493089308))) (node (node (lf 1053936882281627786) (lf 12483035194) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 5839151171) (lf 1026940568519524424) (lf 5839151171) (lf 5839151171)) (node (lf 2023655) (lf 6789149498030877360148) (lf 2023655) (lf 2023655)) (lf 100064618610742))) (node (node (node (lf 1122439) (lf 1035913683047514136) (lf 1122439) (lf 1122439)) (node (lf 9076653869361651826838) (lf 94564443029548) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103971162662587912732344344) (lf 1103496268921569316) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3359035) (lf 7305793443383040573466) (lf 3359035) (lf 3359035))) (node (node (lf 1252030384833749010) (lf 10469408796) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 46734412161093) (lf 136347495694388) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007331) (lf 6494019600652427411464) (lf 15504007331) (lf 15504007331)) (node (lf 3482023) (lf 7674674288259443916838) (lf 3482023) (lf 3482023))) (node (node (lf 35736342732825) (lf 1053928081825988636) (lf 35736342732825) (lf 35736342732825)) (node (lf 1679437) (lf 8043699256020504772672) (lf 1679437) (lf 1679437)) (node (lf 16040943847) (lf 6789140486433576091660) (lf 16040943847) (lf 16040943847)) (node (lf 12886007872) (lf 8191327255104513048646) (lf 12886007872) (lf 12886007872))) (node (node (lf 97318390243469) (lf 14362001480) (lf 97318390243469) (lf 97318390243469)) (node (lf 1531272257522515988) (lf 9150566957436944203852) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16577847519) (lf 7674737328758622568468) (lf 16577847519) (lf 16577847519)) (lf 1026926277217255488))) (node (node (node (lf 42334217805837) (lf 16643981336) (lf 42334217805837) (lf 42334217805837)) (node (lf 16644513974) (lf 963864884700430380) (lf 16644513974) (lf 16644513974)) (node (lf 122610379350227) (lf 5534653800828964536328) (lf 122610379350227) (lf 122610379350227)) (node (lf 3457353) (lf 7674674284960909033504) (lf 3457353) (lf 3457353))) (node (node (lf 48932092846103) (lf 7822194192156302082076) (lf 48932092846103) (lf 48932092846103)) (node (lf 954875284410613892) (lf 100062001168438) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1892455) (lf 7969849198544423469064) (lf 1892455) (lf 1892455)) (node (lf 3219847) (lf 7453277332776530870314) (lf 3219847) (lf 3219847))) (node (node (lf 15235063971) (lf 126455380754476) (lf 15235063971) (lf 15235063971)) (node (lf 114912724033677) (lf 981890278326222912) (lf 114912724033677) (lf 114912724033677)) (node (lf 130857723101360) (lf 7674674273965792755724) (lf 130857723101360) (lf 130857723101360)) (lf 15436144742)) (node (node (lf 909351) (lf 125358553464916) (lf 909351) (lf 909351)) (node (lf 1761367) (lf 1117009263874277460) (lf 1761367) (lf 1761367)) (node (lf 3547567) (lf 7305631311597431685142) (lf 3547567) (lf 3547567)) (lf 136348770959432)))) (node (node (node (node (lf 1204363) (lf 117657073090646) (lf 1204363) (lf 1204363)) (node (lf 1387139475112869908) (lf 136355146301546) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 135804116066455) (lf 1035953265466703968) (lf 135804116066455) (lf 135804116066455)) (node (lf 3326231) (lf 7969786155846221561878) (lf 3326231) (lf 3326231))) (node (node (lf 10403094675) (lf 981890277923356696) (lf 10403094675) (lf 10403094675)) (node (lf 12819325111) (lf 981890277923356724) (lf 12819325111) (lf 12819325111)) (node (lf 1826911) (lf 6789077433839769534472) (lf 1826911) (lf 1826911)) (node (lf 3359063) (lf 6789194542823244169252) (lf 3359063) (lf 3359063))) (node (node (lf 837755303000948874) (lf 837755297430192156) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 48933166964805) (lf 9150639002936354357302) (lf 48933166964805) (lf 48933166964805)) (node (lf 61030076604459) (lf 6272559594774731063308) (lf 61030076604459) (lf 61030076604459)) (node (lf 9060483096) (lf 7305766433879904206896) (lf 9060483096) (lf 9060483096))) (node (node (lf 6912663591) (lf 117659958689846) (lf 6912663591) (lf 6912663591)) (node (lf 1712209) (lf 1053954470104891464) (lf 1712209) (lf 1712209)) (node (lf 2007253) (lf 6272586620770541846548) (lf 2007253) (lf 2007253)) (lf 9060483124))) (node (node (node (lf 4630683653) (lf 1117018061242564708) (lf 4630683653) (lf 4630683653)) (node (lf 105015777091751) (lf 7527136367765052981292) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106505241) (lf 1103500665357533196) (lf 48934106505241) (lf 48934106505241)) (node (lf 3375405) (lf 8191327228716233981974) (lf 3375405) (lf 3375405))) (node (node (lf 83418980840614172431630340) (lf 1035944469373550616) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 13624713411) (lf 963886874261880884) (lf 13624713411) (lf 13624713411)) (node (lf 12986944728738332016672) (lf 7674566185375712411656) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3391845) (lf 7969885242734605287460) (lf 3391845) (lf 3391845))) (node (node (lf 121506572230805) (lf 7896161312436369653788) (lf 121506572230805) (lf 121506572230805)) (node (lf 129206509478091) (lf 8634103149472806371386) (lf 129206509478091) (lf 129206509478091)) (node (lf 1941739) (lf 6125012663782550487052) (lf 1941739) (lf 1941739)) (node (lf 85771235885084) (lf 7674755362948341383224) (lf 85771235885084) (lf 85771235885084))) (node (node (lf 1417261) (lf 12885491776) (lf 1417261) (lf 1417261)) (node (lf 14295916691) (lf 128649974775880) (lf 14295916691) (lf 14295916691)) (node (lf 16577781943) (lf 7453250299084138692628) (lf 16577781943) (lf 16577781943)) (lf 918836587893719098))) (node (node (node (lf 1122313) (lf 12214255640) (lf 1122313) (lf 1122313)) (node (lf 31339772813337) (lf 7896125292435443646508) (lf 31339772813337) (lf 31339772813337)) (node (lf 136354006221012) (lf 1103492970789290026) (lf 136354006221012) (lf 136354006221012)) (node (lf 3350935) (lf 7969732118148251156512) (lf 3350935) (lf 3350935))) (node (node (lf 117657878806662) (lf 116558702215196) (lf 117657878806662) (lf 117657878806662)) (node (lf 55531042021381) (lf 1117021358502264884) (lf 55531042021381) (lf 55531042021381)) (node (lf 1876069) (lf 7969759126551875895304) (lf 1876069) (lf 1876069)) (node (lf 3473779) (lf 7305766428382346068006) (lf 3473779) (lf 3473779))) (node (node (lf 1297071879269613592) (lf 8634112140179386712092) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 44535388872717) (lf 9150503900445091135552) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958095) (lf 7231871351402665394188) (lf 1958095) (lf 1958095)) (lf 13691314252)) (node (node (lf 1062946280693907620) (lf 15435874376) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 119311307530389) (lf 1117004865827766348) (lf 119311307530389) (lf 119311307530389)) (node (lf 16510730462) (lf 7969930269934786052116) (lf 16510730462) (lf 16510730462)) (lf 1116998269764829248))) (node (node (node (lf 95118293049477) (lf 94564442800152) (lf 95118293049477) (lf 95118293049477)) (node (lf 34638576050203) (lf 1053936877919010860) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245066955) (lf 7305541231908302716936) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244363) (lf 7305766425083811184672) (lf 3244363) (lf 3244363))) (node (node (lf 31337759285257) (lf 864776894657495068) (lf 31337759285257) (lf 31337759285257)) (node (lf 1026937276964839556) (lf 8412634131997808754742) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15504007367) (lf 8191237149027105013768) (lf 15504007367) (lf 15504007367)) (node (lf 85771235328024) (lf 8191183124523274141738) (lf 85771235328024) (lf 85771235328024))) (node (node (lf 12013887651) (lf 12885426228) (lf 12013887651) (lf 12013887651)) (node (lf 8707854109071898132676) (lf 1026926274868412480) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 811059) (lf 7674728317161321299980) (lf 811059) (lf 811059)) (lf 819749699509993516)) (node (node (lf 12886352044) (lf 119861129461846) (lf 12886352044) (lf 12886352044)) (node (lf 52232641372183) (lf 9150621005030519259220) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227913) (lf 6125057705276382412822) (lf 3227913) (lf 3227913)) (lf 1026932874555457612)))) (node (node (node (node (lf 1597587) (lf 1053962168901124186) (lf 1597587) (lf 1597587)) (node (lf 1499191) (lf 94564442865708) (lf 1499191) (lf 1499191)) (node (lf 9076770979996205891734) (lf 1117019159478976608) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3244315) (lf 7969822184643240591382) (lf 3244315) (lf 3244315))) (node (node (lf 12013723795) (lf 1116998268757737496) (lf 12013723795) (lf 12013723795)) (node (lf 106115691389089) (lf 1053947873035026484) (lf 106115691389089) (lf 106115691389089)) (node (lf 14967070935) (lf 7453160220494521352200) (lf 14967070935) (lf 14967070935)) (node (lf 3539287) (lf 7231952429390097743908) (lf 3539287) (lf 3539287))) (node (node (lf 1286173) (lf 8412553052910864777244) (lf 1286173) (lf 1286173)) (node (lf 48933166964745) (lf 9150449853951027707962) (lf 48933166964745) (lf 48933166964745)) (node (lf 1630361895557480490) (lf 7231790286609372577804) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 136348502523928) (lf 7969885249331675054128) (lf 136348502523928) (lf 136348502523928))) (node (node (lf 126456052375686) (lf 126456051843126) (lf 126456052375686) (lf 126456052375686)) (node (lf 184724396580940) (lf 1026937269984591944) (lf 184724396580940) (lf 184724396580940)) (node (lf 8121147447) (lf 7969687075554907602964) (lf 8121147447) (lf 8121147447)) (lf 136348770959412))) (node (node (node (lf 13221568645) (lf 10469212184) (lf 13221568645) (lf 13221568645)) (node (lf 105015642841239) (lf 864785692898099244) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287332377) (lf 1103483073842315286) (lf 53332287332377) (lf 53332287332377)) (node (lf 3375413) (lf 6789122479731647971354) (lf 3375413) (lf 3375413))) (node (node (lf 954848892909928580) (lf 1117012562409111576) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 14161600707) (lf 1117009263874179124) (lf 14161600707) (lf 14161600707)) (node (lf 6778806339) (lf 7305649318299359805448) (lf 6778806339) (lf 6778806339)) (node (lf 3539301) (lf 6789167522324991524902) (lf 3539301) (lf 3539301))) (node (node (lf 121506840682637) (lf 8486457122796149047324) (lf 121506840682637) (lf 121506840682637)) (node (lf 120410416439491) (lf 981890277923422272) (lf 120410416439491) (lf 120410416439491)) (node (lf 1941733) (lf 7674539165976971395084) (lf 1941733) (lf 1941733)) (node (lf 1116978478823964700) (lf 7674737351848366751806) (lf 1116978478823964700) (lf 1116978478823964700))) (node (node (lf 26941055082509) (lf 119859653066816) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569923) (lf 1117018059967332424) (lf 14698569923) (lf 14698569923)) (node (lf 16712130777) (lf 7305739396888977145876) (lf 16712130777) (lf 16712130777)) (lf 1026922978950807610))) (node (node (node (lf 9195012228) (lf 13690830872) (lf 9195012228) (lf 9195012228)) (node (lf 35737953542169) (lf 9150503889449974857772) (lf 35737953542169) (lf 35737953542169)) (node (lf 16644776150) (lf 1103500668310323256) (lf 16644776150) (lf 16644776150)) (node (lf 3227973) (lf 7453232291282698944544) (lf 3227973) (lf 3227973))) (node (node (lf 13745439023113) (lf 125354795368476) (lf 13745439023113) (lf 13745439023113)) (node (lf 117111747289283) (lf 7822284278442500816950) (lf 117111747289283) (lf 117111747289283)) (node (lf 195719848296484) (lf 7969786148149640167432) (lf 195719848296484) (lf 195719848296484)) (node (lf 3375481) (lf 7969876236634862157862) (lf 3375481) (lf 3375481))) (node (node (lf 12886220956) (lf 105564659515436) (lf 12886220956) (lf 12886220956)) (node (lf 114912724082885) (lf 8412670166292385923136) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040960177) (lf 7231889365801174908940) (lf 16040960177) (lf 16040960177)) (lf 14362402902)) (node (node (lf 401451) (lf 117661435084876) (lf 401451) (lf 401451)) (node (lf 121510599237781) (lf 963886874932985940) (lf 121510599237781) (lf 121510599237781)) (node (lf 135255903944894) (lf 6272586621870053474326) (lf 135255903944894) (lf 135255903944894)) (lf 116557561364552))) (node (node (node (lf 918820095354028164) (lf 6442876952) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 105015911276715) (lf 864791188308672564) (lf 105015911276715) (lf 105015911276715)) (node (lf 999920078253867210) (lf 6124985639985762959368) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3490125) (lf 8781532972581023940640) (lf 3490125) (lf 3490125))) (node (node (lf 48930482233353) (lf 85768349843484) (lf 48930482233353) (lf 48930482233353)) (node (lf 1468229558448218178) (lf 8634031089679745056822) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 16577781959) (lf 7969885227341442498568) (lf 16577781959) (lf 16577781959)) (node (lf 9328558104) (lf 7674728333653995716650) (lf 9328558104) (lf 9328558104))) (node (node (lf 55528894341157) (lf 14362001460) (lf 55528894341157) (lf 55528894341157)) (node (lf 8707854107422429315212) (lf 8486529200181396406336) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007267) (lf 5682272796012252938260) (lf 2007267) (lf 2007267)) (lf 963864887586111532)) (node (node (lf 3959873587) (lf 128657222615126) (lf 3959873587) (lf 3959873587)) (node (lf 119311441748167) (lf 1026938369496318038) (lf 119311441748167) (lf 119311441748167)) (node (lf 3195149) (lf 7674584207470803320854) (lf 3195149) (lf 3195149)) (lf 963886877550231636))))))
set_option maxRecDepth 524288 in
private def p29048 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16c42eb507989d60bca34ec69d0dad41de2fb8058a0eb13ac839c2b505e5413e020807c9ff314f40ec4f95816a10a40684f8b827e17320e9c1d30b990ae615d82b90b21074e02181d306ea02027aac0591ff241c2379c3750b991bbe14f81628ddb192c31f46e583a6173236ec0c30922051a36dc0d7049f16e41244247848e162412746d980aa3e2a36ac49302b91b3e0238f948d9b3d5c7aa46c980aa413a35cc04703151ace37286d48d371b9434d46a38dca1ae22f5c6dd0bd519ce36e86a28c171b7430545e78dda179a32cc6ed0ce5192632c86488c7b196431e462b8cb218aa30dc6590c351ab635986ac8d3b1acc34e46938d661a4a33fc6b30cfd19c635986708c531acc31446c58d9e1b22361c6cf0d8519f6367867c8cdf1b3c33746bb8d9e1aea2f6c6f30bd91b0637986c48d131bcc36046578cae1a22330c6570cc11abe36686ae8d4b1b3435246318d9a18c22f4c6ef0bd11976377865c8c6b1bbc31a457b8db615ea36bc6d90af51b4636b857a8bdb1b442bd40058bda00122f5c5eb000917a62f480048bcf179c00250718126033a7f5c5ab1fd53eb60348fac9f37011c7cd4f6980aa3da21a2c06b06890216032808481030194040419980a606621a3c06b068d0d2e035834a833b014c0ce419b80a6066a0cfc053033d06d603481b4835b01a40d641af80d206ba7b0c0691ec106ce03481b287cf165c1f3430d80aa0c3206dc05101b501fe032807e80fb019403e408380ca020a06cc05101b1035e02880d689db165427643ed8b2e0fb21f4c59707d10f962cb83e487d7165c1f545c58b2617127aec0671eb904660338118822f019c08b430f80aa0c3a188c05506210c2e02a830a9f030af47c041a180a60682805d00b00b141be0488121021141b62688022a0d7402c80450698a76173231dc6cf0c75419e2a285cc80bf00e4028805ea0cb15241bb506382760572189c055062541861ef80c6a0bf170c22f505d8aa2177233cc6570cf11876376861ca0b706fc0188070a0b3023c06e80cea0af007c17a5055812e008a825c0532095414e1c3856ea0a300e4030504f870a022a826c387011540de00290370c011836366860ca09713f40cd50498cc617ca823c2a302c519d63778674a08b01a4045434980d60d22821c1070ded0d36035834ca083014c045503f86460e6a81ec34f073940ee0138074a0730acc18e82fea06f1b742f5503587c21182819c0e501a140662fb86848de3039480c46d38de21b4c2bd5031808e02f2817c02b00b140b60fa82a8a05712b41d04ffb80d23fea814c051080a035a32fc6dd0cbd409e0b581d8a04b02540ca466b8cae19aa7f2cfe52021408e0b5818aa017402c0ab5021812a035602880d4a03f01c402d901d8bee180280dc3ad093211a280cc157019e184c31750178d12195c30241cf839e07da4acc92b0bc62562803c065039e401a371c6e50dc51a36378868ca02b07f410b501383fa09ea808c1fd0429182630486ef0be9403e1c4808aa01b084c0c0419580a20652031c04f00c5402e31785f78dba17da327c6f30c9d402601480588bff1bbc2ff4ff58af63fd435a5007808601f2802c065007201f2333c6dd0ccd400e01e8060a00300ec0304fff80d63ff61c1808a8c271b743094ff380ca04ec7f9460f8dda183a310c6cd0c413fee0b581b48cc71bb4331411b80ce046a7fcc60f0dda17ca7fbc6ef0c113fd637986d0836301a40d84f7f80d63dfa0cac23901a906360c6800d03290476033809d02393fce020807c9fe3003c010818a9fdf00fc0304fed80ce0472326c5550bb117be2f7864c9fb73f6c3274feb8b2e11542e24fe982e605d42c84fe7820e04a27f2c6e10c831bc43204fe38b420bec1fc4fe18b5a164c13385c49fbf3e0c0114fdd8086063a325c6f30c953f6e379863e9fb30eac1e74fd7891617327eac0cb04591b5636a857a9fa7189c347c6e50d1d1a9e35386f30c493f462d385d89f9f169c2ab85d89f9b158c15245f18be21a9c2334fcb88d209ec7e4c6ad0d6619527e3c68b1f8b1bcc3534fc38afa17327e0c4691f7f15ec35486e50da93ef61fc8fbb8d161a5e37986969f730a241458209035d3ede7d785909f6b189c321c6e50c853ece1d684689f6315742e64faf803a007c26a4fad82f206ba7d5c5a50866032c1fd4fa98afe3d8a7d3c48f0a8a0b941bb4fa588523e8e1d483cc9f43002c00f82ee82db05b40b5828c9f3f0a34034816b035d3e7614982889f37026405e4421857a10827ccc06b07160af41a64f97812a02f27cac0bd003a06427c9c5b1083d3e461c8841309493e1e2528f87083d3e3e02a830d0b6a0c2a7c6c6690c2b1b3430a4f8b861a3e2627b84ff0b213e1e2d884a49f0b021c04480229f0705b40b785909f0301541c5830a9eff0e341a64f7d8b8611827bdc39501153de62c2858b08393dde1c384a49eeb16c46024f738a9217327b8c5930b4e1712210c06b07160d1220dc4210b0e106a7b5c06b056e3daa7b7c3851edb015415a830c80c3013c0304f6b86be0e0c1a24f69870a0c2a7b3c5491ecb16047b1c4930b993d860b881ac8d6f1bc435b4f5f865e11b27aec0a502313d6e1da83b7004506860b881a09eb312641d684669ea710bc1cc8f529eaf3d5c218843516813d5e59e844716cd3d565b68b7d085e2d227a9c2fb0651) (ReplayFast.packedGroup 6 0x20c28a7c5ab0b8934fe09381211a7d45362a8856e9a9b04946a6514b82e2066a8a4c0450101451e4f789dd05a2273236cc3910db145163278278a28705dc0bc8590a28316440bc828c82d305a40cd45e782ca179a683c4a90966341a89fc1c7010144f61418116a2770e4c188513982d606b289bc2a1053144b6028912ca26b0ee48435133897a1372898d0450116019c146512f84d21712896c05508353be61c985d686030c7477c83008a07100c16085d70a060c32895c02706a601ca894c4650661449e19383231c55449602380c2a247141c0ce5121a03a01c2846c0372119182619283cb00b6182405a511f8b6e164288ec09d01b1446e201911987220c4287fc38b21fd363e6c68d8f0806362a88bc2830531445614181aca22707440405111854e04f42e6510f8522080c143510d892601ec0a5510b8976136a884c3a9084e0f3a883c6890d6944161dc8480818f025c08b40c1818e002c060510387660f92880c45521e943fe15e830ca1fb136487dc6a30d8d0bde29e85cc85db0bb400782f6a1f301141b482b705dd43de3248214a1eb12241d983e6a1e715dc26c50f18d1a1adc26c8575079943be1d983eaa1db044c0a450eb8b72092a874c3b107d1439e362851ea1cb0ec41f350c985ca13b27edcfdb2029430e0d4828ca17b131429650a989160cf423f50a3891a421e0898480a10b13242638022a0df0ecc23f412d816204b2836c1a90a5d40360d48286a01707d42b750078ba60a227aac4bd0a3d3c6e2a185cc9e330eac2364f0f80ca022a786c48b09093c2e022807e9e13011c0c84f038bfe199277cd04900b93bd630785fc9dcb16540c84ed9899614b217fc02d06320bfc824805a9d8b3b1478f83251e313b1618c831f1e353b0601c807e9cc7027406a449d893a383e1dc847e9b6f027408b4db58a920dfa23cc4791eb933562d885d898af08a40674413856a104c854424580660d5c03a40a5822e046c052847e804b3b1401282451d82018c66a8c571cc603f407880e51dea36dc707902521d1315e0318cd5208e3bd408080eb01ee3c2c7078db7012a408406b83ef0b7210242008f031b6a35840138c57063a439262bcc5700ba17cc33182fd03da0ab41578ef91dfa08fc02483e10b221384179424583ce0912748c4d320d9397e00b808a9c9713542c84e098abe17326dacff3027601040e8807f018e332e24786ef8b2e173225fc4910b990ebe2d985d6848b00941d78ccb048a397c07e80f101ca3b346da8e09204a07a476c42bf85820afc2c843afa00200946da82451cbe03cc06e8ecd1c1207a48518ed8848b3b140f490bf1db108ae1c2830c844f0ec41f242138d661aa4233420f8aae175a012d0c31d8a3b9487390eb1c9600946b0802700b2084c2fa85ff00e206dc0c08e6320160a6c0fb4181854207da012c213041e36dc0c08ef51c96315c0328025027605047318227205e0164748802d03a63bf2113c5f30bf2183c318824502b2383c02881ef1e1e403c7bd8f09095a3c32109ce4b023e00946b08123217a398a012c20f1b6e060477a8e4b18ae0094803807d00fe3a440e8902f0be6183c1228e0f012a4204062420f83023bd41478e4b03e6024401480590be617d430e85ff1fee089c10980b3041e08ac6b08071038218dc3278279021108ae72581811dea00a402c85f30c1e09147078065218207bc2ab8f0e844f00a402c85f50c6a047c0928d61004a401c03e8e91036e05948064181853a392c3778db7204a383c04981811ac2009c02c8f550be6087c30e84bf053a047c09190ec830336dc8128e0f01260a7412981cf00823a440b2802b205e3d542f985f5043e08ac113860f0c3a179c31a80d1075e060425fd0850211060608f807d036e06040c18217097e41fa377c02900b217cc30e8e4b053a43bc8438e0f0dde4324731827520dd421e01480590be6187404890871ea943be14e811f024243b60ad8e62a1d7430c77290e983da3be2873d0c300c63352872c56d1e11084e0488212a1c70e4418950e1802e035286fc3e30b99437624985410b9a16540c650db804e016286cc01d0179435e013832306ae435602d901d00e5434e193805b0bf6195c1d050d18ad21732867c55b0bad433629b85cc816f14dc05b50cb80120182864c29d04720a62863c537218b154429850c383ce3b92860c05101153b967628ee51d8115ae2b585cca17f0a840b15087a10e042285ec2a102b542ee101828c9dcb07ac2b18ee4a17315047b150b7855e0bf285ac553011542ce1f780d6a16315042e650af812a0362807c051201d18b60ac80730bfe18b2109c035042602ca838c2b905e5402e0138123201509161129070830b091411f8590816f13142994025804a0104021804500b236dc7488efd0bea02440b282131fee18d42f480b7059a0612856c60b0c0142ae15a840321530e441854f958bee182c3098f9500b5429e0fe8278a14b0d5c03950a3832a4286005806082af17940ab5097891e0f9a777c3a920fd3b1684b8ec503ce3bba84fcf830321427609f9098a1370e141d250998ace173284bc1df03c23b0284ac5110319424e15a82eea1230084178508f8b261732846c3cb0169422e20280da800b18340025089836e0202843c21f210b09d414c5083803a002c0c55081891e173283fc5ed0c7d41f610f8268a0f7)) (q (ReplayFast.packedGroup 6 0x57405f87150fca0bcc40e8151015a0b4c6d240258e5a01ac0338069004a005c00484650dfa057405f87010e4a1c9c37b470180ce01943dc91631b3208943948d7e8dfb00240338feb102e1cbc389815d00c205443f88e3f044a38ea255c5a700d2019c28a870309563fac3bf88170e5e1c4c0ae81a7020e054471e44ab8e5a005c004806709561c94083815d017e1bf4030877b0fe208948b144ab834e125c00b800900d2057405f87010e6e175c2b084ab095e3992381c01700121e044098feb02ba02fc38142f58f761ef424984910a3a169c2e284970e5a1d24870808700d6006c00480690032019c288850f031e0c342eb8563055604f422c8423074e0bd43c5880d0e3a207c012879b0e1e11940578d9285eb006c00482f50eca1e243ac880a8f1301ac03487590f121fe477e88328eb307fc2d184c10d661b1c3ac874122ee1db23dec5a7092e164c3de85cc8fbf01ac033848d090506960d283ef0a3a021c2d385c50f4e12942eb87df0b2612447d847df87de11623dfc4930fe91e9e03280170012019c6c2848d0f4d1bfe7928e25044a3b6a0d2c3ef010e1bfc25287490a3a438400480670e5a01840ae87bf0fbe032c3f881a50e6e126439941a580d2041c3c0881b02a206946f447f19bc2376c07e8c8c8fbf1c5424c87188f7f019c3c387bf20861c523dfc0cb1c4237d407e8ca48f6f041c3c3ce4d1bca089472447859ae634d41128d5a8e5b00640cc46ff8e92147403580671b0a169c3c28483090a125c1d387410b8a1fd4043806b00ca006c0048069074a0bbc37f872d100e1fc43ef806f0732358c6bb81a705a21e1a37fc7f5084a1edc37f868b0f7e1a5c3ed850f1fc61fe23fac06b00ca006c004851105e60de42b3837e8f6f0fbc8bc87368f0b14742d385c5084a36143a485a503fe019400d800900d2172c24582ef10121fa43c28737100e1fd4167806f07521edc6af81a7105920262458d85003600241778087074a01943a08d2d0e5a1fc43ef806f0a220e6440482d11aed34b63ac87bf810e006c0048069074a0bbc3aa82cf0732069477f46ff8dfe44223dec55d0bad1eee29b90c48ed317843b447b99a7634b41128d368f6f01ac03480b70a66209c25c87b585aa1ec636b87ad8d260f323d5c065002e002403387a7818605223d0c6930dad1e3e29f85cc8f0f203405b88088efb124c1be477b8e4a1bf4033878502ba054471f477989b61dde35d86448ee3019403481f522bd1cf60fd80ab042d1cee0fd82168e4f01ac03480670e4e02dc39e81a71bbe365c06e8e3c8e4f1c9c0db80090032019c0c9873b02fe364c71c80dd1bb91ca60938dda8e1f1d140bf876c8e071ccc40f81a70e01147628e826e8e0301a48ac8701024604946d04701a2b201940348d1702423512374c6930dd216f228ec2530e521b7414f87010e8a1b7414f82a30b26094c03280670e0612446c285cd029202a428e870f0ef21e0480a86450d8a14fc2a085371fa21e1c3bd87710f151c3e004801922d2151c0c8451d83f6085c32286c50e1e147429f85410a6e3f443df87b70f821dc62a584bd065e146228ec5410a6e3f443ac851d0ee11c3e3dd853f0a6e3f4440e881f0a961c2e25e81a70a351c0e0328017001201a403380c30292172c249848d03b21d940fd870b0e061ee48b987bc8e171c3c38587688e1f40543ae80af0df51c2e32286c50eee1c2c05787f10efa43147e8851d10191c2e31f8fc50e1e1c2c1d590c50b4e176c38e8497065e119a3bbc6fb0c8e1a4c3ae8761887e3f62380c065002e002403387a10e021e3c3d881fd0ec2085c32286470d8a1a4c3bb80c30f56052421f848d079e0eac3d647778b2612446c285cd0f5a150429b85431fa21e9c3da87770a3b152c19781a70a391d860328067015202bc0a484910f551ca639487230df602ac3a247298e461ca46c28017001202f400c819904a643843a487611b2a1c0a6c2c06b00ce1e4e244916a8ec31d343a48729002e002405e806121c2019403480670f26032c0ae8d851b22041c3b091010ec936160a880e901ca205c22a8c8a8e53005c00480bd0dfe45f438087290f5605748bd87b08f2736148c0829f1b111bfe8c187930dfe02c43874793815a02ac3c951838dee1c9c057872ca2fb1d74391874d002e002405e80190332018412990e100ca019c8be8d9502ba46043b2810718f603946c851819afe34340918d809b0b361413b8d7e9fab16947ea4d9583fe019c37f8715042e041c31f8d7f1b2a193c114827aa2f31c648bc8816a2fb07fc00b8009017a094c0ae917d0e321e6410b86470d26455440b917f875210b41e7517d83fe094c8be82170c8e1a4c884917b22aa1c4a8bec6ff22f710fc0a885c31b5545e62d280cb085a02b41fd8fbb079d3bf616a81a7065e3bf28bbc4bd034e45d6197851ea2e70eac21f80af22e30f3c8b7c21722db192434a46dd80ca005c00480670dba050a8b5c3b3090945a6032806900ce07540ed82a322cf172c0a35165892e176a8b1c06500ce38ec6ca81271a6d4586032800900d200642e68ee59dca076a8afc54303b145763628652a2b71aec26c515980ca01a40338d391c7a049c6cb5157897a136a8aac06b00ce454e1dc849f090d431603580692189366603280671c7e34ec0938d988f9b17843e646ed8dda08b28a8c7d90bca) (ReplayFast.packedGroup 6 0x17cc33182fc9c3b014c02780510022001c6628c9301c2030c63f4dfb9e0601ca6f2c015000e139c1794d7f88b21c3245ac65707391f4e2a385cc8e1b1c343a9474f815e0f4a386c04f0e1a1d0c02a80511ee2169c3e98fe11afe328c67f831519ea0054003874f0a2222d26bfcfe100aa014c028831d1bf638bc771829f1e8208a43a347d382c637ec02a804f002a001c67f831519ea1f4c2878511116a1c6a3e9c163009e32e402a8cff00a2328c008800701ba322c0618de51afe0bec3e9850f10511f4e0aa850f0fa537ee6fa86f89a1301540278d09063a3d3a6fac05500a20c7471780e51d051c362d3870c85ff0abc17f4de58b5634026efc05500a6013c18d832719911f9e3f3842708761f823f3c7e7085220526eed07f0429376e37b910a9b4b01540278d0b09e233fa45acd0105e51d0e3a188b48e97380466180e51cad1d0e3a585a70e861c363868d010e0b1c146ee881508921f82382c7170e0a10bc3884d0180aa01441d8841e8e1b340438b870d08761c12680cd01088610fc3f34d01900a11243ee47439b4a099c3a58051009e1d0c6518d050e9e01440278ca300aa004400385ab083e0ec40618c8b0df2037465c829f0ac23f423a1cda50e9601540288011000e1d0c71a8d010b56107c1d880c31bae037c37c4d0180a2376c71a47439a021d2c2c980891bca377c02a80510022001c2d5841f0762030c6c686f90e8602bc3ad4de5811201540288011000e0e942b386f901be03946f285ab083e0ec47b280c31bd305746d54de58b2602246efcd97094934066d2874b00aa014420d8ddf1c6e34046edc2670e9d34063a58ddf00a238dc6ed8d0102c63a1c07286f89bc3197416c4ddf9bb61be46eec4330ecd340602a8051009e342465283f51a01376e3a5805100aa106c3af4da58e963dc26ccc0fd1b32369464080e781ce31e26d2c051009e03cc6d0c0dd192d366602880fd009e323c63e80e1195d03f66cc80fd01ca03c46c34d999b32368c0758d809b33037c07b8dea9b2f02241d2848b2131365607b80df1c39364e1ef85cc9b2302241d286d5213135fe40a81550f911d2e2e1874a9aef0db42e64d638b9a357e248849305dd356e14982a89aaf12342e64d45815e4054323869322fd34ee8b690149a6f014c0288297040609423a5cd2f0e951d8e2a4818e8e971d2c7f585930112143c3b183a50ace420249ec05500a2013c70d8ce301ca39aa3b1c0551e621d8c0b1893d0e371c6c38282fb0e211d8e0288e1d10661d3e37c875f01961d1a3a5cd2f00aa013c00a80070a220bcc3a58f3119ce3cac18c87528e97169c288850f08b2164c2b08fd10bae0ff424f874b052a1d3a3a5c56701120e9400980111a6e0a4c106859109723ea43ad87630ede1d1c3a587210756168c3534d378ac21d3a69ac49321311d3e0b1874f0df134be55d88331a5b1d1c37c82570e851d3e00a800705e6015402987670ea61d6c3b5876f0e9e0b4c0aa8e7f1cb613c473c4abb8df21d3c12f8742927b0144027893d1c3a339c0728e6e927b0144027893d1942039c65b493d81fa03ac6f847c58fce17943e2469d8b421a747f148b58ece17943a7483380a6014414a8246903f0ea440f8fbb1f55207e0579108903b17e4334831d05fa000402d48178812035a409c2af062e0bf2406c0c3017a202e24883e49013003c00a801b00423d6c1f448039f0a0c32400c39306191fe626585348fef0adc1a247f58122049408547f38b6617623f8cfe903310436232810c8fd70eec3f2c2c50b211f8e245833509391f7e12f898a8f7f0bac02384ec8f7b0e3c29282c5068d1ee636285188f6f1b14355479b8d8218fa3cac0d704a11bae32486eb0b791e2e3c58795109a02bc49e4795815602c445a478b910224040568aba8f13014472f80d68f0f014c0cd801901151a9e0ff81071f8104ae23486a702551e162ae8fd08f0315543bfc5af0bad1dee1d887658b72164210cc2d307a61a4434a86bb0c9213742bb82188eb30b4c39bc4bd09b115c62b8857322e11cce2d982950bb51cbe1dc847f21fe108a396c2d109b11ca62e58147028a01040404727897613641ac87258cfe1af2391c5b908311c7625e90fd0a311c5635a86c10a311c4e2a4807b03b11c0e00590568e03331476483191d951bfe25e86fd89b61bde87b86be8c9b1dc4012c0250e990bd62478597216100963b480250ee909de2d7864c834b0a3c2ec40258a3a43843a4872d034a009417a82770eba147487087490e5a069401282f504ee006c00487bf05de1d0437e87db0a221bdc16a87ea8dfb144437b82cf05a61fda37bc009003214440c7870f09573a7c6fd82251d1509de043806500d2019c6c284911fd6051c3bf84a50f0a1e1c389879504ae3bdc13b81bb0dfe0a8478a42f5804a069428e872d0e92438417a8d851fd612ac39742f58e46069428e872d0e92438400b800905ea057405f8701020e1eec38144ab810e019c40984a50f6d0bd628e872d21c2019400d800922aa1dfc40087e309561fcc03782cf05de0bd2255c48b0fe90bd66978d6b044a355a012c1a5010e01ac032801b0012019c24b80251b0a455424187df0efe205c397880109160bbc1d287f30fc601bc16783991aed00960d287490a3a4384035801b002e002403482f50956009440d87331026207c7f580b71006))) (q (q (ReplayFast.packedGroup 6 0x4f400a80071efa0f746c18d7e8fff014c02a8db303c207bc6dd85631ba91d0e72f87ff0e85321e34a8649043920566408dbf063a37023ffc13d00aa0f7440a87ff1bca36fa40ac04f07ba379464047ff802a001c09e83dd05de124c1b68011063a03146e047e78b1e1624211475f8ebe338c1928f268ebf0c7c18b8ce0827b04f43af8773092e44b404483a506da1f9c3828055009e322c6e883191b951f9e3af813d011238dc1d2413d8ebe1dcc24b912d00aa321c09e88151a0e1f9c7a68e83095a1d9a3f3c05500a21f9c19283271e8638b41f183f30ffd205624b813d225a013c40a87e7063e0c6c1f883170ffe0f8c6794815892e44b40288815063a3c9471a413d827a05723afc77300a6013c77b8e7f0ebe3b9c66f81e119993b9e24b912d0e091d7e24b912d00aa01447738f1f064e1d7c7164f1f80aa377c0f08f1e9dcf014c18f831d1dce07847904e7f9e7a3ce418f8e7e9e7b01540288f3d1886426279ec773092e44b43af805518d2426273fc3191cfe42623afc3f30ebd3ce679c8e5b21313ce63b98497225a013c3828c8a9def3bdc2b68c8780aa321c79c8dd1064e373a79cc31f1c770c746eb4c8780aa013c71d8c869e4b0fdc3af4eff9dfe0c7c78ac31d1e713bfe7998efd864e3cc277bce5b21a13b6e633832318c1205624b912d00a2013c65c8d05194612b41fb88149a0f125c896805500a2013c65a8cff1a0e32741f988149d1705fc10e8e878eee137a73fce5f18c9399618b8cdc9cbf005400385970b2a0bca72dc011000e165c0614d378b6634da726ce6f063a39aa724ce79063a39ea05fc0bf1c8316542a28f629c7f08a479f4ddf80aa014c7718ddf1dc11dce3b987669c7b16f42f686de9c77322c18d8c889c73364c2304df59bea118271bc48f1bc938762c58585083d37d61ef90989bcb004400380c29ba7190410e4dcd891e439261cc015000e165c2ca82f3187136c604483a50ac234f46e6805303de36c26d2c361213134f61b690989a5b3cc467bc3191e5530ee00a800720f11dce11085e10ee520e61108055009e20e461d8ce3064e1dbc7998cf7206a36fa67bc839009e015461d8ce300a2386c06f8cf68e1b049c3864ceb99d639040928d4899d7049c0908d3c987734b461d8ceb064e20e4110805500a2117c7178dd101be33b2696cc3b19d60c9c41c839904420154696815d027a117c63485cd0a821d5a1fcc5790ae60fe2696cc3b19d60c9c41c822100aa117c25a8e82987733ac19183271072088402a805119ee30ec6968df5206a389c0728e789a5b088402a8053002a001c0ae8163027a0a7c6c18d2d0b2e17342a082f11dba363e0f68f3c9b0716543c74c3b99ee33ac19183271072088402a80511b1e362c0ae8c3b01be310c7178e2708c20f546c14c3b907233ac67b8051064e363c6c5815d044201543ad8dd3187637441fe84611b07360c2488d9989ce17326c7c0f101ca363a6c5c05500a237bc06f8da69b07165c00a800702ba12441f58d7f8b9a15041784d2d80aa0054003846105e63d12684c3730b99340619e852c99ef0884676c5e10e3d33ae02a8839009e014c66484b5196a058c654c29f03da33b241cc315063a013c41c8cf7009e014c66381ed19d617540f78cf8994f022400a870898e70acc1984839844231cc2308838994b00447b18118907300540038c7305e6142c18e831b044234240278053199a32942ea8da50bc220e2652c053009e33340f68cee98e71c6c18d80890b2e31c46848c7b18e61292642c053009e33340f78d0a98f716c46804c7389121732638c71b07ba1bba55dc5e10bca1f5a49ec7e118fa31b40918c7a8fc31f84639812519511f86093812118e11f160bf84de8e87173438dc015000e150427382f08e1b01cc85680b48e13150429b83468443013c3a1870d0442170c3e287e1157611540b18709063a0c5467083e10e8e143c38d47098b86013c2c9805519c624f43b7870918ff0f742e64abb80aa013c00a80071576338c71c876e9577013c00a8007063a0c5471c8ce090671dbc67147e184422aea3e2c2210f891ece25d84d88f4b07d4155476f863a0c8c793422184421be2384c7170732150438442218e1a170c41982208ed701440278ce101c2326a3adc0550eb60c741918dc68eb701540278c87062a32123a3c051009e3662110c70d0b861d0c02a80510e8e08843a9831d06461d6c07b80eb1b160f84713475b80aa014470d8f2701be0f846df42218e1a1d1c2e1874300aa014c028804f044233246628c9301c231fc1f08cc7062a1d4a110c70d0e8e11543ad87a504421f823adc70d0e8e11542e18055009e1d7c110850f0f660bec6968ce28443032c38685c300aa01440278ca5193a325c1108c990a1e175465384f10edd1d1e6bf8d830e1a0054003851105e6170c3a98051009e1d1c3ad876b05a633841128c9a9b071d0c288870d0b86005400382f30ea6015418e83231e4e360c075805500a2389c18e87529b0700540038e389aff1c342e187430b26014c02880150022001c6bf83ef1c3a38dc71d80f701d6360c70280bf05de37947b14e3b80a600540038ec91c7314441794e3780aa014c0288323005a38dc7018ecb01ca037c1578e591b5e0bf40ae813b0cca047c6aa85ff214938de016832300aa014c02880eb1c0e0174712c2af1c43) (ReplayFast.packedGroup 6 0x1be409e80df185600bc01b803518ea338465d8c2d03a530d669e8dba985b0054003837318ed1d5e17782f107ba3662398c3650b990b2e1fb8710839f0fdc068416780aa059c16581cf0ede1d5c79841cf859601540298ecb039e078478941cf8596059c09e805100aa386c06f808f039e1cc46168c5d05421c6c0b0811f186a03441f78c7f002a001c1798c438a22115a61ac1670596015409e802900a2386c06f808f0c2218547fb85f9016a40bc1e28c3b1d4130b602a80531d9607b479147578ac215b479a81e51e251cc60b38055059631740e78d911dfd1c361af8f6b0de343d417745e989d60642165c13d02ce073c823805500a21be406f8e1300a2015402981e11c0d07460df8070839f059c09e8055039e1bc473382cb03a201540448757074a1d9c1cc8e8083a317a40e88055189217341b883730e6117a602a8c49000e01f4040849321a10b2e02a80511bde023c0298e5d0152362c0148015000e35243868c2d0c0201c403981b7069e30d472a902f02ca17d42f48ff7059602d473c83c505dd30d60038013031530b6386805500a237bc04780a91b1600a42fb860b205e02d472a83c5187615b4398ce7906463a02386c05500a6397408f8ceb0e1a07b473b470d8022015489e8e6100a601540f38e5c8de301540e7805303c239720e7c70d185a073c02a80530de23b840f08f1c8de3059c09e80f1005220e40ac90770c5d073e39886f11072059c1918c35185a04f40788c43039e0a740ac862f0c2641f482c41cf986a059c378832318aa04f4621808f185a03c401480a900aa311c14d8c59078a124405a814b0c0e18340e7860f0bf2315c8178eaa98b304f40b38c2d0de20c8c61a8c55188e0a6c02a80a9002a001c0fb910d05de363a62ac05500a600540038c5518b23b72621c05500a200540038c431c4e31666af90d0988f03c483546f1986a30b43868167027a015402980511e623b84716808f188e0a6c14e8e3f0de1311e0548c4703ee150c02a8c670b8617342488460988f01546338015000e3d342b4832503ee17347a1910d09220bba61acc2d02ce04f407886f4985b1c3409e805500a6001c08f8127024230b47708d7b1ca201f461a81c703ce3c1261ac05500a6311c7704c2d8022047c09e8167064630b408c81270e1a01540298007186a377c6ac8edd00fe0dd402a8053193a31542e64c35827a047c0088167064630b408c8327024e015462c8d75186a35f464e90d1188d327600a8007091631de1ee82ee98b31c340b38c59000e01fc03e854900220464245805506d23b6c2e64c59800e01fc03e8549002204642458d7f06ed311e02a801103c207b40f38f17227a3bb2616c121023e01540038c4719d6393c683807e8e6b20e439a47318e1a059c09e80f100aa3cc4390c8390e2d1c360b3813d01e200a4044805500220e942b3834f0e6230b438685cd0926122c08c8ceb0e411ce680e90088e1b02a402a80510b2a172472f8c4318c230d40a5808f024e1c341698738985b02242b383a500aa0dc42e6856d03c23162398c089074a059c02a813d00a631543988d590e870dc484c473180a201540298e07011e315404483a5069e159c0788029024e34d438686010c060f143098f950c6240cc771815907de115c11084990b9a365c249873082cf013c02a8051193a04f46718743195232d404780dd01a2184c317861102ce33f441c8159023e049c6168c76907312b441c4c2d809e01546168cdd19a530b6027805500a6079c6644167809e015465a8089074a30b40b3802f006e31dc1b78cf082cf0d3c2ff804f00aa014464e808f00a6332469a8c7706de33c41b18cdd19f6334c158816699bb001c03e805300aa013c66481c719b934d60938072985b013c02a8c2d1a69059e0b385e89953058c027805500a632a46644cdd83c233726c9c49121c934b64028447101d33660178125016918b6093862c8ee700bc3864743809e01543a18ce28eb7162c1f5474387de013c02a870520be33fa09ec13d0e861d6c3b98089074a170c6ea846108be1ffe24783b107d51dce3ad87ff00a6013c662856d03c233623adc7ff0e860154027875b19c6338418a8ce68eb71d0c3ff87730eb5333e02a804f196732cc65b8315196930e60f08c38991301440278c9b062a32823adc04f0eb6322261cc1e7199d1ffe09e805500a630e46d883230ffe3b2c6d98ee118aa37223ffcd2d187204f402a87ff0ac207bc79a47ff9baa1ffa696cd2d1b620c8c61c8743027a01546e78edb0022001c6c980c29a5b36c41918c391a5a1dcc02a85671b9d34b66d883230e8601542b38d2c8ee704f43b985c3092e015402884611b7e117a03ac1bf00e936c661c87430ee601547938db100aa3d0c0288e271b8e392425680e50e2d371e02a80531dba058c14f8d8e9b6301543a18c391e4e04f46ea8dc698730c7418c874300aa014c61c8d2d1d9215b40f08f10987304f43a18319063a36c42a08c391cb6170c71c4dd59cb637262e18df49b6304f43a18319063a30e46d88dc90b8611741ef8e5b00a2375484c8e289bab36c479287729b930c743a1808900aa0e946964db1863a0c643a18dd5187330e46d88dc89bab1dcc24b831d06321d0c09e805500a236ec79585c308c236fe1eb85b1084536ee04483a49aff397c2e64d0786e61bca3a1c7431cbe)) (q (ReplayFast.packedGroup 6 0x34be697833500d637b40da8def8026022a6f6c48b02263d9c2404de58d661b1c28f4dd982d613b2697cd2f1bb1378e17d8dd09bbf2a7c2f28acc9bb3122c6eac4811b9f16042e64dc984aa1cea6e3c2590e7536fe324873a9b7706242764db3985630b26d8cbef0bc62d726cccbb90bc62d026cbc5e316f530ae61588a7085222ea6cac0af0162212a6c8d0fb09b5363e21d843d177d362e0a8889a9aff09646bdc26310ad321e64383d29aef02c467d4d758bca17845b24d638876109c59e4aa78876109c5534d5f82e206d26acc26f054d35362d385da9a93025c0624d41887610f42138baa9a6b10ec21388a49a5f0cd42458d2e9a6305ac0c84d2f80d634bc676cced0b9934be89e80118022022a696c5950b9933ee6d58dd7095a3762676c57d0bb5339621e84271585337621e843f1109140e2038502988314fc6204cd98b8e3b92393c2d10e4d1d9e032876686c314f41b0407581223362018c03100e91f7e1298d2e84cb09943ef477b8b2e1dea667c027203d31c62448c708eaf012c3ab4ca9805e34d2652c48d2269328629c90bc859713e41654c9f8a4e3eb264ac5430a6e150464a808301023234007834a992b32540404c9d86920d1c1d982b707d5326e1a4834700420b0c84381b2992b00340d74c938b96175c2ee858705061202257c4af02b132362e58c8982263216240858f051931ee040800f008243bc1a54c778b120a1a63ac17f038531c6089874298df080c1244c5d815e45fa62cc6a309b5315e391902098ab152c624c2950fe5311e00e800b032131062e5854121ca0bb261fc5b10772127c20c4c3b893e441261cc047018930d616a91328e0b1c146a68e44985b03f46748ca301c2322a615c0fd1856325c07dc0fb18f130ae07e80ef01d232ba613c28d038a3e7a41cc2d505a6272a02cc02700b11d9e0278f7a8eaf0714275818f82d6063a3a1c3b309011ce62c882b90e6b133c011471b856a3da238bc2b106a20cc237cc4fb10011bce0b881ae80b3448402c43af875e0a6219dc53b09a20cec2964635919a237c0bf88ce8bcf003c15b880c8a2b025411a80d486cf0d9c5ae842b16f90d9e213843116c90d860d481d6859716142bf858b03a33fa40cd4183838e059e022807c827b322c0758d8c80a710b4219843917dd00d60448051027a059c165803500a60c7c18c831d188a38ac71a871b188d014e028804f0152328c18b86f9193500d6028804f059600d40b38053030607446498c8f02c60a8c0f08c9483a3022400a800706321c5c0e883a50eae0d9a0e8c319063a0744028849306c205746f843618e2e01446c8836d1bd9074618c871721320c6438b831d00a2014c70590d103c238520c1c0510596059c09e836100520c6418e80f10e2e060c1a781d10a2a426469887391a69145638b805100a6172c2458ca50a2a0db4702856d03c2384228ac48f069e014c02883671c1634c46f18365187634d40488e310bce37fa0e8c18303a230b41b8836683a30c6438b909906321c5c379836683070c6438b80f1063a00a4028808900a6005400383a506ce382c17782f107ba135c27590d11bfe38540b2902f0bea17fc31a81d1030642246984361829a0b2c0b3813d01520224028804f002a001c3a18c6f024e0d841d2836719420bbc39a83dd02950d8609e82cb00a2013c3a18c6f024e00bc0298c93184e05340b380a900260d3c69a85fd0c3a19643b387351942159c41c836d09160d8464d8ca5193e0abc64683330122042428a856d187209d40da4839809e014461385cc8ecf124c0a54743809e0b2c0288743194220e43b34743809e014461380890e860e920e8c12703a11c5e0288e5f18810d9e0288c8906320c7471442cb86ce00d416585c30e2e04f23f0c5970ec7164c23046f5891e0faa165c76306ce04f401a82cb01ba170c22f80a90112170c23083b107d61244247815d074a333a165c76306ce00d40b3813d05963df4054804f0022001c1d883eb0922123c244815d0dea046403f87e085970b2c22f471781be1c5a3b5c3ab07990b2e16582208e2f33b438b462d805e18b23b1c367006a31c47be45e78bfa0acc2f3474788f60462390c18b09d91c461e185908e0b049c0908d4086cf04f41b380df02ce1c1424b83f7225a1c42382c70506ce04f406f82210e3d1c161b3813d01be178438b46f98e0a0054003872118f60bba1b3c13d06ce1be40b3472180aa014420d8dcd092e0884696843b088220ba37cc0e307ea015402887110836125c38b8221088e1c7a1b3c3670df21d1c0278cb90e4234123a3c56119091be601a816300a6013c66682a303c2337a1b3c04f185e059c09e80dd19720d9c67a83151b2234121b3c04f027a037465c8c2f002a001c0ae871b1ac5074e2c3858f04a100d609e804f0df200d40e980df01c633a20e9c03502ce01440278c97063e387a01ac13d0df2013c0b38051006a325c61f8319063a386461a8d94806b04f437c80df006a013c615813d01521be43a381670ed60c546c88ce6806b014c02786f9027a037c66287631976059401a8015000e0d9c17782f107ba139c0e943678df204f406f834f011e02a43a38167009e057408f849303a60dd41b38c7519ca01cc1599036988f35dc1d24763800e005427582f118760f74009876303a7013c37c813d01be30ac2e64035809e) (ReplayFast.packedGroup 6 0x1c5453c4923a2de317237bcd910a311b462d385d68cf701443e486cb0cf61e443c086d10dee29ac5fa8aff17e22d8c476c17f09761de447b46f78f9226ec3c886f70bca29940bf88ed0c8a2bf447bc1fb04aa0852476c4bd1e2d1c560fd825502fe085237bc5e517d11b4602887c90d9619ec54985e515711b2e3908f1e8cf7014436587c90f221e0433d88f70da224cc47989571226254c49582d502fe12ec0fd82550dee1372368c6cb0f921e441968a2d0da2249c49688e9124612f42d3817f0bae30d42a587148da30cb43c887c90d9628b42f28ab3097a23b451482d5015e3bdc420817f186a1ad436085190a96175c2cc85a70b6224544a281fb07521b42559c6cb129523b625e88ed121a24d40bf81fb04aa169c57b8214945b178c49388e91213248c78e890891ef1b2c3e488f70bca23fa365c48d191235dc64d467b8f921e04028832d15661b2c33d8b55148a2e045c282d502fe01bc25d872586b61c9426e467b865a1e4405885e518322f5416a8a7700de0d6c33d8b110c863722340c2d500de1a02365c051156602c43e487910d9a0cb456a86cb145228b416a8ef70c8a1a441e983d1084a15e41d48c3f043605fc51d4a2d897a2d5c56e8a370b4e07ec0bf85d70436152c3dcc7b90c8928a63c886cd145a0b5477b86450d220f4c1e884250af20ea461f8217043609540bf8a289def1aec39b4a2d8bca12f43e4832d14b205fc64285931baa169c1a385d705860b142a585910a3207e4363864304351b2e19680510f221f245598ad50f023bdc5c18b7f0b4e13042eb854b0a321b1c36586430cfe28b277bc5e514152bde79c8644945b02c457b8a2d00de0d6c1678b431b922bc2516ca2d1b92290257bcaf71b922d4a56ac7811ded2b463bb873695772b7451b8dc702fe1de2096c0b115ca29045a98b7f03f6167c6e3806f098218fc32385ed0c5204b2559c7c90f020cb47908a239566288c5688ad505aa01bc25d8aba9e430cb479e8f3f05aa3d040378f209e8328642f28a1e9e7f2a442f28ab09e7b2a6c2f28ac89e731b1479ac5d70a961462793c5e315222a6c50c8f2580de0b54790c35b0e4a1cda78fcdd5068d3c760bf81fb04b21bdc61a4c89891a32223f2c2c30fc91a06058835b0cf61a04347862b07a204b609683a7020a120278bc6bb09b53c4e2878bba9e232c5412a8b829e0b10ac21e8bfe8e430084007872095770d6c55d867a9cef05fc0fd821a9beb080c14882889bab07dc3eb4721858a0adc390492585de13b223ec04300fd0146035805108fa382c6fa834688fb39dc6ea847d065a1e443e48e611e0a36cc2f085e312493c163c08ef713923bfe05885e5183e2c4c26085a303f6095439d86450c7e1b142f685190752152c7ba85d69def02c42f085e315c62de40fd859f1b8e1304322863f0d8a17b428c83a90a9641ec5b34eed8d7a1afc324869304363b9e2bc83d09dcb1a4c1e94e778f9239e26f6cabf0bc22ae26eac7c91b7f39dc6cbc5e11b2d36ce4a885e5125935266a48b7d1626306c0fd82551eaa1e6c10b4d498bca2e0c7aa82d50d8e1b2c347867f07a612c41ac4c8596ae17945eb4abb8d4613623ebc3831bd91f561e0811509011c9e1cc87268f930a4c67685db08ea1f1e2c48f9c8f4702c46df4791852e1cae2d985da8dcb0b547d146cd857a0e2c1a3447d891a0ebe0898dd480a3122c1d78c89000f0ebc00380150dca31dc035829701160e8c6bb820f1c163b9c1b585890b6239840b0800b03b60a3488e826b1a92400c22b86cd0bc617945f78db31189001e1d7848b0b9a16542c182871dca15f4642847d020a423c19a806b052e022c02880551576001c211806d0f221cac2f1882e8e571f3c3eb872b0faa1e8c3e387c9097a04b40fd859f075218a436b47918f22178c3ce4ee7811604641078589051931de63b85da9be310ac60146e583ea075c0ec8df106d61b941a68583003e04641464007800e004c0c881da9dcb0cd403581f503ae076403c808b00260642770c5610bad315e62b841a9db716c42c848c182a6053c4604e678b6a14226ffc34d07060e026c5cd8b124d34be223844b1151225603583e507ce0adc82a43af9a5e0ebc7338dff112a39e66ba8db09ccf37fc73c8e669c3302c470c4e7983460cb444a87811cf216642d885b31c5338a42f085e315c62d9c5bd8b7903f60ea4755c4c11bc938a673b8b870bca303c60f8b13075613040fd8de4970f2dd45c38b7d16da2ba41d58e289cff07ec7df4e79802a083c2ed827f226139de5c485e51841399e44a8e619cc217842f18a989cc32b3c2f28aa09cbf007c72ec00f018502260078190802b00540444e5b8776008a728c4931a590226044834c9c8b0a5c7224e4f8b561062722c5b30bbd38fe34986bc875f38e42ee81b500420d341d1900b075d38e61c781b500420d3271bc09d023138a67ac81fb09823efa713c6e10c821a3410b8579079d38667ac8fc72211385608282889a6b10fc69a47eb8586007c2c985ab08461fac10180d4912b164c2d385d7071e0d3416182c51129374e6e986e09c27008c1058e11877a1642705c5a7041d381e1d58f191f8e0f326bbcfc3041d22562d3859104fe176a422c4bb18391b3622f86cd185a22544228d771131381687386aa9bff01ac0fa8df1069a37d600a808a9be30e8c6f6c38f0add)))) (q (q (q (ReplayFast.packedGroup 6 0x2d6e2a0908096b316341434ab3886a2ffa37bc0070b2e122437b87d58faa1732510c1fb04ae0852475c6430d46086c47584dc91eb12241d983e521ea0adc3f5c04905e11f561498a208d9714fc36546f7800e1bdc29f86ee8def001c3f588f51cc22d643ea848915661bdc5234ab38912179453c86f78a820cb4559854b0ded1f560038c7111ea36cc00383b3091231c43ea8b59097a1fac47a8e61065a2d845ab8b7d148e01bc0bf8725059231ec1f5815f113e02f40a88b5a96c3001c1d9848918e21f545ac84bd0fd623d4730832d0bca29e45eb817f00de1c941648c7b07d6057c46280bd029e2d6e3908d4296b323d45c14adf8b6a164247ac7eb1cc2178c57b85e10f021e4451f8b7911ea2b8a475c2c901520faa3f5c543000e1bbe24486ee8e4312241d983af8096014602383ea800f1fac0038b87075e2d8a00ac53f0e41001e5c3800715be014400a400795be15044758593000e173256fc8eb00a22b56705834894db164c10185ad0b2123ae5c388ea92b329b40d74905875a2982476c543201523ae3f5805111d61e043c8895916ca2d8456f8259098207ec48288ed15aa2d62482c7eb0f222b7c0fd878116c2130412c805116b22b544824b598b3e2d6c1968349071e083c2ee85b1051e2d641d686d70af617b435685ef0dbe119c11683f30b7925663f58958984f05fc535ca6b22ad25662f185e517dd23ae3f588ea92570d247058dbe8fd725645c380511f320cb461385931c160d341a487eb0a823d8c6ef8c2d16f62dcc5b58e19125530b62f28a0e985707ec6ee4c2792b236fc5c3c051052624242ee8ad519112b461d487ad85a61d643d686bc92b30144568895911da2b541a48e0b170d23b629f88ec970f2b444ac8c8d0a7e16543c8878100a20cb41a4834b041e1f5c00f800f058a0adc2e685890b3216c4276849501b209ac8018457184e030c082813318562e1c7ab85e1185a2262615c5e30bca32146078bb918560b3c7034c8d8a2239844acc53f00a20a4c48485dd12b232261c78348970b05fc4af4b83983617945c14ad180a22b4456a8909002b00542a08dd4802b0054035808a92130a4c2ee8c77071e24241a64ad58a82014400a806b000e35dc0454ad18f221e04028832d06920d2c1c7820f1c1600842ee85890b3216c41498e6115a2150c0d7828d020a2e1425e8ad519122e1c2f28c0f16260eac73f8f18991317842f1842b16cd2b5656a8b87190a179416a8e07181d2b562f085e316de2b545a84b8595ee306c2f28b8695ef17842f18b7695ab0b547034ad180a20d24705838f0bba0a4c730834b0042003c1968ad10fad04e609c81da95a31e4410785b1052616642be85891c161e040fb85cd092a064456881db034638a2568c139038e0a3255dc1990a112a4e7fa913294f702bc1e74a6d89923762521c43b05a60f3251cc0a90435001e24980069447012c17949599ca2001a4aac2d521e124d616a89159dee1a441e64909804206ba476c7211baa0d32096c01d035d014602885c70b96150c29f8541025a1e441408a2105261e04475890517ee2c045368bf311da2d92482c5e314722d7c5b08adf11eb05fc0fd82591bb523ae55f85e315251a063cd8214825b01442a0853f0a86172c2e3832d0f020a045108293148604b447589591b2e2f74612868114f923ae5118904825b01442a185411486172c51082930b8e0a043c8853f025a23ac47a890912aa24d448a892d02fe30d4535c77711ed24262f18909124d290e2e58c8d19360e3c64948f58f22150429f8c950a86172c1968a4314be23d464681130292068c0548d489487150c50dc5e30bc228fa475c5cb14420a4c2e3854105023982096c0510b96288414985c70a820a043c887810d9a1f5429f8543065a286c475812d14861a046424a439dfe2e0a096c0b10bc604b425e8681157523ae05888eb14f6297c5178a4705aa2b446e448eb8bc623ac1dc85b1147703542114a1b8a8214fc2a18a1b1e4e2ad47928ad29443329c03585dd071e022a50dca1b14490a062d38d4d1c16175c1a387bd0586120414085909437288450d82d51e4e1cdc14986b518ee1b04513c1a31ea90866221821892af45bc1e9495381623bb48994913815e23ce77286bc8f9316b413382488cf70b5426c40518cf6122c6968050875f17945f640518cf6122c47987c9075e2acc2a58051065a244c5af8b630dee28e2489c67b11e60ebc02889f309162acc2a5908f065a244c37b85e317e51bde25e817f0ded244e2f18a6c91e725f41d7c67b091634b41d748eb8162291c5218a271476371c2cf84c103f63bba3dcc4c115a90ebe33d848b075e1f243c8878100a21ee4475890511e6254c495895711da244a475c48b1566152c1d787c9065a233c53584bd0a321b1c3518af70eb223aa535c3af124e178c84789548f7319ec3e48051065a29ac3dc8b8497eb191435d910a970b122c8478dbe8f73122c559854b0f22423c3dc4b5583f62b562d185ec8f7302c43c08ad50f7212f428c86c70c861a8c5aa8a471cee2ba25aac0b11b8e2bdc51347b997062dfc57284c10f72371a56ac0b10f02178c56a84bd0a321b1c32186a31b922bfe5178af782fe455a56acc231e222c5426087b90e752ace7e185d694d7122c84787c91cc11f7601a87dc945b07ec10a4a29888210f449749339626) (ReplayFast.packedGroup 6 0x19c435e511f88aa439287ed11d01b200741058c2ca1f73efc7ac4a398922365a0a4c28d029207e451c50f7859213724c7c98f04be095442b50f1897a146a870c17f038643848ab50e7a28230b2870c63d0d7d43162c990b8a17b05fc37f50ad887610fc44850898a3612f42608b7e8c33190430c433589420cd42415087819616941d690818932406c140c28107f53c6678c907d8f6e146283cc021078541de1e88e3f0e6d327e0fd825722e528de64f904286b30cbc1ac4893912628dc56e825720d705fc5164ee596a62d0c82a8b809c0f2d4c1cc8b4286571af4338832a944f0cbc16a876b1c0e1a4408286c5144e0a3272ec43b0f5935262d3912e97b7044c2468bdb1a92428c2428c2d0942082c1a38e5d1dc924261d684991212406a2bacfc50d8215d26a4c00d003a352233ec5110cf9417e64290598bc62d4282bc1fb075645c25cdc041018522c64588b9b0866228a45dc8bb174a10b4453504788922e8a81bc443155540ce2a584970da13eb666a84a50bb93eae05080d89e7b0e341a44f358776164273fcff70cc937b67e28468917710a422188ba916310bc22488b09a93030c81b4c9f8d521a3c3b54bdb822612345ed4c1fa06e01140a44bf9875a12647d54575865e3d7c235857517ef125c28c854b0da12f7611b8286924702bc4914bdb8b1e0f04616800d1f592f3e10182971c9e24ac3c88fd11a92327c2078eda8cfb1f1c33e47dd852639fa3e3c48d1b051ee61c683468403125c79a40b38a96175a002c201000a02ca3b0c0af0ec108b60fd822c8cfb39046e4867d19ba37b473087c70bc22ad43dc8aae8f8f2ac45558ac5159a0b3c1d5832f0f8d1ee65638ad70756411a3d4c4970dd316c46ec446d88ce3cf4236467da06639043d486e90bc219f45d88b0b182a20846468bcf104610ec16781fb052609dc60985a309821ec41d4905917f919f62f08dc907561ee43ee8fc703f60eac2f285e1142e0cbc33e8b49052609dc5e085a309823d023eec3ab162e2bcc7dd90468f7317846428bdd17322be4149843b03f609dc5ed85a3098217b434583cf015e22ba374c7a91c8240cc6e486e916262f5c5dc8fa9181e30840fd82cf0f723f1c3b5435b86b606f428f47b997ae0cbc3458fc508ce125c3c087b9183d1ba650185e31b920eac5fb8bf903f6167c12c87dd0756178c82b86e9059e2d047a0850b09822ed282bcbb7059e1ba6374876a97f30eac7cf8b1115de2b8c19782cf0f8f0f34703868b020a3f143e3849708cd2fde5ea8b9116a22bd4220829303f6167c12c827717a6130471e47a99c8240cc6e487a920ae17846ba881116022f9c5fc8bc7052607ec13b8bf70b4613047a083ad17c641662d88cd51ef637627a0c32f0d661aa47a050579b9227b282ac3ab065e10ec33ec2cf073219f27a0cf411ebd411e1678399065e19f61e683590cfa1a42821c3ab08d140de0408148a06b003401082eea0671654817ce4f1256407e2d9829704061e443f98557193e12942078590a0171654261911e994b127c6524fc79f8e3e52804c43d0fbb110422288a68f531f743d48259101d3f1e21f844317713eee589843b15e53eb60618ee49f53303c1d58bee99bb33745578acf08762afa66ecfa919ba111c5524fa99556110455c4f9f95fa11045774f9984c2216a7cac8c5115610ec45c4f8584c228426c8cd911ddd3dd678882869a833dd46a088a51172014c5f14f759f2a3e147ba4f9597be2fbc21a8b9c9f0b10ac2208ba49efb019c00c8c2c910f221c446c88d13913dd65dc842918093d9e06b82469c5b0bec7164f578b4e0a4c6ec8f279e4e3f427aac3491e9f0e341c786d09e83119c79ec1051e793cfe22f83e49e7b125c3e34f3980ce01a41454f27872a1292452c44b0862111c4524f2587623b6a790cf1100463c7e0878c2c9e3b2e1c0878f1c88733c7c21c844d17493c7e453843511753c7606b8e4e9e2f29d480d8a709e2308241058022931f216c12b898e9dff2b9c12b889c9cff0a2c0348e7e94773e6451d47c78f8e3762446c26111193bde14982a6911b095412f888c9dcb058c0a2488784b2098c13088869bff37fc1bf488b9dca222c12f8ae29ddf2c4c12a8b7c9dcb09544e04e7f85263ee273bc59d0b3e2c0a728c2c70045393e10182970b6631ec1284e29894a0e542ec4e198406391414b85b31bbf0a1c64f85909bb30a4c2ed4dd584b2098c4454dc98922360a6e3c4c90986200a6d9c3a707c9365e1d8845507c9364612c826115c535de7c1818a9a9316b4101828705121bcc0878794970f080c14b828896c3068c495c203052e0a1a39cc02304121ce234cc6410d312426354869b1f551f5615b834a8def0ec45c342818d361aa2003c00716c20d2437b82811c160d241c7838311da36fa140c00716c21bdc484892a800f001c244859705021f526a1c15102512b562a0908e8fab001c24485970faa36fc37bc6f7000e350c17a8ad49a871bdc003859709120a0685882809a5b05fc4b54b8788aa393a37bc6f716c20d241c785dd05262e1c64d493392662df264dc9c90bca284264ac2d10955324e2bb821a991b303c2f28b749913007c00780bc899f16dc267859098f71bcc1434c2d835e0a325c3c6f7000e2d8c17a834907060e3c476890896f309644ce4b6582fe25a25b1c5e30bc227025b0c2f5000d)) (q (ReplayFast.packedGroup 6 0xb5c002888d075605242d887dd1bb2019c0828497094611a4354868f0f3a1d8438fc71f01151e763ce808a8fb322341d58149194a16c433e87d9171217642ed82770a96125c7dc810508d2203c35585830d8a0a1c0d19088911b05246528c8d194a208c41085b105991f3e0a482930fa205242f2829705262a845c48ae902fe07ec8ab87cf0d7d222e71f876a908b19642fe480f897a2dd485c85d916ae152c78c47d18bca291a38ac4a30bad0b5e2f082d6866b16c46ec84a30fba019c69b808a85af00142d881491022203c6ba82cd9bb20a06251808a800b0cd43ee81131e3a001414082cd1cee0b5c6018a6f15822c0c5fd84bd02fe07ec12c83ab1bb90b5e19a8f1d000a0b3473b8281052610ac1d482d70e2a2c44376827710891c560028281059a0b5c1d4842b1e3a39dc25e86ed122a0b4c57746ed83f6096471e42d7875210ac566891505a62aaa166c281066a1f7408980051e3a05246108c051f522c4c25e85a5159e07ec36b869318ba2312140c3350fba044c0028f1d02922fb45f78a6517be2f9457e84bd1cee0eb455c817f019b07ec12c8ddc800b0cd478e87dd022604140a4811f0bc20334002828117fa2c1c64f88bc85031f7408981050502305458b8c9f11950a061d484bd1412406c35486a3226a2bfa066c5e10dda2c02002cac3158e2b5c5428ce50752126480d84bd0b4a1c5451b82810d520b3416b80cd0d1e1acc00291088f8b44d4354433582920cd46df8db11cc212f43e28d910fa2178c73b8a3f16ce2b8c0bf83a918551f4660283a906cd1f165c381130e490d9e589916312650cd60a487c51b7e17842f28e61097a2db45238367075205fc19a872515d207ec2d2857b0f9f19244468214866b0ea40898335170e2d5c57482d503f616943d847c5829235d2392c2970b6638a43c84335a172160c089848d066a3df46f78c2c8e2b169406590808ddb2f8c5f388b900a6421a12ad16d07a108866f6863e829309542d581490fba0a4c6ec80671f9e125c110808a8aeb0cbc53f44ab83f6095c491425582921f740898f568293052412a867d14150d6e057844322e109562c9867d02922f3c2f290c506b63294896825486b719f40a48593179e17945728a9b03f643145a98b8116d20d6c5b8832f14fe13042878b7e86b717940a4867d16d20d6c5a190c51c0e12442c98bcf15ca1f443e78113076631c424286cd113643f428780cb16fe4134716435b8cfa17940a48a9b0b262f3c5728b5f17b62dc464f889a84ab2dc47728b5e8293052465290c50dda164c33e8bcf1eaa44b4449896b225a0d6c12a857502fe0bb438a87250d7e1924255915e8e4b30d48bc471591ea2c222bad12d06b62b1455c82ed144e12ae16a832f031a3aba1adca590e2a2f14558817f0c8a21e435d913284ab12f451f8b5115322d745718b6f02fe0b540fd8c350dfa1af421286930ed5052686285930dda2f3c0a48a7716f62f545668b11176e05fc16887c4829343142c98bcf0dda12f425588970292287c5398a6f1456293c0fd85a5075a0b442f686b50e6d052637690c50b262f3c25e84ab112e0d6c248825516122a04577832f02fe0b4489987250d6a1afc03686c10aea192428f81050346052212ac6ed218a164c5e784bd0956225c33e888b1eaa095247acac522de05fc47b889d8eee44ca12ac18d144e2274197898304aa09a4751489d94d62b1244bca590e2a2f2457a8bcd22d22ac2445c4bd147e2d4454c8b6715c62d0444b817f0b4a0eb40fd82d1152512ae1ad90c50cfa164c24885a7179e1bb408983b318e2121487384a1068e23d464e90fd0412143c00782b7015206740c985c3113a278c2558a2712d512ae8ab84ab0d7e2a04324888b0439289e0bf8982895712ac53582d1155522765a88a9915c62e1464a8b4086b743143768593179e0d6c449ca7716f62fb45ea8acd16220b540bf87c591ee191435d87c486b72f6c33e86ed218a164c5e78f55097a45ac0c682ed13c625ac43c84bd11261cdc35a86bd0d8219fc44e832f06b63aba44ecbfb08522eb2449c879097a280c513832f03f23abc0bf915890f30b5443c4281850211a243cc2d317211bf62d385c504a61bf2376c5e5215a45f42c98bcf0cfa44b465388971eaa43f4793828f10f22914573889d153e2dac77f817f03f6032c2d286ed042921e62f284bd11260cbc51e887894ff16941d690fa947b0634134898f170a3a8a43cc87914fe2a54547917f01960e643c08f771c61224e56e8b4d152216941d681fb20fe224a44bcb4f15c228f45b98a97167e05fc25e81fb05a2137435f8649042a095c44b4ca7a15a164c24885cd02260ecc6388d85090a1284653808aa2ff2a3c3938a9ca2fb42b42488ad48be317c435a50ad97b61a6486285e5138e179485689bf075645f25edd0c517b545f62f28e5d126a2ce234cc5e513750fee10b869907f545ee08987dc9e330cbc78c5179a2660b445ce471595622d4438a8af4a2bf457c55c4219815e086263dc20318f631ba78fc01d1e3d45be5e682d117593c9e7938d4ca2d72f9455c8bdf15fa457c8b4c3ad22c716940fd907ea2bf29945ae871515f945665628a8115822ae455583ad0b4a10a416987b0a28307ec89a88eb874e23aa89ac1fb0b4a1aca896c5ab09220ec422a8d9707ce012417880b9056a448606a841e8ce3) (ReplayFast.packedGroup 6 0x20961e0848090430b3c21d8f4890331544297480f8b2a355a402ce8704291fee12b886e8fb3044c2424059837e01623dbc17f12e51e7674a8eb90a2e3af23cbc2c71e211e0e7468ea90a2e3a8a3b0c2b5061d1cd6010830e8e3f0a4c14346ed897a1bb233ec6e10b79052616a81488c731a8c8ab4367875224d20a4c2d3173101461d58904802712441f34005802619f40288c19104a209c0a48c1b000a165c57b87dd052642e41008277020a044c5e885890b62305c605832f050e2ffc26081a3075a18e2028c67d0292004c02885e118490cd65bc8a8304ba2202136c16b1fb901462f08050841310c45f040518026052433e8005106e20d42cb8ad317060a4c3ee81132172080413b8c1117b216c42d98c23065e301c58a84c103f629fa009c1490026162419a8051105620b46df820185261c92028c051000a124419a8013040616240fc858f02920804104826d0fba37642ba806709461c7c6ea83eb05920a040bf878301150a0644e821484db01442f18209097a0cd400982030b0607e40a48d91147e42e40bf905f042a191435d872d1b3108261008335002616240a487990f2e0a04730420180a20cd408987dd041208043ce420982261f743b040518026052419a882f1062162439a8281066a052439a8c0f00262b3c53c817f000a1244101820b041216242c1858f0cfa3bbc49983670c8a42e435d8bd708d609b4899832f1d460b2402881928e6b052419a8acf14f2044c3ee8200866b178419a81491076004c41e85890e6a36fc140cdd9050215d239ac3350292044c3ee8dbe8e3f080c14987dd025e3562235cf3d14750cd62f084bd002616240a480050e3e0cd439a82930fba376466a8067020a125c251854b0fb21fec28c87b708d51fee2c48dd909460cbc17a87fb01151f66410808a8e6b329438fc013066a45ec340c5890aeb0a4c7148dd8866b05243b085e5148e080600981f902fe080c0a488870dfd004e002859704021f644028575002629dc0bf800504021c7c60681491842300c1d6859d1e3a0a4c13b8b11183a12ec0664013800a08042cb87d9066a12f42ba800504021c7c4028f1d1cee004c5378a7314560eb40fd82f51e82296231cce051ebd004e40283350aea3754402817f000a08042488f7d02920a4c14381a3035e004c39a86810c7207040f987cf84de0a9239ac5870e4b0b5c2ec43358aea05245084201829236fc002871f100a15d42488597029212f439a85e3147e2dbc85c817f20be0cbc39283b10b620cd48738d9104011c962f18b6f0e4a2d9c1d687ce8e6b12f4002871f100a15d42488597029229e40bf8c0f21722f5c1978367076216c419a90e71dde0806082820086cf303c25e8c050e4a0eb41b344cd8b6a164426687348ddb167c3764807859236ca402c57513051f1616f83ea8aeb17842ba47a98af211a2379c6570c650cd669b877b076212442cb85b91efa24ac72783351c3205e420280bb07ca0ae479046ab886210f45304575800a165c2ba83b10f52001437984630b2e40bc002857507621bcc2488597029239844438dbf0bca12f42d890b9148e439c642817f020a0cbc100c6810d521b1c100846a8167125c05946818d46190c10e8215015215dc87b83ea8aeb3c742ba86f308c600140a48f9d020a20143408a7d145e29c478b84bd075a1f12340c10502fe1aac6048b07097a0a4c0fd82f5050e2f2c0d1832f117a147c12b86808d57406c35486ab0d8a201c58b89091195201e1d684bd226a0a4c17a828715f2068c8ba4805950a2b0c48488848aeb1bcc231872502921bcc6df8761000a165c0a484bd0bca42e45b68ae9190a07ec2ba476182923982379c0050b2e1d8437987d987621ea614985b11bbe3352379c7610292001438f8c15097a2ff44108a7509223df43d4817f1f3a0a4c78e911d050e2c2c0d186f3228206bc363816b0a3622fc045854b019617742ec8df7072216bc6fe84f118251ebe14b85b318f51ea600281490e3e2b1a3b0c0050292323438fc1130512165c1d98c710ba6439a19ac4911c9e3c741d890e5080a3862166c5410701001633e8005059a1c7c60c8be915921d843ee81050226302c3d4833516191ea61d582930b3e07ec13b8c1709821acc7a086a917a211a42498541092e33b23b0c0050cfa2bdc166471f8bc20b3219ac3351e390b5e2ab808a859b00140a4867d18362fcc56982cd0fba04140898c1105ae1aa4347876111910b5e80d90430f52301a166c67d02922e0a002c0050b62329416b871f059a1f643ee82931bb2019c082849709460cd43d78a77143e29cc51584bd0756167c40247af8f5e20ac04547af897a022c13b879710321ebc414817f0756167c0fd8ff5221520160fd8fc08fb31c7c16b879d05ae0b3438f8005194a05246df85e31cc212f45b7817f07561f3c1018e4f12561e4478f8899203e1014057844518a2449461e47cf95c636442cf8c2a8f3b178c51f42cd800a0b5c2d88805100e0b3416b81491b611c7e0028ca505ae16c40a4883114f2303c7d4879d0f9e1f746ec8105092e128c567833508d205fc58986a903f6190c10a82570e3d1f3e0a48c21097a20c456785d90bb6152c24b8fb9020a11a435486ab0c861b144998b610a351e7616b8149184229e4149829716fa2c4c6138ace85af17843e7800505ae1e742f287d88f3b))) (q (q (ReplayFast.packedGroup 6 0x123c172875b16293bbe034806b016d36ee2a382eb1b753ba60d48ee580fe076a76bc4c9030e2c5275ec49f20f53abe8a582cb0a5d3a8e80e903a9d3b0cdc2964e958b2e1172746c5e115013a1e14a82a49c9f17844334e4d8096064271cc11f1bed33662c1801900d200240328acd19b20092718c47b094934b66968a0a8aef15dc10a4e199c3238c4222844d0896165c5ce4e318b26165c47b4e199c32164c2cb8f949c5b23b40024e1f8096064401082f29c3338642cb85e11165386621e88669c2341245e54e079fea1362702cb9d016224ba228c44f0bc2114232dc6630cb537f61b78f0a9bef2f2c1a98dfa9bdf17fc0394ded816224c26eec4a3041d2fbe4a880b117dd37562ca859720e537165f5844b116d36fe21e8445118525064a080af120d2ba62f28ae8978b00dc5e24db58b6e09426d9c1fd034e09f26d8c2931f9e022a142c28508f2377a25fc597097d36860fd86fe847b14243f8823d0b21367e2018f809b370a3c13c41a58a9606926ccccc1063e3ad26c8c00d212135d602080849ad3010401180b90109359624782e507c92b8657080229abb0e541c68ed89ab30ee45354d37891611fa69ac5cb03b133be1d890e507ca01247cb45f1875612f416a84d9065e17c2676c04907c933967d183a91f791d1e29e81a905160a1c2c680a30e8e14ca569c4cb15a5329e24883ea994b153c76c42498b0e0922188c3850621325624783ec98f731ec6904c91801e0182646cd271b3e048c6d54c7b9b4e048c6cd4c7194261edc4c54c35807a35da3f6c5170fd930b6015805a970730b407f8b82985b330c0748c908477067c0cd823b1fd101c6013807081a3024c0684c2b907602f2613c38d0fed308e8a181ac9843009c02d4229801608a2079c1ff04f5039e07980e692df279c037896e81cf053407e80e715b12ff6025802305c62ff2114c01f05e10896010801f041a0ae2111c2231d9608a47914223844a088c76b46618cc2181260dc94d109e05544944c1782e2066204ec09d01ad30561c582bd0625304e15b87b8971314e45c44c118a86075a606c33d1e193026058873a980f122461d4bff83f609644914bfd8096064a5fdc58b0902121416287b897cf12348474be58b62175c24f8be1871a0d123ebc53b211d154e3eb85530a592f6e1de841e97af127c41844699f9211a25e8c0671ff92f3e09a81188abf14a40038b170abe16042e484808abf157c294838f162e06d40108fd7068d2f36034806503aa1d021f9c3f31505013e027904c97970acc17e4179836206b40bc852c979302743a34609805218225e2c2af062e0f2c16c4b89898a14ba3a1c4890e8519b6346866c970703947004b7b96f640525bfc73b16f745b48844b79851e45925b9c4cb169d2db62c485870226401c8514b6b815e36325b4c3b9093e108a5b3cecb07ee3b4a5b0c58d0b0a09325afc1fd0bd92d762a88ca096af16341284b538a8e1d6c2764b51969e06a45ac4b4f8a7a41b25a6c5070335037606e8a8295a714dc569483580f620d23ecc48d0fb12c5e2948e38962b15148644111891a04422f3c48922050dee04a80d685870b0c2f3437986f6172c1bc4b13864600b402d4b0b81624052583cfe71f6a4052580c3ab015a0f3c7e98fe695ff04f46e18ce901be387a57cc52f1ec2142257bc06500d60dfa576c06700d61212573c0d3083e2b96523841c95c7034c1264ae1921224ca24ec48d09391c6638c844708961c1a38cc719089a1fa251dc3ab07a1127624e808a913728ec44d414b8296051c04b912495bb01240614ac5840e3fb2542c4c915090b1e1dd82c694b316e479a488795721dac562482d836a076a132c26514b220b444341c1834e070256cc0fd195e3684640479b8f36146a56bc2e3076a0faa569c54f0a5d2b3e2da8e10959b019c034828c950b14fc5424ac39dd23a340df8d5c952b01ac54a4825904a3bcc6b481bd1d39209641281b9037e3592412cd5303763a52088c11110491d961dc8764956f00541a34aa7834e09e2550c03321492a7e0b581b2827b04f407b80e119452a661d2856e952f14fc26285630a5d2a5615b802295270adc3eb8344950b0034010892494eb29d46d58c8b01ca3632541c08f01a129f60fa81dc94eb29cc65180f11be529ce06e80df197129c60fa81b503ad29ae161834494c3035c1264a3b9f3e111c51d47978b1e16343cb4a59905a25da523c39106191b6e36d8246948b39346574a3d8f72121251dcaed15de10f45794a3793b628441cc89e8912f225c6e24a2f8b6e24242c848a58052016a401c2b5100510e6452843884c309844de4a2b849a287e0508590926716e47084909840a2422205c40b125710042c84831877220c248ac389074924261038022920b0e1c1d248a3920a228c2258b9c920b111421e88a684c309844bf48f79f8e3e548238bee905320a44c148f58dc21a341e6876b07522fea464c5b9077a081c2c848b1954e2adc2178aa4913b12447ad802301720f9a3bec07b0ef909262c7824891373eec58048979c46037c67748939a6a22c2446c20d0b2109964e4826510dd221e132885484b7263c4ba897704b62152440c5ad106d20ee04c809b0b2120de1038248906b124c6da4831891a11fa417c1fd03f62b62416c2631f3120ae04f841e90533e144e048278b863caa410c3991041) (ReplayFast.packedGroup 6 0x220a45bc8b701562af253cc0b1190d28762a88c4892670a642ed492b87060d12304c0910c11209e71082428fdb026c72d451b8a36457413c47d38a861bba3e4c09702311e1e020807e8c3302ac12b81030c321cea3bec50f08bd1d5e2a88cd48e6b14ec68047298b5e169c28946f5867a431a33cc5430e51188e29e81a903b5187e162834a8c17123c56a45eb904e3d222f4c2931f9d14a62a885d88a4f153c5b944fb85ce1bd2222c54903b9014e02984fb088a112c5ef45259b7e3712283c06b071a022a280c501037606f474c83571d35140628081bf1dd60d5c77845019d1e0d5c74944fb80a63014029843f17c511961018ac481df2bfc07784651b0e03e464b446581da038c64044118b0e163c12543a18b2a1f4a1c9c1f505490cc6451832319fd0b2e2c985ad1fc21f2412582cb12560272180c1fd02fe36cc0d38c75024a086a17fc0b11a760f4a160c54709d9090630580b4846f10ac372421f89223cfa09ec53d035214ca07dc5490ef903be09e80ef020203ea0f0c0c115b105ce04b8bce80030d4c232810b0c46188433c8603066200040394171808a2a520b2c40309f644ea008c01102ca078468a4169809617a20b2c01102ca13f40f28d2a82cb00440b8819a802334640088fbd1a4a059468a850102e5059611b8d18802315b400881651a2e01a40b441658346087c6918d2100c631b4692831d0022079c68a82cb02ca410429a87ed1a55087e008806b02d3410412040119a42087c16085cb002205a42b1856d1a5634940f78d151baa142c17f8d23071a1dfa17fc06318da0c7481c86670d0a3e741ce8d1f069e0bb41ee84911a4e05841d08d1082d307d4008c21f00c631b42b18d2b0ada34940f78d1502d2344c0158301048617cc33190391a460e340088d2882d305a4285818c858330c4868401187ee00446864243863a017210fc21f0483345411bc56303de34aa02ac0550116006c186421f89de452c68b856303d634aa0b8c17103be345a0b9c787072605cc6c0419da1fe08ac16085670a59066626284ec83270ad437c416589fa1e1a008c011216504361c68e30819f14a40da40a78a4a0d341a3848b09010046008810d1a5500460b28011003a152c053819b0a6e3b62053c011003a06640b281eb1a2e14ac0f28d1903e234740538d210022023400e8c31043e081c1208243046e16446868d1b0782066c2778fa901d60bfc0678d1f0c2a3dac3ab85f91a4a344c18e8c2c814f05940088c31014e348c0ce81931a55067600f801d2246141c29282070821064e008801d0332029c691838b02ca07ac68b852b003e30c410389330615029e0b28011003a0cb42f582070a4e34741208193014e34ac0f58d17035a14f476c819a814f007c2838c33077a06740534527840e0594008801f186207c40f48d2b1a2e141c2938411926630ca0c9cfa90bd600441208207003e005c0c98d2508220e1468b8283014e0ef418541938bd600441208d0d043e023411b8d1b01d6033c30a85f90486081c196801d03262d34695419382ca0044005801d0a9607ac6508d1703523f240c98c4c8bd7004400e819882cb004400e81990022043469581eb1a2e357c0f882971a390436008801d2095004600b80111a2a07bc695838f1a460e4c69082b3072a34a40f38d1703c234640f68d1d011a00742ad81af036a071413a82831a26343c0b2810d0c3e17ac0158fa8882329e40f38d1487ff175c2c2852c82eb129c86941738e6a30c42088d2902e605d41ff8d2702e20084006830d1a56345c1c58d230a6a145c50e84a7064e2eda7e4cc311626347c15c805b063a0c9c6908d27059614041ff830e9f8f03fc02d4fc1862a42da7dec56d1a313eee8a181b49f53018c6364d818a02066a67ac9af0bca2692626c02b1a2530ce1c9831294f307ac69583892081287e15f830c8a0b027c50f419d9862007405185050b2224cc2da819c8a0b0074282819a944f0e0c1af83a4943b018463648f79fb6404a394c5410e5123be04582d720a6083a451c8a319ea0c747a448a3862a0c64682484b91ee228c804844d088e22ca424c849109610f442847d18fa229e2203ca2714150ffe20383ff0b21104620684111fd1239e07680f901fe360243acc4f189a0d5c619487190e221d447780af11cd21d605580ad143921c643a8841016221c21d0c4b306360e8262fc59303ea09cc2c985971f5238642308c5e9f53164c0fa82649f3f178450540c5809203127cec35107393e660328f4103b53e5642a8861016220fa7c2d017073937568a5816903b524fe0228dd49207000c17e484f909e24fc05789029efb11cc08d437186e224125c2cb851efa05540a888d29efb27040a788dc970b219c42d8153107d03f6051811681cf25dc5c289c281c303f456c80e718fa03846474f5f86ca11c46134d3987622b7a066c59f01990f3e1d4842b079d32362a28f5e8f9b178c3e647c1834e01ac032806900ce01bc6b08d39065e041c3e047058e0a32327afc48f05ca2bda7abc1fd22e53d06004801903213cd603280691ff13c9e197907d08cd3c8e2a48f628ff301ac03487f89e4301bc1ae4ceb80ca01a40ec8065001201a400c85470322075263dcceb18f53c7e01282989e3b01a403390ba9e333ce43264f178c9e404a788c3b9090d3bfe010801f04193bce2a1908e8eb7)) (q (ReplayFast.packedGroup 6 0x145c13c4d8f83fa2a8a6aec6b30bda1b1c35a90f122ae068c0d3817d182229225d1cb990bc22e42233c0350f0214dc5698d5d208902ce7758f3f08ce144c2d785550f02312455d80b31e051b8e2f08bac816702cc28cc519174502ce37185af016617845db4abb8a6e132c68a8d5d08422aec1a246e3978612f41d582d50e6e02cc35a85990b6617b40ff8af28a3317845ce4467975e2e7c5df83ab1e862ef41978519177615543c08c491b1e125c57884670d521b8c2cf8f4c8a330eac5df84c10b3614642a58c491b1e2bc436986e11e9b16f412e88a88a330cbc7938519092e1b1c39986b303fe2bc27a1c551143a144c2d784cb0f0234545f084211577008455d471d865e1c7279fcf3f169217845a04f3f8bca178c5dc4d8f9b1e2eca775ceeb16553cc604f81949e2f0b5419785f120661c72059c32f05aa17c4059871c955b094c6a28aac9e13007483c4a6b8b0e29ac57090ce9e072eb42f08bb09df32efc778c5e117653bae2f08b249dcf02bc29a4ed9806a3034854833d0a6e0a0c7bd853096b306a45ac813c82932e8c0a48bbe9d531644748c0351d2137b66f68ba29d37122c83443418682029274cc10d0a592c062688be086fb2c041be477f8b4e24ca2dbc5590efd105e141811a8627105c2db83129d270fdc12245058a0a035a747c2af05b139962788f3a9cbf43340024e5b86323a021fdc0cb03f60fea66fc48921dd1f7e128858f083d1d4e2a384be842f3b9c10b444580f6111201ac7530fbe00d266dccdb1cca337a728cea11d1213c4754463d8d6a1afc327863d0c920c02100c2931e720802722c4a10e8538c61c785d69c43166c2cf899e9bbb17845014a8183fe07f45404dd589220fb2537c5b314dd371e63c841e94df001414b85288d571aac537842b14c937161a9903a9b7f17844e94da99a5a260a6a5cd4b024a048c6d44d4b802204846a54db380ce022a0e0c63d038136260dc8d4e95c311dc1c68a6a909316e420f8e1d0b1e212252ccf5b07d5212652c8ae080a7014c4244d87827a0e3c5a742459f823c0c1224d8180d23dea6b2cfe50b7934e60038d1a8c87190c7bc4cef92d617844b94b0187de10e45dc843311552b9616a88f30cf50df621c88bd17561124602416786fa059c1bb466d88523e943368328922f131428947f7871e1fda43fc4bb0e5921f66b2858b162921ee21783ad09321a72347c847122e07f412f91728c5345b47ec45df82a210fc58042df8bbe0b7c81b8ab88bbf21ec43f843b10f90aee28882ba85bf112421f8aa4857716ac1d884551b2e34e47f58cef05760b7c57244a98ca2195434786290d5a3f642ef84a9208534ee55585e5151d320e2f28bac981717946054c798b620ad4690830c957f0e3c1a247a9990603b46c440e981d231e2321ca471c39189e0838b0b1f6a177a234c107075611a40794625809641d2094c1290c4e18943218fc50f52085a4a0cd3b1fb122e6345828f1e2d22164428941015a02ac55f48859172214405888849abf03f47db81169a4f08d420f4ac99a4e270a480cac91202054c54d4c3b8772127c61d85b11b6e107269cc5ab19de107a695c1ed03d23afa694c3d322da30c210dd16d04353496692872e9a4f261412f88689a4b10146db91049a47154475e4d2189463be268fc117090933fe79c8fb8979f2f3c67f45538b2e34e2136c5370aa5072e0e5826c8f8b123c3e24c1183ea304268ec02700b90fce07183f290270fc440948198a6e206253ec54314f9346e244906e9a3304ec3c347c9825e1f2268bc5b11bb9345629b8ca494e3150c5384a2b840e28aa689c5431059249629f892494e7038c53947fb84b21fea688c4c71b8d133e10284ce99fb3e0438d837c99e7011c7ef41bb817a030402485e680e306ec0384cf1808a0adc1b482f0914711ec7bf43318662228c18f831b062e33ca198c33119e20c941908cfc99e33d0c1938cf086630cc47a2483390663cc25efc4bb08562f7a687c49f091230fc366906e8ce319c47a94d0d88aa0aec7f54d018a8612fa67fcf23000930b6399829504ce3f842028c2d040e43aa195c399065533562aa8c48992f12841074aff8a8607d457f8a7c86571cb4168832a97bf2f7c7d14c9388f2107a640c5c30f4931b628882ec8c37186c34f4bdfa2b61a4245dc4bb09e51c2615b870886630cc47a6416f82de138c78446db81620f4a2efc0b1025114d626d877718610ffe36d80d4814b022c250855b014a172c1ff40a5890611fc05285870b16376472285df222e14d2459c5cd06e20772449c89311762e74459843717bd0f9624783e4958b0f845624c39a10630e256fc4c315bd0afe77f82be989b107c04a91208c33032c30c4c3183fa086a616c5ad1fc2099c39982950a1e40a41258247040a066a5f1c1d10499039672c8e0301ca331251aca350bca293a28ac4bb0cf50aee1d890e507ca0124178801f05760ad420f80d50a2a1dea5e7c53b1ec5066629c81988da707fc3694b7385f2107a330c03305b219840394b4d9926136a2bbc17f0d6e19042bb84da8dcb109c3724aff831a06442a1902695b302ec1f08e50916f322426a8faf001a02f22bdc4bb0b4215ea402c1fd100920e641c88b713c92b160248e5f05e52af603681bb158522de8a38839059e2752441c04920e120e641c9146909f213c45b80ad0162) (ReplayFast.packedGroup 6 0xd43f644cd806a1332454c0352169227601a8ffe82e300d40b84895806a23ba447c035145d21e601a90848f7b00d470947ab806a35a23cbc03517f91dfe01a8f748e7300d45e842d7806a0b5a376c0350f2d127601a849c8dcb00d454a46d7806a2272366c03512111a2e01a87388cfb00d444a45f1806a4112290c0352261145e01a8f0e8a0300d47bd44b5806a4132045c0350115008e01a8022884f00d47ad43418aa206a41a043678aa22d3c0d4858d0b0a431c146810d0bad0d0658085d6846f125c2f84111813a092a059c237016604441808367068227321b3c5a7192e164c1dc849f1a461e0439983671112121c24586cd068e108c00f80d486830d040888301046e143c4e98427139e275c25d83a911aa26444bc8b5501621a2c884442788b23f821e0c59321990d061a0811086cf045c1e08d5e8603274c2f289b6846f02cc0888593134e1234779823714962e7c44790c511f20bb41808b8b211e2e8422c81a71ee21e1414e909903622a940c6850121c108de08880b3091a3bcc4d38237218a23e4176830106ce274c290845911263dc4213851703622ea416a81a71e01109e213908f0b263dc43c28517053e426416a8e7d096a3d22290d0c513a629245288a4d0a330ea4213893486cf02cc0888237218a0c041a0c67d134d0c0624f8520846f04440598b43046e43144e9848d0b4e164c18083b9093e3af45eb8d4d0f021dfc3de81850e5d0c062f28b39167a2d1c6b18366846f02cc4d38111091a2d0c4e98ef31a4608dc28785e516722a3c59e8b451ac60b540fe83a90b4212ec3d841118a3202cc088848b0dca0d0405981110dca029479f89a71df21b5c5d58bb9178624c455783a9097a07f40588b7b2212094c348868b0d2a18ec32785ed0c920c042d28a5315e60a541c946d78bc22e945db8aab0752167425e81fd1c0a1b5c1e7c693079d1b9601a81110a8202cc2458f650b9a2bb44544341893e1e0444440a5806a1eec19e80a4846f15042a8833d02f21bd2088c519016604441a08237077216c424f8781111217246af84870d9a118461f423786823cfc4d38d411df208dc5cc8bab06ce2f0a11bc5e1172221e45d28bb717be0ea411b859d097a1bb434581ff0bd90d060888f3f05da02cc3dd8d230682350422b8ef90dca020c49085e11732052452987ab126124865c88879125e293c3d5c06f1af11b962a883a511d9142665284cb1f021422088cf3f0166123437285b1093e1e04399811101aa1cba372c035016623e424689a71a823be437285b3192e1eac04546e592422eac5e186e515e60ea425e869303fe169436b49218bc221e45d28bb715de39dc1d484bd03fe1ec247cc035091a1eec86688a98afa325c0454341806a0d02372cb9917561b945dc48898b62349461d47e989163dca347c23901b514861dc87330da2169c24681110a422f5a28bcb8d0a2e2282290d08f01aa148436684228cfb2e9c22c88a9155a3dc228bc25315450b7e4aa867c8437152484740b3939a269c059851704360b7c314c267052a3f3462442df93a20b7c4bc89d3193e217216fd0c515de242c2ef88888437273410d86290fd2248434785e515560b7c453468f91f21a3c4974921968224842ef88908437145c2c980b31e4618a45a1821b0fd3320c59f421b9a7628d40bf850f03fa1fa42f28891087e086a3f4cbb5114e12ec773462996321794592421b875602bc10d8a7a8a2f146401a85171a82345c314843d0fde022a314c0351a82345c3f4808a8c4f2bc42b745179e062bac28b8eeb0c52145c57589d515f217845278627155518a65df8a53155e37b40bf862895d702cc79f85410926173428b8eeb15d62efc5298aaf02fe11840c68c5095d7150424985cd0afa3bc42f080350fd2293c555817f15d62c8c5774aeb8b3e250612c8d648ddb2ed466a8aee8c4f05fc05886271fb1145e28c80b31e7e1bb45758eeb0a2e3c0a376c0350ee2350468b808a8a2f145c4988107155e02c47ec89410d16094c3278393051e404a28bcef907562c8457c81070bc22edc55586ed15de16cc28b4b21806a1dc40fa85410aa215bc1d1808a95f317844974af18aaa144a575cf2318be1114389816b036a2aa601a8f2318be33ac2bf826d01152a2668a85128faf124c3eb46298c5230c245cc0af04ae2502313c6910d2a1aec3248b4c8a2f00d45558e050fd23f6445c872487a33e0457c42df84be053c31341c18382455a059c0350166169c16f8a8907a22e5c5c787db16422e2c5c9851716462baa28bc3ab1552363c25e82130b4635742a58fd1051e145a1e8c9cd01660b7c54483d115e12c8e14a872495e32ebc5938bbd07560cbc59184971e2613041098f2718aa2bc2591c7810e662eec57882138982084a544c0350b4e164c2a885370f761b445808a6b209a23b216fc2df151107060e086be954735145514aa98a1e2e52544cb390bca2e42535c17914d6308a16fc2df111d084e0ff85a30d66084c3638bf6911f2cec2f28b9c85bf02cc5a182df07a3274478b89d885bf0b542d3855108ce14a4368828f1602068c1e8888f0d6a0b7c32790a71551223e16a87b313ad0b7e0d186b50d7a193c34990a705be1daa1e8cb2316520eac3d986bd0d260f4454480af111d2d0e5a185e517652c068638b01103102ce0598ba28a2f12f435986511aba))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cfe0cd824c8cdb0b3c3364ad790f21b343bd40358eb63234172848f0a8a2b5c6ff8043006a3b5c03e473787661cdc15b8484967b13045af4b3b89da162c1f44b318a822cbe51a8b0380d201940ed480f8a8601a47cc48078a8e203a26cc4bd09b2201c2f64afb85ca337a568c17d0dfd10d621a8ad08e6f0ecc51e8742878f0f1c39b4a3f82a228fa4d3cf7f000d230605d80b910f1213642688c11b162dda281c7c50a05130e26189a6952b0a4c54a4abd98f21d82053c58b014d1cf612b873c91df123487647c58b6234821dac3b50f890f5e1eb88ee8597099c16542c3803e0b0a4a5c5ab1a19209e18e8826924f07cc55e460981f21822053c2c5014d23ae29e8ee88f5701943d5477f9e721dfa426c927109a05544a548d591aa0d1c06388ea905720ac2c8443188622c0c57e4431887a10c457d4b2988562b02582c59d0b3e2c1258cce731cde351c7348e6b1d2637aa581c42b1605273e2a189cf18210826782820896172fac1e78c0095e735fc4ba825d84ba21521ddc01f07764482487c5e1121d2bbe149827695d707fc5944a2f83ea28ba0ebc9cf03ad2b9e058895694ff37f40ee4a6b8a92332a530c32f0c8f069c0378d60879f2c2c05883cf0c8d294e61990e30bad1e562d987948e5f127c244872e949f127c7074a4b8bc22832524c5bb04c923262ca84c5119128ae2f088dc93b32cbc2188b3093ab16e457348c39836053c0a988c293a31ee400349cf88fa07624e5c2eb10f1269e263864292f30e8c04544118bca27120e8c41103a125861d8842291d71d0c1c688d482f305e429848d587661224459cd1f012e1212424c8311b6e3c42423c5e11b511fbe5b289808f27165c2c847858b2e0ecc2c8470980760faa104c20917d11ab602081dc8d4f4304126467d8caa19f2351c0ab029e368a088c20302220a22109c1d70426076232acced07cd194e3998395189118ee06988488443088480a45e9813a094228dc17d20211376147851a86e328ac5304301877613320cec3ab04aa4052079c07b0926051a059c0f3060218a405980f3060213740ce82931fa20dc42aec55d0ddd0dc62d382930a523f446ec85e90b2e15d422a87850ac6145c1b88637939a33fa1b8c1dd15fe1b3c02590e8833b18ec0ce80f3016618dc1b88fea8c6f137431b463b833a03cc05985a70b2e154429b86d10c161bbc14246378c6e274a305c53719950676180864d146a0672109c0430321067605980f30602137428787d3134e067430582130c6f23544c8897910ba18644e7419d8a86143c0fa87d30b4e165c2a886d111da06741c388b3094a311c22a83b12241137605985970922340486680050166165c24890cd01e643142d38d0d1a02063426e83b301b6258431b89d5134e26444bc885d139e27640bf80cb034e37e231bd1430365137605980f30b4e43142cb8491219a343426e89d486e3094c1b844dd9a0212444b0897902fe269c4c889d1139e27644e581fd0b4a137228fce3704a10dc65758960850b154429b884684272e445da8bad15de2e945db832f075a084a13ec2930b661ccc1428c488387154429b87570a5241742c485851d320a22079cf3f149636fc31d893101e6294c5dc8b2b177e3cfc05982f517322abc52781c3178628743298af2838707f403784bd034e070c1b8863704fa1b0408281070a3e2ec419687928ca70bd459585370dde2ec42338a6b17822eac25d85a309320eb4353463b9b7e03cc5298b2b177e3cfc0598597092212fc17a90cd17322f0c5578a4f0c762c64579463b834e0dc4853828f04ee2f0424881ff04fa04142d184dd17620ecc6038e45090a1c2410f44dd834e12f48bb832f0d8e23ac6f24371897a194432986a30c761b1426e8c7506aa147a079cdbf17722cac5df87ef1e7e02cc2cb87d31a0229245d882f512622bcc5cc81ff06e22f0425d80f30caa2f0c1978b3b03fe29fa32ac5510eae41747bb88ec81e72cac5d88931020e0a3c07986550d5a2cf21b8c46706e12cf63f78bb120362cee51a8baa850b0a148874b19989202cc2ae84be86e33c6c0fa854306e12c062f088a694d715442cb85b10762175c6118b0086e316bc2aa878114d623b41d3837116312ce62f08ba487a314dc2a885af09960f4468a4b29834e3792593c1fb1bb5292614a8a48964734042cb84911cbd29ae083878104ee125c1478fca925f16c424f85da908f29ac580461982a210cc30c4221820e0882225c931108e112c4974889893e222258ccfbb03b12be6252895502260a2a251c4a301152bb65c18aed1cae03b46f34aed970632aa575c9d512f2269c4ec81fd21792b661508724955b38d471583511c650fee2d2825707f52a965528aad06a60d446b54aad9e520d5c6b64aa59ade3cdc1aa8f2a954708941068e4a952b0a54547cf1f011529ee71485da94b30fac6ea83b108bd293e557817f14a529360df896081670c040598a4d0bd2293a528c15d2059293e1498f3901152936059830114970a4c524c2770a2528be1498f39145e28d668b808a945f0a4c79c8a2f16da1c92517c2931e720b5c2ba8fad0bba16141c3826d1c59275e2ec85890e3d273623c81190416377a01ac03514b1255601a8d80926b00d46d94849806a2122100c0350401248601a8cf2921300d46d84725806a1c92477c03515b1141e01a85068fdb) (ReplayFast.packedGroup 6 0x312414a81b3084a14e42ca85bb10961c6421c827d1a1e209415290e90552094c0548c89200205344008c79089617845d68b25160e2aaa412c3b105c62754320c2eb05c62b5a0d9c0b70366158c62441b38a1606ca180c8d519bd08ee18080230b1e0c1c21141b3847637240d9423b816e08ec2a381dd0ca6145a11dc0b71d0e02dc0d985390b76194c39985b3052a14fc2ca827d03621bbc154808317d60ec411d88bf0ae610145ab8b9e8ae70f746c1427d84fa37d20d9c5390c8206cc2a381dd0a8e16545428572836714e43208005016e16ec230853f150a06cc2d98bcd11291ba614881b48d1b1ba434647c783361cf641b8f668c8314e405b86410d1a16ec05b85390c822a140d984610106030441288711b72077c6de46e985222942320c29117e514e650e80b685570a5412ec5b30e4902de05b825d1af63a3212ec25d016f30141558dc90c8202dc5b185390d1b2a145384641855614e45178b628a730aac6e4853903f6190415580b7000a167c28585e11bba27b450789e312d626bc50683ab17d119063e382aa816f02dc5b142c189220b044608b528a730aac6e485388ae73e2c5c545398b763374155853f0b2a355c2cf85bd0dc21a342f08ab915622aac1678886816f0aac29c84bf098a066429c85951aae1544651852d11da005437480b685572bcc155425d84b20972155c57305562ff22b9c573055619042dd889a8db702c436d45738e7a190428585730db602c448682cf12151b6e2b88e270b7915ce36d86e10b7a15cc2cd8ae712211b6e34686db11a11cf674686418c8232ca38ac5bb19b919062cf90090b7a1b843208c0914551ba61498714888f127c37442558162095460442ab95e6111c2a38b630b7629f40fa873d084a2cec13782aa8e7b17844cd85e10a16331c2de86e10c82260c39e88dc96773c2c68c8b3a971315445c4444795e6111a663c59b0b3e2c3a660c2930385111e2858e210b7632cc2f0896b13a623744cd89e300de33041378447010635c2660c4250b7a1b84320873d8e7a219a659c5e11305235664488d4995f3a8c86d462391d601143114cab8b6220aa5e1c5390aa21bbc65540b78a72066426290351f4232745e181ad016d147e28f828897bb452c5ee4cab8a72328c652c1f70add328e2b08f6b19412a5e0d68a96993b06b45c44c8396c6326a63cc56106612f360328bcc98eb13e43bd4c5589ee38725e6c8251799103e3e69150849316cc124840f04a130fe271877a82f705ec2c84c3b8032006c26a4c33891642c20bdc17b084d11f623e8d34917f209467748af917e0cbc457441d9eba38dc20e4c3187120e1c2ee4bd991ca27a4037897294d3158c2ee45098aa216bc2844a678916419a448c8910bc622aa1a0c1a917b20d02531c5e111e11b4e7c18e4a80a3299c5318a6900a21b4a57dc537229927664ec85cc926f2bec49b83ad1271307e57985bc9837178457e4c058bc2266a5e9c5e117a52ff62f089ec95f70eac1d48942806b2bec01a4bf79be22fb25f9c15d05512fae14f84a50bb522ce7f68c1e907b0bec45544f391661ee4063848086870bec2794149868605223fec2990a51092e2d980d704951f0641e873f0f861e343fe87c110452fa60d3832f1d552f7e64282d51cf11ed61d487b497b3161440c4bd19b220ae426a4bc788be43d25e1c00f001a156c0d683450a652f06297853109a20d12207c3bd081e06542ed47ed80461fb404a841c977f23ac02086228487413c6ff402b8056090a388c2b90e212ef62e78be10a591c561a28c270e292cce00d82f315ed276623885d6829f05540a7492d9b0a24b221ec9d9085610f4599488989122222142c551050a175a369c4bb0da5053e0a788f0977705540a7895096fb2df444f815512a124b67488784913f227c5be892c918b32cc72483231cb521464628850976f39f474283231971089e212822702012ed6731908b0e852ece6578bb31cd113ce25d84f3220e136a1a1c34317e60b3c1698bd886870b441698bc6867f0ed424483431a3e0cfc64e4b7d82a2053c5be48c5918a054c44f4bb3863239aa5a1cb43195d0d0e00f84890686347a38ac55b0bb912762d8855b0e290df61be849c975f13ac2894ba9948e2e96810841c97470c6475a4af58bc22bd253bc5e114ed11ae235801f06952d065a08a16974317844374acf87723b6a180cacf0602008a2a9c4cb0aa52e7600f82f2888f2e74437844710cd2e7e29f84ec973b11342248a10973338d48938ca2972f393c4374b9586923cf4107423d8a2608f413b4b9187c6360a5b2c53f099213b2217cb6517210df619f808a850f0a1c662410186fa10e421740ed891e0dfa075c0eb1da203b470140eb820203ac7064b9399920c5c66340b783321b9405b4b919e663c5467442879d960c7476741af853a06bc1434b8f99863aec18e8eb6971b01241794b8b94e20a4c8164b838bc225aa5bbcea1063a3a925a1cb431cdd2db67448d55037a3afa45ecccd1dbe0c647714833997e330418a8cbc802300a401380108edf20cc3b78cf719cd10be5b68449085e22f25b6c8c5086e30125b2cb6519ce0c6c6714b65863e3bf25a6c54519952d1e88c913b0da12d064f4832f141123ce5a08f2c8eb302b416988f30eb12d1645e8c0502a225123b7c76f062a33825a1c3231cd12d0667483191e65)) (q (ReplayFast.packedGroup 6 0x20bc26b80b3168e220428784d7031a079c0aa825f12fe261c17d81631ca9079e12985ad0a1e1714212886310d6168425d910b06860bec35a854b0c9e1a5c34487f30da213d41478297092e079c42c488184a63fac26b80b30b2626f44e2867116b626e2421c25f10b920be433898304be27023f2c5e510b51eb631484d708da1e662f28da88ed3219c431886b10ba19c442f4247931205fc4b841d18b5a164c0e882468dab1b542e6473590be0b5443044db89b6214a125c01d040a092a38ec20715c51c562828faf01ad0b2e1018291059637d2374cc8907690d2e3f2834a83b307640ee816b0dd11b9e32984a50e651b864408f668d8705fc1a143718b16163c1b846b788861d3a13cc2d304f119c6168867110fd1aae84b82f107d117b61d484290f59167e28b81d884f30bec2d08fa319ca1a4424b86c304f2175a2bccf8119fa0dfa268c4d10c8515de7568eb1063a20ca2a7d1431dc903b603e80ec8a130b4438e44a98ed212a226dc17f10a912a61558a4887f30cdc0bc42798a9622ea0f3c3f903ce09e2236c4d701cd119e32d8e8e888b21ac131898688830b4c1688b4a887b0024599443192f22bea13dc07b16c5043e087828c80f72bcc03d414b8a0e38c203dc05100f6165c85c827a80f7014413d849308ce15248b08fc3028e2aa403d41478526376428085d880f7124c2a48fc322c2051c56c807a828f1c4c7fd844480f7124c2a4807b221a051c04b814a885709bc1c943cf804224820a5c14b018600344164089964a31a2010c021011105c66c8822902e109ee2dd84d7121609ec7a08aab078f150c0fa889484f7063448541ff8a7622a474e41cb895209ea028caf316c6014417a81ca80a301440ff83cf08620f1c2f08afd07a207ec56843c788560f1c5154431879e07fc0288e8d0b3e0f440be91570d761b9c38a85bc87a3275453e43cf80a20f441e78c1b03f6178485e8a64879f10ac1e383ce885716ec421890e87a307fc0288e8d0b3e17841e888eb16510f4626b85bd0dc21adc6d4915683ff01440ff83d1145617844f683c783f6167c25e8c090db6191431f86bb078e17b21e8c1ff121e306c2dd884283ff014425e8e8d0b3e17843cc81fe879f243c0fd90bd14c507fe55c8a8b150210ac51a8ac080a3072c0288549199601440e583d103fe0f3c14985e104ee2fb44a789110db605f45988bf6879f01441e881ff0bc21dc45f6894f166a0f3c51a8c0287af3a6c2bf88a90e690f46028898903ff2c840e5405183960bd402881ff198229dc0bf85e115de24420ffccc1131101461eb81ff00a2135c2f08bed088202ca028c0250396135c218859f08da10f451a83d10d561b6c2de8a3300a21b8221ec1fb0b3e00942a0857720d605fc2f086e10c8a376c2de86bb09b612e440c8f61146a1424585843c88db02940e54431804a28d421886db183507fe01289891d1a167c51a83d10bc22ae45458ac103fe2b2a1ebc8ff121e167c2f0893b11e224740bf8a291ac90b7e19e813d16b2162c76c41cb89ae0b7c38c83d705be18f40be846d03f609646ed8bd30396178437f8bd483972b4c68a854f031a072c4768aff001e24ac75e8b5088db0b7c57a43d785be178455842df96c62bcc16f863d196606340be85e111361f4c23683d7111228b21ebcb0f0b5e09dc3c0829307ae20bc37f8b1088db13bc6ed910b0af207ec41786b5161223ac1b38fc508da0cbc488489b8bc22e0c2dd8afd1087226c36d42df91fe210c47f863d02fa243c0fd82df0dfe17844a742df8c7a05f447f82df121e07ec6ed85970bc2253429b85510f0216bc68a89d907ad0b7e16f884384b2098c42142df921e167c2f0893b14520b7a5c1ca2d0c8a1aec26fcaf909bd23fe2f088fe96bf1e1c4164b2996522ae2113c297044d222632286bb1112137a5a8c53715a6305c284463d8c7a2d8a46ac1fb1c0d18f605b8f9f0c7a33545a8463d9216094c46a80b716a232cc2f085b304022d7c46e896b135e18f450e8a0e96bf36a45abd10b14192d4e0bf806f1aa12d46579890a8577143c15d4af989ae22221bec01b06f92aee2cb8f24814f0e3c05349cf872a2be21ebc54f157502e605c83d6918707d44e7472f8b621cba14dc29b11852cee14a8794895302c42544b278762315a592c31918c9242e4858ad78ca61da4045490b816e16ec485854303ea1dc444a8aab8b5e144a538c1a72289110622086da8e8f06a43a38c7693ab0a4c28b8557186223b2485c90b08cf2754659890d170605fc85e85e11bb6283c2338a0c93ab0a4c0e1827719662e0c0bf85e1122236844cd491196222c9c60e490d83f607f44c641ff83fe12ec215490b816e3e7a475c5b1040110ae21583a91c79188e4758623177e002c0078cdf1216163408c90c2921704f46c3834491ab05743d248c996b22d44460c38f011522fe2dd851291130b44059488799760c647504871803a046241bceff0fc91d96033806b09050aa63b283b905511cde0698be2816f02dc5b145e9840617a414447198bc24162346c889093e34e229cceef0332232432041158912045439b444b87522d7a154c23f0845089e2d985288367162c4608ca6816f02dc2dd81b3084a0aa442587190872124411390e501721902154c0b718920a540d984250a72112c2b182a8889714fc8168a7d16761a32154c50b016e) (ReplayFast.packedGroup 6 0x53402b80f101fe03946d78ed1012a205c0b98057029a03fc7688a2b017203c46d780e5012a314c06b8401081604746aa80650082133443c8b9b0dee144a08ece471d963b4c0918027012a035c1f7876d0dfe3b2485b88450cca0474766417380ae053407f8ed1145602e476980f11b5e039404a8067013a0ffc1f781731aaa091408f81511c6e44f4231808b1d7e126c0f586af1daa1a1c807838f1d9e0a1c7668353073505ce033813502e6022c3f18786848b02741f78ecb012a009c1228ecd0eda1bfc7648bcb06aa37ea122c09d07de02543b686ff1d9242dc332811d8bfe2a8444e8ece8173015c0a680ff1da228ac76980f11b5e039404a8c530b1e162405c8d55004e157c11f8203040a3b1c3b68ec914523b2c2828e4700ce04746db809d10620df444e83ef019e24847678b6d0489141609181050a0929de0f88ed49453102404e8e470246211453946ff812a1db4764802700ae1c0419184091f023b3c7b4809d1d9a3224723811f1089157e02b814d0dfd141653b8e471d8e009c76988451d9a07a475f81e303e23b0c2af8ed48173015c0a680ff1da203c46d7804100ca16342c480e5012a314c5148505047e080c10284091d8e02f406180b903d23afc067c1f1019e3b52540c09f102d28b67f78cc4916b0fd451642db91de0b6a018c8b50bf500ae7618e89005640740184a2b9cb228ac6624a778eda3b22015ccc500563a2253ac5f71a3929ce7c08ecc94cb3b3c1438ecb062a298e7f78ec894670c9418f8ec903263b2a516c37b1c0528ae07280f1080a0dec6d74a299cb2331437fc0e501e240846d743358b4e0a642ec41f383ce01ec19a41c183fa05fc8ab81a703821bfc35a81f304a6193c6cd82a493b3076415249d584de22224e5c8d712fa02ac43049c781be32ba127c6cd049d20662c681c304fe20620b5c653036a06c40b5851714f904ce002902d02663c6a4dfc32b01ee2b924dbc9bf136d270627582ec937f25fc12b8862936f079c4cb498f88f62f82422c2b106aa44a442280728edb0f8456e43118eda1d841878311003e03645cc494b801a436249ec93d129632dc18d8cb892970c7418f8e84927b3a0465a83271d052476230884b1b85244e3db8a12922312444a5490f876211542d58a3900260b8c5d48c4c920702ac0a88b0691e323bc5d3851116722eaa3cdc1a70f364052477c4d7016522ce18e80108f331e6407347df971e3664193831b197d062671d8dd0830f06240c380228023004402d47b983ce263a162c2c50a0e4172238c53f0693400c7f784ec858b1ee415b82c506923cf42388d82869314fc27687df030e1774003838f036a158c1a488070a7e075a3dcc7b9068d1f7e7f88ab70f731ee41c785dc8f5b16e43ef446d8096011441643b7892243d40098dd5076e22ca13dcd010b760bd413d81e709ae063448582730922165c2f1846d2132018c0598ea519760c9c18e83231d4e3a8474f90ab0f010f3e21780b2831f3d041e74181800a06c20a1c16b11e214dc86e87ad035a050c2718d830aa20a4c296848d1fe224ac0fb8afa828705ac3d681ad222a43744789095031e003c023804311de050c0c0892b1511060629b8551030215ba3d6c8f10aa21eb42468d830f5a05ac0c78047008623bc0d647ad91e243743d6818c91ff07dc13647ad99421eb42ee48f39b060632478c005153d232614988c8827b430c2c6813c8227044c6ab88eb8b060a322b5c56b03b905a66c8816891cf144405948d386a240fa462c315073910ce307866307ee240c0e740f59e123e0a074ca7511ce03a453980f5191d03a647380e918f910b6216843313d9225e66b8f0706323c023d4c9050bad038e44b87a901f2038c64c489f80162e72443c99b019627e2213c42707d120f649e889b063a31ea3b6cc91061d1d7e3af88f28d472d2449888ab0d462aba3add1192276175a14dc10108be0a6c644830f1e650a6e080845f02be39c444f8b45177620f414d4745910e3a7a39ec2071f6d1c262d982950e790dc63ad80b684c7161c1b8425f80c23fbc38441e784be079c3a286fb04c61dd20f3c51103ce1db412f48bb85f601bc6be48a9862244ec652426184c2280244dcd4b1c86352c69f8d9c9113057415347378b721b3439b80229103151c264818709d9210e64488088437122c10d471d8b721c72417c5931e451eb600a8be08ebb260c254c26310cd11de2ca85b30aa214a45c485d719420a5c611838d08ee129212fc4a904bd1d562ce859b180112a615584a88367272c0d9469789c206ca254c1e70a222b22170c2e105d21b320f3c1e709521dd434b474d816227d234bc1e704bf0aac13241e783ce1d1437d825f0ea20b2c3a68fe1084a135c12986970eba02bc3aa82d31a521c3c3b887408d2f36147f586e6859b21944df825f1301079e0f382ab105e1a5c12985ad0a1e171421287ad10860b4c2f2885b059a2712421c843136d1eb64dd825f10c10b3648987b283cf079c155882f059a1a5e2f28976859b34045c282531fd6143c5a3815f105e135c0598f710d2e1eb412f89c511a60bec33880ab1372369c562897905991eb62c98b5b0ed11a5e431825f13790d0e2f289c6859b150424782cd06ee414460a88c483cf1eb4314850f03ce20bc26b80b30bca216c4bb89bb138a02bc1698eed2215079e1298feb0a1e))) (q (q (ReplayFast.packedGroup 6 0x18b4301863102ad05ce7018173213624145b34173804e36bc093800101ba184430985ff0c5e32a41a78905095e3b4a0a5cca91aa904ee15b803f0e1904de2318f6a826b204c73f908c825f0d3c1a982ef008a3552091cb132032234a016c02d1f8d033e2b68ec2818f3b3c6628327050e1024768409b8842106204ccef501a100ce0f285011da9009e013802b80022172013c0271cb240040158ec918a6093c3808ecf0ace1b5484d40278066009c0604033a0023314019802b1d92000408f80991d9e026c86b8d548137053409a8141013502660a680990282017204dc679211d026604c802b1d924004662802d023e00cc0008d5522ce025403986010bee3084380850f213643fc249837e8133314c09b9098812b0d5444e8ecc806700cc013846080673b44013884b229e3b440138892805700ac019802718a6026c04a889f0132031c2618caa818f0264013889f08c2314c2d584e11075026601380951c0600cc765804901321164768409987ea23c418f814a806700ac013804920e6138404d8099056a314c41d84ff1db60c3a015cadd004f00040918ecf03923b4401988a7004e3b2c06782b507b6048c7679001198a0724768802b1c0600cc0008c530966129c72c8ed30722291c1858f8f07de031c72380d10c2a17e461090631aa9031e0248067025e025c34580c6819f400466281231d9e072476880271d9600ac7018033078a000476485e7162617cc30780cf0966098c72c83ef06e9033e0008b130bf6195c2fc86a5089e234c1f78a7280670c841938ec9198a0124030402b83923b440918ecf00560c841938ec9198a0f6c1f1825e8057072476881231d9e009c765802b1da6129c161402b8826179c7c8402783923b440918ecf078a000417c831b055e0fbc1d8837b012a0dac25984a71cb23b4c80080cf204210546628d550e0e057401980270276047c05d8ec9048a3b34366817300550dee15783b103920be47c9437581a21f24723436b83923b440918ecf06360b0e00088a6855f072476881231d9e0c6c45a88f084c7129c76981df87221292019cfc100660d5c23341c982463b3c131834f039211540ef426382463b3c1f08ec9049e0f140009001198a00b458985f50cba23bc16e424f8646400466241df87c23b2400083571aaa34640209051010233143d28323112107261f08ec902463b3c1e2800103923b2c8008f81198a3b34191802d16260d4415881de83930f8476483df02463b3c18a81c883bf37842fa41c98002228422f83571aaa010477980808247048c0e48ec921360e94482838903be345c0f4c6d108bd077e7698ecb1da20c5c1f88b2711e107361c183a483930f8c02e41819d120004662856d1d8606fc657413b863e38446104123891e0172000c00101f33b3c075c5610ada3b540f28ec2812711842488a5880bb314c84c4057a0a23312000c0571cb2057402e8ecb0002015c72c813b027e36bc0498cc501be380c0b180b91d920abc01480eb07de209a075c70901b502e662985cd008a0dd48a49113039a3b0c0ef8ebe81274144000405d80024144000839700ae39646298cc500ba024c6d78d191fe6152406780eb01720dac2e640cf808204ec7cb40b99fe6010409d8d1920c24192049ccc500ba3b2406f80f91c063b442048a8101ae007c62980db04c60c8c187900b0165017600080571cb2314c02e8daf01be03e4701837d1da101766838d188003015c72c816300ba015c72c80cf1c06314c05c8ec91fde331406f8daf217e3b1c6aa815d023e04bc8888e470126048c769800103d23b3475f852303920602091c1e91d7e255453b40cf80ba015c72c80cf06f636bc0918cc501f23b4422f80db217e1b82091d0a101ad033e06780d52042002c6d7812308123b4407c814b80c23312091cd55019e40846d7802f1cc6391c09280d500160fbc1cb8ecb02463b346fb8061050d048e06a8017011616c40a540cf9aaa02e4764805d049e048c08f8daf005e0fbc1cb80571cb23fbc66280f91da210242008ecb050e37dc76680cf217e34ac76340cf8b72015c72c8c53228642fc7638c6f019d093e38e83ef00ae396402e80b91d9235540248fef049e05cc034806b1d7e3b34161811f01790b0e6628397225607ac3008ed50cce064c76582871795093e662802700920fbc1cb82b7056a3b3476582871c723e5a0b9c049217e093a02ec0b91d9235547f78cc5004e048c08f805d1da203ac19380f91b5e0dec0b9824587de0b0c15a8ecd1bee3b2a0b9c12301723b247f78cc500ba3b4407c8daf064e05ca015c06b1d960124629841912423aa4015834f182505ce024811f1aaa3314013817305e20d3c0398a750c01017605c8ec91fde0e5c62982451c060174143837d856a2a04204830f01b6098c7c4405d8246047c6aa80b91d923fbc66280271d860df4744905b203a01721bec12301723b241be8ecd056e012c275818d05e234c4389437d8246047c6aa80b91d923fbc662802706a603fa122c123023e02e47648fef198a037c6d783e11aaa33140138397048a0a1c0b982ed069e03fa122cec30326079476a41739d86355427584e71d12077452640ff9f0a01ca05cc0ff064602e2091c057023b057472c40ff80c6355407f83570d0a0e7207fca75198903c606b8e0281cb0d5c330405780ae02e60318cc480af) (ReplayFast.packedGroup 6 0x9c6d78127000500be03983870a2e00bc03983870f12055c6aa407380223b3401c8ecb05663b2403986831f3a3b3a039c65d004e36bc01b80111d9a01cc7678387074a0d3c16d40738cba0d4416d402f80723b2c0088ecd004e36bc1f78405179600bc7014039a236143c201845e805f3e3406e401180223554017838306c60e92017cecf005e026400080391d9201cc6628b130bf6195c01780111aaa01d470180d7001600e4764806b01160e3c76a81eb03ca3afc4628ec3011b0d3c89f4075805e01d400080391d9201cc6628b130be6183c0e785071da501d60138daf011a023c078402f80723b24000802f0be62c4c0398cc4805f0fbc01c8ec9005e198c3078fc102123b2a039c1710023018c03a806d004e36bc03981251c8e031c66283ef00723b2401380011d961c04712801080e733140138daf00723b2401b8001000601cc380809521a901ce0018075004e36bc01c8ec9006e00bc84d834f00e63bd408440758072018c03a8f810e0101d601380391b5e01d4723812500c633147648037000243541a781c880eb1ce404e8e03021a3b4c0138daf011e00e476480011d9e01d404ccf811d9501d618a8053839e0fdc30b866b216d00e601780271b5e000401c8d5500ea3e047658a27000604947238fef198a0a1c00885f3013a380c219810d1da500e6022836900fe452415b82ef0ea633c2017c0270132355407f8039005e014c76483690169014e029811f01fe042c72385071da6009c6d78091013235547688001211a034430340538132355407f80390a0e3b4c0858e471da2009c6d7800100fe0d8c1b48c951d9e3b2419084a7079604d4227845307de16ec029815d0242396209ac0271b5e1a84068c60f07e604da017c0991aaa03fc01c85071da63b440138daf1d960fc4017807f069e0d8c1b48ecf1d923f0432d8bc4805f141c7698ed11d960fc407f80271b5e042c723809101323554000811f026a3b24068813b1d9e00bc47840ff8a0e3b4c19680fe826f017c701410b80d6042c7698131871a022a085c89d1d9e02646aa8ed10002129c0858137026239640ac86330cae05d4764802f205505d6253800102b218cc32b8321205504de08580991aaa0cb444e8ecf01fe3b4425380271b5e3b041b48ec9192a0f2c49d410b81323554196889d1d9e03fc01c8ed1094e01ac0138daf0002047c760834f06d23b2401b83cb06420e6c34286670c26197c339881307e60b6416e84531d96380c156805107160c4c36686a681333b440138daf0002018c66280991d960c7c61081751c8e0494304810b000604dc764417580c633140008ed101323b2c18f8c210bf21a9419680ff1da6009c6d7847b02ea3dac7bb8ec907de0f2c2284175865a018c07f8ed308f602641c68003023e3d745e48f8681330cb403180ff1da6331476880991c8e01ac251810c81330af40138daf024a18240e680991d9105c68288d5481ff3b4476680271b5e3314014800101fe05d476740ff87060e946298da481cb384402d40b5856e1bc4210402f8636026476540039d9e009c6d7802f000202d476880ff1d920c841e58aa101ca1804001824081ff02d47688ecf004e36bc01781711d9a0d4c07f8327145905c60b882b5016a3b4476780271b5e00bc000809903be3b4c25380ff21a60d3c6628421007e1bc20efc17101320ad451681cd804e36bc0178001184243541a78421131e093a0b8c0b51da23b3c0138daf005e01b40008ecb063603fc1a783531d9a0adc0b88f5f131e2b846138e4707ce118c0e68cc5021622ca0e6c2b7039905c67678ed100023b4c25390d3145902d676780271b5e00bc0b881df016a3b2c12f8a62816b009c6d7802f000210247018109011e18442ff8ff7154201cc05a8ec9069e0f1401f909283bf05c476780271b5e00bc03682451d963e04766835300e617f430286590cae0e7c7f78f811d9a3b3c0008ec906f21c5c23181df1da6126445642459d9e009c6d7802f048a3b2412fc357062a03fa122cfef02e33b3c0138daf005e000466290d71d9205c461090d50be617ec1a783530cae3b3403a8f811d960914769810d184e093e723846302150916000902b086639640b98e0282e33b3c0008cc521ae3b2414380991d9a44ac300861302121df43b04109804e36bc00083ef08122a0c7014059998a3a2400080591d8503460688027049d03461b490f90ae605c203ac3ef004e36bc0008075013210247018a830c2a17e46108a2c80eb01d45138ece80eb28b41228ecb004e36bc01783ef0002207402d860d0c4217cc2fa86630bfe0bf400180d11c8e049403a87f500e6333c08483c508c60d3c0db82750faa40d417687f7193903461f782b71d96091400080271b5e00bc02d85fb0cae17cc33182fd00060344701840100d6398c4608ed504be07c4763425f98a6061427080b281a3000440e861501a2073c7238ed3207a263a127c3691e16364c87c4245872e3fbc1434099818e3fbc04c41cd807e0bba063c38b1269026666281cd1f020fbc0138daf005200047238245069e0d7c1b480c71aaa380c092809900e5091687f84210e86142c17641cd9b3e3b441938ecf06be2412085c0271b5e049404885f30c3a042a0e4c0271b5e391c0928cc500023b2486b81cd1d9d05ce06d870902c5055e0138daf024e00040b9834f1952)) (q (ReplayFast.packedGroup 6 0x21fc48886bd107e19fc43383991e42214c036c8550df6060c4318feb05760484129848905a221fc43388650d7a1afc39383990cfe1924197835d0bca21b4036885b119229f428d885883070d3c27783ef0ed1033e06789d08007002c00141818f7628d20bac4cb09a105ce3b883d6827f0ecc09f41718e32321204ac09f012905ae0f98a4882cf16d411d411b939a046a0acc5b9055101a60348bcc82af16145de414b84662f7209fc01f067d04ee2218758826f02c41d5810704422de447b413594e218fa097c0ab1a85049e21f867b05aa222a092c5610f51048e1d587a114750486473811d9b7e276a086c2671fd503c62888a110b761dc44c1826f0726142c1478a0d10ce166c4cd89d3089a307c36f864b01e228d4443410b87ba0bb2084cb77197503fe89c80b681f72e240a1803681f31c2c0d28aa681e3096411640eb8522023a049c09302bd03966e085c31bad03761398b3e81af1b9c32640d1962a02da067c007134d031e11287ea817300141db40a194da0a5c101824903a602843ca40b59c7e21fa04ec7090496066a04dca1d00f502663858988812b08d406c4091915e232a047c2030a3d02360f38af2810300547bf4071898e13b202cca1514020bec4ed400780b2122c479800680bb165456f40078916360c003405b92ea25740bf899c800f016c37a805d091615040038339114623ac2e6405d80e21504245805c80e325e4038407589b621a2039c6351b52054c073407180b61bd42a08059000a122c0b3405f8822283202ec0091b0a2cca02dc05b067a122c2a0805f00b22b542e687dd170e0994135805d1895017e23d800680b71504245805b0b99017663885e301cd016e03489790b021f6402c848b0a82059a02cc541091617346c1805918be160c40785410a0215bc1d1852080b3122c3b28059091615046e7847e80b30b7c003405783ce2bcc4c587fb1345014e0f3895c8073079c4c840379c8202da018c5c30fbd00be2a089790add00b66ac809a805707d42a18653143a05ac2cf4029908e31c2013c88f0fe1004650a8445109e14946e14003802e007431d400180c633140008ec900560c8c07c400180060ad400083ef06161d8400183910f0100060318cc5000600b472c80111d9a064c76a80291d9e00bc00081090c2207c40f585ff03ca3b1c75f8ec3054207dc0db81c71b8a3552000c0291d9e018c66280011da20c9c0138ed3094e229a013c0291d9e018c6628ed1064e00c40178003056a00b472c80111d9a009c000840d11420574009812e806300a400181931daa00440168e5903e207947638ec3054207dc07d815a805f00a4767800303260ad40318cc5061623c41c8832703d23b42014c0032136000c0178d550e360e14013834f0052380c01b80310c4a018c0c04029800600bc6aa838500c633140138daf0052000449a8a831c8e18440928dee806337341d2400380c6000c6298cc500621c0469e8c53005a39640298003198a00c4380909d1aaa047c2b3856d097e270402c4031804e36bc014803900223b34765800101c9000e53280111d9a00e47658bcb0cd617ec029811f0006355401880271b5e0004452805f1989014e016811c80730fbc0168e5902e600c603180308067046408d800b003e1dfa018ce031d96004476680271b5e0004018803300ae2f2a019c03100a6009c6d780391c06023c0088ecd1d960acc00082870ac23b540198ed3039e184430b86750cd60ccc2a683028063014c66280391c063b2c1f783f71da600c407582868063009c6d7802900020174767803100b5017676580111d9a00047bb890508c60dbc6398d550cee17dc6104053804e36bc66280290072380c04780111d9a3b2c15980011d921c04029805d1da60fbc0388ecf1eee118c63986770cbe0b6a038c0111d9a000458985fb0cae3e7202ed0b700af19a430a8a82807303e41a780111d9a00b472c835306a235547648f0b027e02e2016c001005a03ac7678073095a355401c8ec900ae0d3c785811f02b218bc02e80eb1d9e01cc6aa80391d92015c1a78f0b008a02040088ecd056a04bc3a982f080af03ac0398d5500723b240168ecf095a000402b805d03263b540f281eb1d863afc0c1811f073e1bcc0ac405d81d601cc6aa805d20a20a1a02ec5f7004e36bc0008063114a331202bc0eb005a3b3c2568685073d00e607580731aaa00b476784ad00223b34000812300ad00de204871a805f0dbc84d402d805e3b4476980111d9a009c6d78039070e17c475f805d1d9200dc1e582b100ea3314192802d0bea197416c83551aaa0194280807080eb009c6d7802f1da2017476483cb1da60044766800100ea3b543b385011aaa019c1aa87730122391a03aced300720e1c2f881eb1d7d01765168ed300720e1c2f88ebf005e3b4402e8a3300e307ac76a405d804e36bc0148ed300720e1c2f88ebf005e3b447e385f50bfe01746aa812700e2033a02ec065096900e60178ed1004e36bc0008ecf096600e4662802921a500e60398170805f3b4c01c802f01d601cc0b8828680670e1c1d2836d00b900be76980271b5e00040178075198a00a402d85f50bfe00cc1c383a5069e0dbc0a540339da600bc0398d55008a3b3c00080271b5e01d4662802900b617ec32b80650066022c76183951daa07ac75f808d073901d67f7802e80e7) (ReplayFast.packedGroup 6 0x15044ce90571fae2812091c12300da06247f081eb1b9a02b46e580df0241048e7b8806d03123f842d581eb1b9a02b412985930592143c120812304aa09244f88995032627ba124c06d04a6092412742559cc60ee43f18c0d1eda03547d78286849f26640fd8ae7087e280a124ce6304a60eac0ce8255133a26347459077051625740d489a08247234446b88df11c207ec2d184bb1d16233410d812311b509067f7806d03123f840f5815d01d107ae2d58593018207ac1d883e505ce08ac27b8c2a831301b40c4824108920482120c50f0a2216ac7f0822b0b5601b412080ad05da20e46e54241845643a415d82a90452364413d422b850a07aa0c4cf7100da094c7f088dd1336278c055873b0c8a1aec0c4419384821cea0c4c50f0a222834505887f0241049e04d8f7100da094c7f08127218a06240c980af0a22093c48681211072037c4ab41939fc227b40c4c9110a1a243a093c127218a14447b8806d024211241298fe112220bb441c89dd073217ac2b0850f04923d2c0cf89f104563b7c2788f44824f026c86281271ee201b405783c5024211241298fe1132607ec288883912ad049e7b8806d015e0f14090844904a60d3c1cc82cf0e9e1a4434a866f0c920ca480a8c6d02420b3c03684491fc220842b0850f049e3d2c0cf89b109e23b7a04dc06d0b26026c0c4897b1306143c288898712222614090897d05da12ec09388211302123484c4189a18a026e2d58fe1013607ac287828481373dc4090806300da3f8415982ad013625f40568443191606240c982b50c4a36b4287851111da31042b78a4712b60a8c67d8406813704842d582531b9a25ec4c183990892026c13180d4855b0acc6fe8121119e16ac0368fe1056e0ab415d897d0886057438242bb87624484131841e856f143c7b742b3824201b4874897d015a110c6e582d3056314444c242af9d6e3acc18a8eba855b398c649841a84c7027c131427b84f6200a131c3bd003e002c13190e885170a34798828a85530ec46e390e8850f0ef441542859912030452383b1174909ee00580d483d707ac0604275861e1d8440442638f261384355425f9fde40041f640c983f6168c325868916aa08bc27a83a701922dca12ccf390a39093e51781d2849316ac7f083bb060a0152122c593219a3bcc002424381960bec21b83111c5e42bc6e842418eee1eca11dc8bd17260c9418f8edc845b08b47a88f4b0632342a116c22d1e8e0c7c67c422d862e0c9468142179a5e085a110c54303ea1e944ec8ccb1a31085e55980b283e31ba412141eb876231320f4c8d1131a26542ef899883cb1f1450f4153976e32dc1928e7a829f053c420887302a621da0a7c14f147e23a20efc9290bca25320e7c563066904e62e58138839b3b1466d41cb803200240c541c39e9e0d1a0c1c5e5135d05a6169880481cb02cc2888b011155037e224844313d902b64e580ad015e233a04dcd051c6a037c072406d972e0794028842502d21714129809b034a21a4036873510c2217c42a84bb0a2a1ad435e86bf0d26192410b83c916aa215c7f081ce82d3026c0d2886900da1cd443088550b3216a42d585ad10d6218c42b84bb07522352036cb97034a21a4287809b0ed2069443480510a1e21ac04d885f024221fc35e867f05a2244441f806d10a6219c2588f2080a32e5c02880a90136069443481cb1f2a070c42f81a508aa44040c190e900da21944368f5502d201d41978eb883972e5c0d2809b10be072c43181211222219c43081e5034a21a4168887f0e4e1af4196869317ae1dac43241cb839a2e5a0e1c50f0ed101460d288690136215402888610e6a0f4c34a8649038621bc02b85e3190e405442d817d00ea0f4442c41c38136072c04d81a510d2014439a886107a61a4435d885521e6255a028c1c3034a026c42f805104a607a443188670bc221bc88f849103be01b403a41e980a2094c04d8855039a21bc139859d121616f40be8dd2839b026c42f8867034a21a4090867103c901460e6805110c507364338feb174101460d2886901360734287886f0bc609ec42d8cd500a107361f781a50ed221a20e1c1c300ae026c0e5c50f00ae094c42f81a510d221ac25d8ae510c23fac3b441c3838621bc04d885f039603040e6806d834a21a403681e58a1e21aa0efc855043a1ddc0d284df10d1073606081a50d9e20fc42f885510d2214c03a8d7500de354c1f0812105a22d4a0e5c1c310de026c42a81a5039601d410e86450c7e1b1432781cd10b6214c2c98855034a21a437d85a70556215c0fd81d310b203e443688f90509074e66080048397072c0e7c85b039b179443341cb838621bc04d8855034a21a40e588610e6a255c0fe81fb10b20b2c42b41cb89223bca0e1c1a50136178c42d890b031a311c8928d010d9d026e43387e510aa1bec04d883f1c9e21bc2d381c310a60aac10d8a6b10ae2194430886703f6215437d82010e4a216414781070395070e727886f0b4e073442c8593036e026c1498fd11bb2001c0e18636839b21540d2886902fe393c43785a703fa143c43584bb18b21bf432886c701f221b4305818108b1026e0d28869039a1f5c04d886e839b069443481cd000a2164429886d038221520e6c8670bc220bc43741c9885209e20d2c511172d060e0c1860b10bd060e28888690a1e21ac090834f05a2)))) (q (q (q (ReplayFast.packedGroup 6 0x3ec42b183dd03ba414449e4153803e0814103853d01ba2c0c01183b50a72080c2c681e70762165c66f8427194e115431e813702a601840b6817502ce144a0bac23f046a22220b6c15f04e6049c28983071765054e1018ee5040e081458180230b1a100c1638b170b7208f206ec01f01920372072c76f01c2039206ec2050321009e2cb82f6803f007c22a8026803f007c3bd84c509a614f48748e4d1606030a013c553122e1dea00fc77b0aa6007c22a8916803f03742dc877b09a6007c01384c50aa614f40f383b10b2e063c0cd8b031d52012401d804101760f940ed852b02a23fac2b68175204a057c5c2816d02422edc193815282db32b40f68cb082a318f40af8273024e39a47368d4706aa27a2013c3b10b2e3cd475480bb004d037600f85b90ef6131406e4137976203945578b2b1772240c49840dd8a7a0ec42cb818f16063aa40208a7c803f1dec26985530b72034c00f829501b9007e3bd84c5003d03760cd8250804f14f479a8c8912421ab405e401f81a6081c00f800b002e00741d885970b72009c22a8bdb0d561b643f640278016005c00f83b10b2e16e406e82730e3a13e4013412f910a368a06ec0d3040e00742dc80dc824f2df44284115930640444d74103893e21245b440e989d602dc2888c9a8193032451a40e3941227d44da819d1315032e18d8704819303240658295189239042b18bf2819703248aa8f1d0b66079c3e68511191a1e7c41187c3102204dc720873e8193144420785110ee2072c05b8774818f01ac0328aa50ede1f6a061c49d011502e60568074815313a425f409b823205b204acda900ea054431a406f80c20cc2009c09b00da025403780131ee2030c53581150152031c036809b04a63f8409080b9133626644c98151073212641d684b70d621a6c2878fe3133d02e605c81fb0c321cec501863f075a192c1fd8fd5092e0a3c6a640b9819626044c1815117f2186c081406f8172031c7b8806d013601bc0658189053e0a8c71181e31c2d01be7f08f710136030c03680c712ea02ac037899d002629ac4c9812105a2372c7f780e9053e0a8c07181e31b7901be1f7806e8027031c061806d01360fbc7f0812701b6004c4ba80ab019201be286899f024209d46f140139fc23dc404d83ef0026030c063812701b601b4065812f1b1a02ac0c482a31c2e01bc699808300fa011464a406f80de06fc4bd8e01169a06320c4cd8d015637cc0a88982825f01b44ad861912d5049e06380c3002601b404d83ef1fc242bc4a58c890d72049c09780cb1c0206244ad86191a5906267f08f71013601b406180c707de42bc009894b19121ae4093812f019638040c48df302a236a20c4c2a31fe634cc0df8e16825f3dc47f089750152004c129809b00da030c06383ef215e252c64486b9024e016c10e86450d7625744ce90010e963fcc6a9806f1326455c30589a0824f02a41f7850d10fa048418787ab024e264c4ae88bb133d049e1f780cb048625bc69940c7802601b404d83ef1fc2234406580c7015242bc4a581270d72380431a850d032e2382093c01311ba026c0368fe111a2031c05488cf018629ac08a88db075a12641fd4115802632240618593091206ec1d985e705ee045427940c79ee2004c4678fe111a207ec04d806d018643d446d88dd019616941298bf90d3e17bc7ea81ed045d030e0098f7100da026c1f78fe1018202b421680c311a2233c46e88d70196207c6c684970d1e3532061c09b1ee201b42168013015a03041298fe10186031c4ca899b18ba351449181510d2a26340fc8dab0c560a7c70a812e818f186425589ec818701b41f789750196036c6c640b981360fbc7f080da8027026c0368013012b10dc09040138a2243147b8806d01360fbc1298fe1018e25ec05c8fab0d1e447485780950512004c4d48d4513b902e68628193018e062409380b91a02030a0c4c9e512f606344b1817f1c01030e4bd806d01862dac4ee40b9a18a031c28789e712f60624036809b07de3f8405c89dd015e065e12181208173164c2488d010176433405c40c7a18a065c17690c51a02164c24890cd01723dc47f085c1048a031a0cbc1931fc2026c1f790c501b6164c71588390922202c2f390cd0b0e163c1a590991559049e7f0809b07de431406d8193024e1b7400e800b003e1b5c38188391c5506267f090c5132626740c4899a8327026c03680cb1fc22674862899307de221c0c4cfe10136143c4cf86710241049e7b88fe1053e0964091c2d71fa103260c68d8d1b5a032c02d409b8136048c09380c91c8227ea064c06d013603244f58123024e06243eb89ff12fe3f844cb81fb0b262f3c25e89ab117227dc10d896702fe1bf20c4c44311e1049e04d897f00da03244f580af11b203044fc843f02a237a2091cf71013625fc03680c913d63f844cb825313be07ec47880af059e110c4ab40c9819212447b8809b12fe3f844cb81fb04a6164c86689ff1de6360c4b390bd13f5032604d88f11ee2026c28889fb1fc2265c28789fd0b46094c036897f11b202ac39d86450d7618fc0fd887f13be123c26c860b13fd026e04d81270a223dc403681891fc207ac6e680ad04a6143c09189950e7618fc6e68f711fc226544f789f1097616ac12981970191048e091806d03123f840f58dcd015a3dc403682531fc2164c090844305a6) (ReplayFast.packedGroup 6 0x27a45a08a170c8e26d2048c03900d9023e060815f024e04ba032c989156a241c5638a8d14c2289202ece651e65016e2ca8df5143a0a440998a50809b2e1c23987908087154468b8d230be22f0201cc121009a00e412b805704a63dc421280430a1e14444c38985097601744db8feb12fa26fc02d405d8a1e261c090867100b743144bd404d8072095c4678057009a14444c2803904ae015c129850f130e04847b88425008612ec02d897b0ce226fc4db8feb12f9016e090803904ae015c1298f71091e25f422c813b03022622026c03904ae015c158803904ae015c129850f130e01344c48121119e010c09d897d1fd625fc33882f512f501361e08056808700e412b89828073079c02b80390a1e267a01cc039011e12ec26b804300ae019402e804d0156079c129898d121a266c7f589970ce221ec4c989990436016c29a408f80ae079c288899c80cb010c3dc8057008600e406f805d009a02ac08f81e7131a26544cd81e90a22267425d82d3027626fc69489a1132605cc02d405d80861ee4029c25300ae3dc42df8200809b015c02681e7007e1d24484404d80ae079c2d3803f0e9223444c6899b078e010c01f805704a63dc421281e700a601344c98511133a016c25d853501ee0cac473404d8fae39044d081c11339010e0f38974807f079c12d401f807e165c29e85cd0186002400f402d807e182c01f853d097e00fc2938003005a0d045da872e805b165c2d883b1007e188c7c1802d0912301c33e8a4e805b00fc0d4853d0b6212743a38bc10baa1074016813c807f000c013845500263522013c3b10b62009c5b18a6b1a0200fa013cd01004e29ac2d883b1007f165c1008fbb1185009e2d88003076209c40af803f1cc6013417a854300861bbc04b846b004e0184070404d8016010e2a186ef023100fe2cb83b1180e000c2d88b5b024e057c138826508d62d04736403ba04e0772013c27104ca057c5b18091024e39b200fc0191dde009a001c04d00ba000c01d801f07621dec032803f0096011c1d7804321d2329c2e5808f03ea0764528408f84e62d842028780807f0ec42cb803f0b72427c02e4065807631d202ec543165d013601f80030a2501262dc859717a21dea020c57710660c8c5d1403f80761dec02485471606010406981b3007e0654001815d00c9010601d877b098601041ee83a0808300ec1d8805d0ef601240208547160600fc2648003003e16e41608cdf04e6066c60880eb0369010601d877b0082130a024c03b187d01061ef83a0807f00ec3bd84c709920ec402e8003003e16e40f3859717c6034c1d0848f0922122430f803f0e6e19040c38049008208840a8404980761dec1d8805d0006131c2cb81e70b722f8c06983a1091e00fc03181870c8212448748371081205743d280458d46049c5d9403f8a8e002404390cb160634441d284e5018d000e0018547007e115401d83b10ef601742728b031049000e779803f08aa00ec00f85b90762165c2e5848f092212241f18feb0ef60ae402284cf000611b4355404589aa1b4c006854e800716e47c484f918aa000c0ca808e807f115401d801f0b720ec46cb8a3907ca43a42f385cb1fd61dec4a5816f10862d7c02288b709f200fc62a40458b7201740cd8643007f4094047403b819200ec0248045040e0814101801f0762115401f880d21d100ee0248d01007501260228207040a080c00f8049009900ee01d8f411469019681682728077080c00f8045040a0ec401d83eb0a862d7a01dc1e70406007c02283010c7a04dc01d82050b9620b4581905100ca071c05d88c304e502ee05d87a5024d02ee5a186c9176501962e582050406007c2dc83b10b2e3eec1094049891e152457b80490ffe008c05e82bd10690136022803b040e0814101858d003e123c2a48af700921ffc01180bd058e03cc19c8464808b165c2a190df0a861bbc01d8465008a12440a240458a8601141028207009a019401182b520a219041d885971bfa31fc2dc81e7083e08d41e7404d803e080c1028d1309d6081400f82031a260644022c2050406007c02580451a2501261d8854900f213ec023882c807f0ec432a85cb092211b48748f9b16bd00ee2a184bf02b9009e2e581911605007e01d801f040e14f401384bf017900ee013853d0b2e012402380410076123c2b583808077009c00f80470a7a1634020813f03ba00ec22a8feb046a08cc11887ad0842158c296403b804e011c05d863d03ce007c10180490a7a010409f81dd007629f4139815f024e15b45a18136804f14f437780270a7a007c2c683b101ba13ec210852d001e1be2013c01f01ba16346dd83b109f6003c29e816d027e00fc01381c5151209b41a240278a7a007c2c680dd001e0ec427d813f02da080c086800903ce18f40138ec1008a04dc026852d122a16e40f3876f046a1404211404d83ce2f8449587e7046a1dba01fc52f157e14ca013c3b101ba13ec00f810d0c7a04fc0b68027007e018c026403f8012080c2dc81e7076200fc1ee81370e46107c11a84b5085d04fe29e86ee821b14f425f40dd8a7a12fc00f8205040e14f406e8b030046054c15a816d0b1a1b9429683b50406079c31e813f021a057c09b812702cd05b62dc83b108aa349c7f5410d803e081410380dd02a61b9429c810d1511059e29e81670aca29fa0b3c53d0b2e)) (q (ReplayFast.packedGroup 6 0x97202cc01d0192116a022c26504e6023a01ec01d0a22142c05b8025824227d450089e9146e0164336401d802a2d8c28891510a7e007401282e300e10096023802507620324285801d0a22004417a8d17156e0054186803d189a1444132853f07c213b45b286970f56054201ec0251a2e142c18680c9008e0aec01280c9002a09ac132801116c60bd4023801d1a2e2adc031803d211603542ed800b013e0a6455d8005010a13840a8403d82c604ea00ec50b002a00940648b630762345c02385951f06420c00e8c351fe21e5c8748ca7061a1154049826504e20112012c05d0a220bd402380150a7e142c454807d010204942b78f3f004a003422f806e804b062c01e8024810314fc285801505ea01f428880b709da117c2c5821f04ca0fa4139829a80fb005417a80e880bb00540fb404785ea14fc2d780150b6222a400885b316c6169c2c386cb008e12242428d1b223a174c0cf826b04ca284402c8e1b04462ba2023c011002a1b2c2d785b10b66169c29f88a904d609945b18b4100b23cba00ac01505ca0bac29f84bf00221654285851109c22ebc06880470b0e163c1d883b30aea06c43e0817b0dce067a023c0470a22142c29f84bf002201743468bc680bb144400a84e10a162ebc068886f1fde011c55e82e305d614fc25f85951b060f7402e85b3019209f42c880d70d99017613780ef01b616c415d40479722005629f84bf0022142c00a868d0bce144422f401d808e35da00ac0150a7e00444ac801d0192025a00ac011002a155c29f8959003a035c045402588be31e200ec0330d021c7a00ac0110a7e256400a829313ad005629f805d173e165462480250a22007405f850b1fe20c3c03e8587097e420c05e801480fb420c8018c490bb235dc06c88950b9a0f64046405d803a1444008853f12b212fc2ca858b0b0a35dc2eb808101da01f402e40bf9892025e0128a34803b004400e85850bae020462480250a2214fc4ac84bf096a3e9c271808300bb02dc04b401d98920034005820d001e144429f84bf0a1600445cf87bf15760c3c801803500ba0364046856f120a00742eb408d8ada0a8414e813b011a039202ec53f0f7e3124288800d0016083455d85d9003b161c00ac45f07d100462628b8900ba33040ab84c50aa201746608471143a14fc00884bf0a222d7400a8b890b2a0bac1728be5058a03fc0d6801d02ee036489e80bf15261d0c2e9892c817f0a8414e85cd07c604ea02ec011178600445ae8015171213147778b9f11fe408c3908153068900465c484c5002203ec5cf401180222d7400a855117121314777859500ba16c43ab80c917ca0a6417481ab0f79017600885510a22142c5c4847718860684132826b1a8200040f78f3a80232d745c48eef1982050c0cc805d15f62a5c51a800d003a2a1405f801082872e2407dceef028628d461c801198862e242628011198203ec0abd139173d03ee2888c4316ba00446608b890a1614fc2ca8baf00ba2bec54b8731150901761af90350359004623b85510a2209ac5c4850b034209940008b5d182a004450a8d4100b9004628880fb1a822e24285847703422d7460a85510b76292413580011e663cec278801082a707dc218412d9fe2420c1e140338fba0a4c2238005023204b4019413b81c221ba055c05b085500fe4408199036900be4c080ab005e1fbc09d815322161afc324803f059a41ac4cc40ab805e1fbc09d910b0d7e19240f3821d202226b44328227000a02ac46d4153805e25a20a2c5a70b2607945a3413b8a1e281a099c5a10d8500fe287802f0fde00fc4c08a071332442c35f86491442219201fcc2d0dcd00be0a2803f03ea1dc416b802e807f04ec01f40c5948a170c49e403f828a20bc2a181330b4e135c2c9850f01160e8c68b8e0b1e9e3f3c1c8815b112a00fc86381ff082e071c2c682f506f2220c7f7883d128624e40e48946807f0514099808b0746150c417815b1c160e447a78d17007e054c1bc8fef028a20bc09984d705ea227c0628119107a250c49c85ed1291054e2c990511a12053619881478b861dba0a2c1450a1e04cc4fb8a0313c219c450341459a2e135c407808a827f0e944828e0a827b004c89741338dc604cc059413b8f96179440d41338a222ec202dc05b005504be6238118825716cc0a3411f8b4e092c3e3409d852a099c04e410d9586249c0de8e968163280447289f501622dec8848adb0f461a52083c5b30b4e09bc06e40f78e9a262a06ec5b31e3215f42c382a5018e037407b848b058a03ac2ee84870aae24d206ec0c701220a942d3857d01ba041c2e6848b0726020c0c6890b18e22f646a741078ad20a9207bce090bba03ae250808a81bb15f42b48d5681a701ec7cf40c7818e0a9424b8a68819b282450884991401031e2d985a7019a282450889a31316031c4fa8c9f10dd031e2d380cd0122262c2d989a3054e0e4c4b9814d0176031c5048a1101a641ac50983ad169a37245ec808311ca35cc0958107094a173c1c68105136a32843ee40d38b4e262c2d989a303f60eb431f86491f8a2d542bd8f590982284c1968b5d142d03362d985e11336260c2d983930b4e02ec03d85e114060eb450580c7019a27b45ff806c819b16145a680d102fa3fc406684c1141e14dc0ab905c818f169c2d780c39496285205dca010bc227e204bc8e512e6) (ReplayFast.packedGroup 6 0x2de05e809e816302240908323016e02c42cb85950b8e172421e8978817b164c2cb840308ad02de04f80370b8e15bc0b28c6a811302dc09085950b2e0bb43b18088816f02dc3f08c68816f165c2ca85c70b9210f4090831d0ec625e4635408981120c9418f8c60813f15f4770809e816706fc4e3409f806e171c2b78555013d00de62f80630b2a063405f856d006e02f47c085c90b2a164c2cb85c70a26317c68a818d016e15e417680b3005221d2059c0b3024200dc2ca85930b2e295452f8a5b14ba10d452b40bd824200dc2c985970ada031c63383270179031e2b681210b2a164c18e8c5f031a00a462740b38b2a06dc0c680b2817f164c0148c28816f165401b85c90b2e171c05b80bf1f0224fc1bb883918c502fe09080370b26165c633831f08ba31aa05bc121006e164c2cb831d06460c9c05b80bd88ba31a205bc0370b26165c49f845d18c902ce05981b7006e16542c985971a8200a462840b38b2600dc74a40b18b2a164c2cb80ad811a0522055c08d110900de04f857f006e02b40598037013e15fc05880ab013e16542c98597061207d40c6808b10963144387874081671024058c5631ccd02b601b80ad0156027c2be8583049a0a746da4037815a02ac01b809e815b02ac66c8a348157317c0fb40a981ce01d40aa8da8813f16542c9851280a3024c04b8013084a027c01c8050813f024c4f984d70166025c009842505a6238c4c482ff14f226cc0be83d1048d025e0468a1681270d0c507408f8a76156c1fc4045808a023600a8b6280b316142c48058810b017477b4069897613046124045808a169c4c54059a01a17445a7405380a60992022c0450b4e27d2022c0590b4e16bc50a80690b6616c42cc8587008a020401f89a303f628445008973142e009408e89b507521304575887b0d3a0cb450484971a6d020601f8010808b016401f8011000a16c40228293020d01162d3804480b301642d38a1280b3169c040805703f6169c2d78a15097601a42d985b10b3215f45088a0113ea0ea404280b1136a01643d8863f05aa08544f48f230f6d02162d389f50b62280450881fb00d215f404289e9179e22145bf40858b4e16bc50a84bb0b321ed2040c5a70b66268a034c5a70b623502033c58f01fa3bfc51e405d80ba0a4c79c85b115b200d409587ce80bb00d4149805d0e66019c6ec405d852601742d98c49022217a427e814a80bb00d4149805d139e1764033c0810f9d017614989d4806b169c100851100ba143c009803522362414059806300da00e40a385a70026164c6c882ed045211541ea809d1545017636887330c9a0b5a01bc4fd189100d601a85af0ab21fe456c80370b6d00062788000808f2b0c0868d891acd00d602380350a25011e2d382010aa231247e886d10c9a44dc01bc4b515f500d600d8010802f02b40d24015802a006c034401580d2002400a8047012d0056034805d002a390400b8035006e10e403340378a8a123c1b882e503e100d600b8069002a39048418037206200d201bc04700d200dc2ca805d15ae138c0424017802201a200ac069002e01742ca8015092a1e3a00ac01500d1005e034801700d202dc271808c810b420c042408d80d202dc054805d00d202dc0239083039600dc2ca8a35010b03d4096888c808f080401bc069002216bc2d8859900d2017421c80470bc2260c04289af0eba3594046817d006d02364f684390b7a1b6c36f8937129a2cf44a7408580d2011c2f089ed00ba14fc2d884390b32162403d871f04a625642de82c911e901a603480d2810316c415180dc80ff36a408a407b8526031c100406999aa22fa02ec5bb00ba2bc4042849f00ba312403d8217010a01a424f805d189201ec58287d300fe17846d4808080d30234034863d02fa021424f807f00ba023c2aa84390bc2260c4d7875503e63592047c05d011a01a431e817d010a127c03f8c4900f62c1410485e1010302044c14069810a023424f84390b7630cc060845b00d230f2046c7a701d60216399807b00ba3e7a040cb0d128226ba03fc2931e72111c083872480fb16c45eb9153020603f42818ace80cf17844c189ed0eba1b6c46e405d8b2a019c02e84e91aad017602e806900ba16ec425806702fa17844c189ed095208742b886ea80d317844c18d9513d9019e2ca8a67016d017624483a10029016e34c89ec80b31684225403f8a22006c641403d96c6011201dc1d7036a003403f803a8037005c00d85110855006e00d88070b2a1fa43e9829300b6348c01e401b8ee228d428880ab0526142c02e81f50a8e12fc2888017003600fc2b7805704de018c22f913b085e04da01fc05d03ea165478d8547097e2d3402c803f1ff6131413683a4807f29f46fe803e80bb019c00d805c80cf165478d8771092a25e40fa87710a8e0b5c2b7405d9c82142c288802480b716543f487d30a16144400d802480b307d423e8c10807b230c0da8ffb1509006e00b85e101e1005e02d80098a220164064801d0a7e35042858009002e01c200cc3310241005e00c80170396066c59d81f700d1002629f858d069216cc064850b0eb6002427581210b66079c63c875f04621762004c0c9003a350402e858f0b1a00245cf82e10079002600e80670012006c03581cb124a3c3403480d703ed01c62d9808b112a194c0fb406f94361f4202ecf1d052e))) (q (q (ReplayFast.packedGroup 6 0x19e01a80110b4e00e468b813d00ee019c1fe893280ef043418640678022144404680110b4e00d409e8067024214442e1818d0122058c0318bb301521d12033c01100ce00d42d385110072037444f82f3001a083406887fd0179012e1d3840d039a04dc0254067806a00442d3806708aa44ba033c035006e004402dc5a7053229ea01ac01100b6004c22a80db0c9a022c00985c30b4e024401c8455168e0484288820f00c60e1c1e3876f031a0f74562810900ea038405f803480b70044009864d007b28d422c403b9f5e032201bc0110b4e04f400885a70076325c01b8a8f1fa100de2ae80390022169c01b811100b6116475e803d0205016e2d381150385012e4b2897112d639744b6403b822200ec09f80108077016c00885a70072012c01e803a80b700dc00885a70a2200e468083b3091203a45fd848100ce1e1201ec10d100100ee008851105da0484025803b200600f2025c01111da0cd201ec091007900ee008851105da048401d804b20a2006608e80188097304400881cf03a900ee01b80110b4e03d40d8854300763534237908e807b051c63c403b822200dc00885a701ea06c401e83350baa445c2a183bf0386120c2468563007500f6009821b006a320201bc0110b4e1eec014cc970115009605880a4802f05fc80886450c7e1b1432781fd01f1004602b80170022007601c8512802f057401c80c3012e130400b801d032a064c3bc803c802f00e406184c1002e01140b9816702ae24346778153034e00bc0bd80f7004a00a4048809f0bb100a624b828f08d2022c64b8014804b175c2ed854b09b9005e0b280390052020401f8121003a011404b853f02ea054c01290551a2e005455b80ef006e005c115809104de2472014c04b0052015e00d8c828097065401c80c317ea057401ec1670122404201cc555007a142c09080570a1e0654014803903023af404b801522ae1af433f8165032201f201cc50b04ee012c14a850f00ae0634014803904de117c0808ea680af012c287801a8097143c641403d8a82143c025801b016200f2025c50f04ee15043c085551996012c1498a95011e06c468b838d0a16025c22b8d41031a00a43ce404b8a1e02fc2498541007b332c01e40439bb203b42ec402d8bca05d2013c1830311008e02b801b0a86016c011802d012e00fc14b8d01004e29ac0b8804303b63b947608787001609ac06c813a8087150c3778015065e006c680819502fa02b40fc8af92266398435a82811f8a20a47ac8260805b00b4011c0230086150c02d809b03b62c0c01180570036034c14b804505ae09ac04585d71a2e325c79e8391092a012c09c807702820364146813b1fde1bb204dc02300b605f40218097007e0654407808d008a006c2a181711cf202ac04d81130116005411b820e8137055428c8176811b203c51a40438a86010c1b3404b8416043a011c0b10119008601f880f000e311c010809b019e008c03c804b06f102b6097828c811b006c01e405b80ae006c14181a9012e02b40798007002a29ac01f819500b60eac0908e5d015e02344c140af832a0b4c83b40ad803605c409081a9012e00fc0ca84bd04fe068c39686b50d8214848ba80150e52325a055ce61031e254c73c405782c6006e0cb8121003606542a18b9700ae118442580c7015a02ac060815d02a60864169817d1b9629f41b982ec815b065c02b8b970242006c0ca81f5029202c400a80ad02ba05d40a98165043202bc82a817d01c60d8404b419783ea006c2a18627003629ac48287810a2502360468bee832b02345094069811a01a2012c08d0049019604680648277023409d40f7811a03da066c08d0199038e04680e2824f02340934193811a244a0c8c08d146d063e0468bde831702343cf4189811a2c7a0c3c08d14bd06160468ab482f702344724177811a25420bac08d142105ce046877482df02343c6416d811a2cb20b5c08d0f85059e04689b482cb02344f4415d811a262a0acc08d1391055e04689a282ab02344a24153811a27d207fc5b3052e1cac13b8203051200fc0698479009a03fc08c4151892a031a0a5c3ad1f6616847df41498a8603ba0a1c14b197902e60c680910182042405c88148197226c0658c7a826f04dc0a181490372052e756831f1d65052677d831f112d050e09b83250632225c0dc8eb6826f04dc09681b919ae0c5c6694137997a06e4668412d997e0c5c661412b855e04ac75883171d6904ae18d83211d590476048814682370784036407d85a20d6201bc03700f9045601b8836822300dc619410d806e0afa083c0371f6103fe01b873c81fb00dc38a40fb806e056207ac0371f7503c601b871081df00dc6ab40ed806e046a075c037030903a601b8d5e81cb00dc44140dd806e089206ac03720e1034e01b8f1a81a300dc76d40c9806e164201cc16b0071031e01b85cc817f00dc85840bd801a003c26a40b7806e16e46938590816715442eb40b1806e3c8a044c98308760f32017c0372171005600a80890a22302c0178088802b02242888015005e2dc2044c01501122dbc2f08b74811317942f18c0e805b00b41b34039807221ba00ac0150111027e2a5879a811328240178511140900de0318e19006e1f846174037813e00dc2ca8597011202c405b8c5b18ca0bb449f82b508260d3c61b8b8d1446311461e80b318a1) (ReplayFast.packedGroup 6 0x287401d808a800700042888003101e001c51782ab0021001e00080031a0202c409080070882150c077801513760eac01c800d153a2a4405a8088801b003452186b71131003634886bb138a14544dc40078a22270a001c511000e002c007800d0026000c14780e703ce005c4bb80e722161afc32481e72022269200bcb1d153629045c081fd026a4042009c0070016003c28889c3000e002c00785110b4e14a43f9854b001a039c88586b50d82004c54380991431004e003800b03ce144400780e7001a442c35f86490ea21fcc2a5872b02424044518813309462c6a007c001055630b43d380d6801b00e44e2400b94de0002003c511031a04842d38001007200440cf802f03a600145918819159a039c2a880b305da0514048801313890006003803900be003401c800b0b4e001c00b80010eb62004007912f0b86102422a809102be018408d4001801a144400b85610002001c00c85c3003a04840c6809102be3fbc084807314890076090818d0f32018c0204019801a169c0058007225d005e048800d0a2200040038799001a169c2eb80390016001c00b911b225d005e00680010a22063401c800b033e001c1348e50802739442e18013009e04aa009c7450b8608b40a1812d047613c41928eb6801b320c003c00b0022000466082930fba0034003805d1ab6158c2b480c70bb21774239858910e206ba003c00b0022330400087dd0526001c17a804500850036000800b00223304019807b02220212005c00b020e006462480930b66000400480190fe60a5c0058c4903ce0484006818d00261e640af806d109a394c2e1823915da395c12f80de80271fcc14b81e70b6631240008016801b025c01381948017172c00085b3003a002c62485d7001a325c08881f715310036252808700e1002e00085b30032002c01c80090a26170c3d781b1031a00743ad812103ce15842b18459013a057c08f83dd0baa051c07e9005008e053c58c400b8b6600e400e875b00320004004801f0ac204840c685130026057c0108fef200a0184800812b001a002c05e86352096028408b80ca80430634012893c803f00742e58019000200242d987f31892175c14b801f091e2414652401f9126008400f8050804303040af884d0f1636aa00fc5b303ce005a00ec039003a345c02a401d803e006400080090b6600e40108015006e2e1c011801d05ea00a4202802b0baa144c01c85c303a100ae00085b3003206c400481e7189200c42e1818d00c6019c0af81e100ea1e0a014c01d05ea008c00085b3003200e4004801f004200dc5c381b1024200ac3f980310b8a00a40c68063047215b41b6804b083d00c66248c82805700040048039024215842898029800200240f38629031a018c0af80c5004b02543ef401d800200e400c80090b66007c0108037170e005409081e7092a0ec401285d90a96158400e802908aa02dc7f54029812e0654284805a803b163405e80490039009600f8021092a000401c8019001216cc01b8b87052a020c012858d116e012487484551905009614a8019000200240d881e70ef607e41188feb012e065403290bd00dd008e00f8021024216cc3958023004a12541d880eb12c1009639982f5190616cc2eb85610e66000400481e7031a018c0af80c5017202540184023803200040048039187628d2010c5b3009a040a00fc03921fe007c497849f1d7a11d405380fa803f00e487f806b1a2e006400080090b662e541a6897906ca003c00ec12103ce144c030814c80330004001c5b30a6e15443dd8227016604c40bc40018a86031c00c801f143a089c0f3801d016614a414787bb0aa200fc2a180391efa00040128431067628d417a8979094a056c529833703fe14c425c858d0346071c1bc8fef0242144c07280c5107a24dc0ef80210006260c45888fd120209e447d40219236247c0e48918800707f485386510d66168446c40018032007c3dd80290006006400f8a1d03ce007405985510a8600e4252816107223abc01080c3024e09cc73a80011cd5008600c801d0166007c3dd8003094a0e4450e8161096a079c0908063170a0312001c01f0032150c6918002803f00643dd8011146a0d9a00ec5b300b2004200cc03f0a8600e400c85890b6616c402285a70022008c06180970036065403482890dde041400a8053017605ec0ba815d019a049c80d814b02521aa4108863880330074008803501a600fc2a180390032001c17a801f0bb2175c0118979006e15bc0108a350eb612947a7802b051a071c1bc889f01aa02f4078402b84fe01f40ed80790dd9007e01a82d68033034c00c8495192e00d40454019803a00442a1801f0dde15d400e801f00ae04940908039168e034c01f802b00c60062015c10b225d007601f802b0039000e0018150805703fc03b802a80fb0dcc70f81da80ef00fc046402b80da048401c81e700561d6c040844902be2e1403e841105f601da040c15f141a2e144fc843705f601f673585c31d05019e4c4806700fa2fc200bc0810bca257c4bb8017134902064c189af002e25aa03ecb37118e3d5c60c4067812601b467a81fd002e25948b9896a80b7061c0b680170309009e013806f002e3982014c5b3005100ee04b819502de05ac00b818a806f04647ae80a3007500d601f880e802300440338035006e016a03bc5e51379)) (q (ReplayFast.packedGroup 2 0x27b45918d011b5201fc32286bb16ae282a001c5e5000500260038003000200242a18be7002a0eac00681210bca002c4d7400d800e144440782970245002e4c181e703fa0d6c433400983ce001c09085110006002c2f28983135e36a40b48a0a800f00b4001c00302b2000400d81d30022079c2d980090ca6) (ReplayFast.packedGroup 1 0x385a70a220004001801116460014407803d027900160038011000200142d380b30f762c8c09e84a308b1000e0038511000200e40f380090006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29048 : (runProg 6 (evenMask 217) (s29048,get4 s29048 0) p29048).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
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
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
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
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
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
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h20 h23 h64 h72 h76 h79 h84 h90 h94 h100 h112 h116 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u23 (R u7 Z305 7) 23)
  have u5 := (R u23 (R u7 Z309 7) 23)
  have u3 := (R u23 (R u7 Z312 7) 23)
  have u15 := (R u23 (R u7 Z314 7) 23)
  have u39 := (R u23 (R u7 Z316 7) 23)
  have u87 := (R u23 Z1129 23)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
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
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s29048 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4556,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u57 Z1250 57),(R (R Z5163 u20 20) u84 84),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2219,(R Z5797 u112 112),Z2219,Z2219⟩,⟨Z3375,Z7211,Z3375,Z3375⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4793 u76 76) u90 90),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1485,(R (R Z5320 u90 90) u112 112),Z1485,Z1485⟩,⟨(R Z2344 u125 125),Z6738,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3679,Z7469,Z3679,Z3679⟩⟩,⟨⟨Z566,(R Z4946 u90 90),Z566,Z566⟩,⟨(R (R Z1790 u3 3) u39 39),Z5471,(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,⟨(R u116 Z2649 116),Z6866,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨(R Z3992 u76 76),Z7663,(R Z3992 u76 76),(R Z3992 u76 76)⟩⟩,⟨⟨(R Z885 u20 20),(R (R (R Z5080 u20 20) u84 84) u90 90),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1976,Z5639,Z1976,Z1976⟩,⟨(R u121 Z2952 121),Z7038,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4224⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4642,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1346,(R Z5202 u90 90),Z1346,Z1346⟩,⟨Z2240,(R Z5848 u112 112),Z2240,Z2240⟩,⟨Z3446,Z7254,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4838 u76 76) u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1640,(R Z5350 u90 90),Z1640,Z1640⟩,⟨(R u127 Z2441 127),Z6759,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3725,Z7524,Z3725,Z3725⟩⟩,⟨⟨Z653,(R Z4979 u100 100),Z653,Z653⟩,⟨Z1829,(R Z5521 u100 100),Z1829,Z1829⟩,⟨Z2748,Z6894,Z2748,Z2748⟩,⟨(R (R Z4050 u20 20) u84 84),Z7723,(R (R Z4050 u20 20) u84 84),(R (R Z4050 u20 20) u84 84)⟩⟩,⟨⟨(R Z969 u87 87),(R (R Z5098 u20 20) u84 84),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R (R (R Z2055 u8 8) u39 39) u56 56),(R Z5668 u100 100),(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R (R Z2055 u8 8) u39 39) u56 56)⟩,⟨(R u57 Z3032 57),Z7070,(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4316⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4734 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1384,Z5241,Z1384,Z1384⟩,⟨Z2256,Z6202,Z2256,Z2256⟩,⟨Z3564,Z7300,Z3564,Z3564⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4883 u76 76) u112 112),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u65 Z1701 65),(R (R Z5383 u90 90) u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2518 57),Z6801,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3784,Z7572,Z3784,Z3784⟩⟩,⟨⟨Z696,Z5019,Z696,Z696⟩,⟨Z1911,(R (R Z5591 u100 100) u112 112),Z1911,Z1911⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6928,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,⟨(R (R Z4124 u20 20) u84 84),Z7778,(R (R Z4124 u20 20) u84 84),(R (R Z4124 u20 20) u84 84)⟩⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z5120 u20 20) u84 84) u112 112),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2128 121),(R Z5700 u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u116 Z3106 116),Z7132,(R u116 Z3106 116),(R u116 Z3106 116)⟩,Z4408⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z4758 u20 20) u76 76) u84 84),(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1407,Z5268,Z1407,Z1407⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),Z6602,(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨Z3641,Z7427,Z3641,Z3641⟩⟩,⟨⟨Z549,(R (R Z4916 u20 20) u84 84),Z549,Z549⟩,⟨Z1744,Z5435,Z1744,Z1744⟩,⟨(R u116 Z2589 116),Z6840,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3859,Z7613,Z3859,Z3859⟩⟩,⟨⟨(R (R (R Z808 u72 72) u79 79) u112 112),(R (R (R Z5061 u20 20) u84 84) u100 100),(R (R (R Z808 u72 72) u79 79) u112 112),(R (R (R Z808 u72 72) u79 79) u112 112)⟩,⟨Z1952,Z5612,Z1952,Z1952⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6976,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,(R (R Z4156 u20 20) u84 84)⟩,⟨⟨(R u23 (R u7 Z1135 7) 23),(R (R Z5140 u20 20) u84 84),(R u23 (R u7 Z1135 7) 23),(R u23 (R u7 Z1135 7) 23)⟩,⟨Z2177,Z5755,Z2177,Z2177⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7178,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩,(R Z4478 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4568,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u121 Z1279 121),(R (R Z5170 u20 20) u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2224,Z5812,Z2224,Z2224⟩,⟨Z3413,Z7221,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4801 u76 76) u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5328 u90 90) u100 100),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u126 Z2380 126),Z6743,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3696,Z7491,Z3696,Z3696⟩⟩,⟨⟨(R (R Z620 u5 5) u15 15),Z4953,(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨Z1808,(R Z5481 u112 112),Z1808,Z1808⟩,⟨Z2665,Z6878,Z2665,Z2665⟩,⟨(R Z4006 u76 76),Z7673,(R Z4006 u76 76),(R Z4006 u76 76)⟩⟩,⟨⟨Z909,(R (R (R Z5084 u20 20) u84 84) u90 90),Z909,Z909⟩,⟨(R u71 Z2013 71),Z5648,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2957 121),Z7044,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4236⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4654 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1358,Z5213,Z1358,Z1358⟩,⟨Z2244,Z5974,Z2244,Z2244⟩,⟨Z3456,Z7267,Z3456,Z3456⟩⟩,⟨⟨Z440,(R (R Z4843 u76 76) u100 100),Z440,Z440⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5355 u90 90) u100 100),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2461,Z6764,Z2461,Z2461⟩,⟨Z3737,Z7530,Z3737,Z3737⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4986,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1839 u52 52),(R Z5527 u100 100),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2761,Z6898,Z2761,Z2761⟩,⟨Z4064,Z7742,Z4064,Z4064⟩⟩,⟨⟨Z1058,(R (R Z5104 u20 20) u84 84),Z1058,Z1058⟩,⟨(R u57 Z2086 57),(R Z5676 u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3046 121),Z7077,(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4330⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4741 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1389,(R Z5247 u100 100),Z1389,Z1389⟩,⟨Z2260,Z6322,Z2260,Z2260⟩,⟨Z3570,Z7329,Z3570,Z3570⟩⟩,⟨⟨Z493,(R Z4892 u76 76),Z493,Z493⟩,⟨Z1712,(R (R Z5397 u90 90) u112 112),Z1712,Z1712⟩,⟨(R u121 Z2542 121),Z6811,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3806,Z7589,Z3806,Z3806⟩⟩,⟨⟨(R Z703 u94 94),Z5032,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1921,(R Z5596 u100 100),Z1921,Z1921⟩,⟨(R u126 Z2818 126),Z6939,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R (R Z4132 u20 20) u84 84),Z7808,(R (R Z4132 u20 20) u84 84),(R (R Z4132 u20 20) u84 84)⟩⟩,⟨⟨Z1106,(R (R Z5125 u20 20) u84 84),Z1106,Z1106⟩,⟨Z2140,(R Z5718 u112 112),Z2140,Z2140⟩,⟨(R u126 Z3205 126),Z7147,(R u126 Z3205 126),(R u126 Z3205 126)⟩,Z4434⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4762 u20 20) u76 76) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5272,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6638,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3647,Z7445,Z3647,Z3647⟩⟩,⟨⟨Z553,Z4924,Z553,Z553⟩,⟨Z1757,Z5441,Z1757,Z1757⟩,⟨(R u116 Z2599 116),Z6844,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3863,Z7633,Z3863,Z3863⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5065 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1957,Z5619,Z1957,Z1957⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6988,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,(R (R (R Z4164 u20 20) u84 84) u112 112)⟩,⟨⟨(R u23 (R u7 Z1143 7) 23),(R (R Z5146 u20 20) u84 84),(R u23 (R u7 Z1143 7) 23),(R u23 (R u7 Z1143 7) 23)⟩,⟨Z2186,(R Z5768 u112 112),Z2186,Z2186⟩,⟨Z3319,Z7190,Z3319,Z3319⟩,(R (R Z4488 u100 100) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4584,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1296,(R (R (R Z5176 u20 20) u84 84) u112 112),Z1296,Z1296⟩,⟨Z2232,Z5826,Z2232,Z2232⟩,⟨Z3424,Z7240,Z3424,Z3424⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4826 u76 76) u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1580,(R Z5341 u90 90),Z1580,Z1580⟩,⟨(R u126 Z2393 126),Z6750,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3712,Z7506,Z3712,Z3712⟩⟩,⟨⟨Z632,Z4961,Z632,Z632⟩,⟨(R Z1816 u100 100),(R Z5490 u112 112),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6886,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨(R Z4014 u76 76),Z7689,(R Z4014 u76 76),(R Z4014 u76 76)⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5090 u20 20) u84 84) u100 100),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2021 71),(R (R Z5656 u100 100) u112 112),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7053,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R Z4262 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4668 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1368,Z5222,Z1368,Z1368⟩,⟨Z2248,Z6030,Z2248,Z2248⟩,⟨Z3472,Z7278,Z3472,Z3472⟩⟩,⟨⟨Z459,(R Z4859 u76 76),Z459,Z459⟩,⟨(R u1 Z1666 1),(R (R Z5366 u90 90) u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u64 Z2471 64),Z6784,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3760,Z7541,Z3760,Z3760⟩⟩,⟨⟨Z680,(R Z5000 u100 100),Z680,Z680⟩,⟨(R (R Z1893 u5 5) u39 39),(R Z5544 u112 112),(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨(R Z2769 u125 125),Z6912,(R Z2769 u125 125),(R Z2769 u125 125)⟩,⟨Z4090,Z7749,Z4090,Z4090⟩⟩,⟨⟨(R Z1073 u87 87),(R (R Z5110 u20 20) u84 84),(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨(R u121 Z2112 121),(R Z5685 u100 100),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7099,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩,(R Z4344 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4749 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1393,(R Z5254 u100 100),Z1393,Z1393⟩,⟨Z2266,Z6386,Z2266,Z2266⟩,⟨Z3593,Z7378,Z3593,Z3593⟩⟩,⟨⟨(R (R Z515 u3 3) u15 15),(R (R Z4906 u20 20) u84 84),(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨Z1724,(R Z5404 u90 90),Z1724,Z1724⟩,⟨(R u121 Z2550 121),Z6821,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3833,Z7593,Z3833,Z3833⟩⟩,⟨⟨Z771,(R Z5040 u112 112),Z771,Z771⟩,⟨Z1925,(R Z5601 u112 112),Z1925,Z1925⟩,⟨(R u127 (R u120 Z2853 120) 127),Z6951,(R u127 (R u120 Z2853 120) 127),(R u127 (R u120 Z2853 120) 127)⟩,⟨(R (R Z4140 u20 20) u84 84),Z7829,(R (R Z4140 u20 20) u84 84),(R (R Z4140 u20 20) u84 84)⟩⟩,⟨⟨Z1118,(R (R (R Z5130 u20 20) u84 84) u100 100),Z1118,Z1118⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5732 u112 112),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u127 Z3255 127),Z7154,(R u127 Z3255 127),(R u127 Z3255 127)⟩,Z4448⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R (R Z4768 u76 76) u90 90),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5283,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2323,Z6715,Z2323,Z2323⟩,⟨Z3658,Z7449,Z3658,Z3658⟩⟩,⟨⟨Z557,(R Z4930 u112 112),Z557,Z557⟩,⟨(R Z1761 u100 100),(R Z5448 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2632,Z6856,Z2632,Z2632⟩,⟨Z3875,Z7638,Z3875,Z3875⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5069 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1965,Z5626,Z1965,Z1965⟩,⟨(R u57 Z2940 57),Z6997,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4176 u20 20) u84 84)⟩,⟨⟨(R u23 (R u7 Z1149 7) 23),(R (R Z5152 u20 20) u84 84),(R u23 (R u7 Z1149 7) 23),(R u23 (R u7 Z1149 7) 23)⟩,⟨Z2194,Z5775,Z2194,Z2194⟩,⟨Z3341,Z7197,Z3341,Z3341⟩,Z4516⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4622 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1312 u58 58),(R Z5195 u90 90),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2236,(R Z5839 u112 112),Z2236,Z2236⟩,⟨Z3433,Z7249,Z3433,Z3433⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4831 u76 76) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1600 u79 79) u87 87),(R (R Z5345 u90 90) u112 112),(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,⟨Z2402,Z6755,Z2402,Z2402⟩,⟨Z3718,Z7514,Z3718,Z3718⟩⟩,⟨⟨(R Z647 u79 79),Z4969,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1822,(R Z5509 u100 100),Z1822,Z1822⟩,⟨(R (R Z2740 u54 54) u61 61),Z6890,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R (R Z4024 u76 76) u112 112),Z7705,(R (R Z4024 u76 76) u112 112),(R (R Z4024 u76 76) u112 112)⟩⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R (R Z5094 u20 20) u84 84),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z2041,(R Z5661 u100 100),Z2041,Z2041⟩,⟨Z3018,Z7058,Z3018,Z3018⟩,(R (R Z4288 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4702,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1373,Z5237,Z1373,Z1373⟩,⟨Z2252,Z6138,Z2252,Z2252⟩,⟨Z3530,Z7293,Z3530,Z3530⟩⟩,⟨⟨Z473,(R Z4866 u76 76),Z473,Z473⟩,⟨(R u65 Z1694 65),(R (R Z5375 u90 90) u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2507,Z6789,Z2507,Z2507⟩,⟨Z3778,Z7553,Z3778,Z3778⟩⟩,⟨⟨Z687,Z5013,Z687,Z687⟩,⟨Z1902,(R Z5587 u100 100),Z1902,Z1902⟩,⟨(R u126 Z2803 126),Z6920,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z4098,Z7759,Z4098,Z4098⟩⟩,⟨⟨Z1077,(R (R Z5116 u20 20) u84 84),Z1077,Z1077⟩,⟨(R u121 Z2121 121),(R (R Z5691 u100 100) u112 112),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3060 121),Z7114,(R u121 Z3060 121),(R u121 Z3060 121)⟩,Z4384⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u20 20),(R (R (R Z4754 u20 20) u76 76) u84 84),(R (R (R Z162 u3 3) u8 8) u20 20),(R (R (R Z162 u3 3) u8 8) u20 20)⟩,⟨Z1398,(R Z5261 u112 112),Z1398,Z1398⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),Z6506,(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨Z3620,Z7413,Z3620,Z3620⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4912 u20 20) u84 84),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1734,(R Z5424 u112 112),Z1734,Z1734⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6829,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3840,Z7599,Z3840,Z3840⟩⟩,⟨⟨(R (R Z780 u8 8) u15 15),Z5052,(R (R Z780 u8 8) u15 15),(R (R Z780 u8 8) u15 15)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5608,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u127 Z2862 127),Z6964,(R u127 Z2862 127),(R u127 Z2862 127)⟩,(R (R Z4148 u20 20) u84 84)⟩,⟨⟨(R Z1126 u94 94),(R (R (R Z5134 u20 20) u84 84) u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2169,Z5741,Z2169,Z2169⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7167,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,Z4464⟩⟩,⟨⟨⟨Z292,(R (R Z4786 u76 76) u90 90),Z292,Z292⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5296 u112 112),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2334,Z6731,Z2334,Z2334⟩,⟨Z3670,Z7461,Z3670,Z3670⟩⟩,⟨⟨Z561,(R (R Z4940 u90 90) u100 100),Z561,Z561⟩,⟨Z1765,Z5462,Z1765,Z1765⟩,⟨(R u116 Z2643 116),Z6862,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨(R (R (R Z3978 u20 20) u76 76) u84 84),Z7654,(R (R (R Z3978 u20 20) u76 76) u84 84),(R (R (R Z3978 u20 20) u76 76) u84 84)⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R (R Z5076 u20 20) u84 84) u90 90) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1972,(R Z5633 u112 112),Z1972,Z1972⟩,⟨(R u57 Z2947 57),Z7012,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4200⟩,⟨⟨Z1235,(R (R (R Z5158 u20 20) u84 84) u112 112),Z1235,Z1235⟩,⟨Z2210,Z5784,Z2210,Z2210⟩,⟨Z3355,Z7203,Z3355,Z3355⟩,Z4536⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4560,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u121 Z1274 121),(R (R (R Z5165 u20 20) u84 84) u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2220,(R Z5798 u112 112),Z2220,Z2220⟩,⟨Z3376,Z7217,Z3376,Z3376⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4794 u76 76) u90 90),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1487,(R Z5321 u90 90),Z1487,Z1487⟩,⟨(R Z2345 u125 125),Z6739,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3690,Z7470,Z3690,Z3690⟩⟩,⟨⟨Z569,(R Z4947 u90 90),Z569,Z569⟩,⟨(R (R Z1791 u3 3) u39 39),(R Z5474 u112 112),(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨Z2651,Z6868,Z2651,Z2651⟩,⟨(R Z3996 u76 76),Z7667,(R Z3996 u76 76),(R Z3996 u76 76)⟩⟩,⟨⟨(R Z887 u20 20),(R (R (R (R Z5081 u20 20) u84 84) u90 90) u112 112),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u71 Z2007 71),Z5641,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2953 121),Z7040,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4226 u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4644,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1347,(R Z5204 u90 90),Z1347,Z1347⟩,⟨Z2241,Z5855,Z2241,Z2241⟩,⟨Z3449,Z7261,Z3449,Z3449⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4839 u76 76) u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1649,(R (R Z5352 u90 90) u100 100),Z1649,Z1649⟩,⟨(R u127 Z2444 127),Z6760,(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3727,Z7525,Z3727,Z3727⟩⟩,⟨⟨Z654,Z4980,Z654,Z654⟩,⟨Z1831,(R Z5524 u100 100),Z1831,Z1831⟩,⟨Z2755,Z6895,Z2755,Z2755⟩,⟨(R (R Z4052 u20 20) u84 84),Z7734,(R (R Z4052 u20 20) u84 84),(R (R Z4052 u20 20) u84 84)⟩⟩,⟨⟨Z1023,(R (R Z5100 u20 20) u84 84),Z1023,Z1023⟩,⟨(R u120 Z2059 120),(R Z5670 u100 100),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z3033 57),Z7072,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4318⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4736 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1385,Z5242,Z1385,Z1385⟩,⟨Z2257,Z6206,Z2257,Z2257⟩,⟨Z3566,Z7302,Z3566,Z3566⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4884 u76 76) u112 112),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u65 Z1703 65),(R Z5388 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2535 121),Z6802,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3789,Z7578,Z3789,Z3789⟩⟩,⟨⟨(R Z699 u94 94),Z5021,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1914,(R Z5592 u100 100),Z1914,Z1914⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6932,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨(R (R (R Z4126 u20 20) u84 84) u90 90),Z7798,(R (R (R Z4126 u20 20) u84 84) u90 90),(R (R (R Z4126 u20 20) u84 84) u90 90)⟩⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R (R Z5121 u20 20) u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2131,(R Z5703 u100 100),Z2131,Z2131⟩,⟨(R u116 Z3117 116),Z7133,(R u116 Z3117 116),(R u116 Z3117 116)⟩,Z4416⟩⟩,⟨⟨⟨(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R (R (R Z4759 u20 20) u76 76) u84 84),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100)⟩,⟨Z1410,Z5269,Z1410,Z1410⟩,⟨Z2295,Z6610,Z2295,Z2295⟩,⟨Z3642,Z7428,Z3642,Z3642⟩⟩,⟨⟨Z550,(R (R Z4917 u20 20) u84 84),Z550,Z550⟩,⟨Z1746,(R Z5436 u112 112),Z1746,Z1746⟩,⟨(R u116 Z2590 116),Z6841,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3860,Z7614,Z3860,Z3860⟩⟩,⟨⟨(R (R (R (R Z809 u72 72) u76 76) u79 79) u112 112),(R (R Z5062 u20 20) u84 84),(R (R (R (R Z809 u72 72) u76 76) u79 79) u112 112),(R (R (R (R Z809 u72 72) u76 76) u79 79) u112 112)⟩,⟨Z1954,Z5613,Z1954,Z1954⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6977,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,(R (R Z4158 u20 20) u84 84)⟩,⟨⟨(R u23 (R u7 Z1137 7) 23),(R (R (R Z5141 u20 20) u84 84) u112 112),(R u23 (R u7 Z1137 7) 23),(R u23 (R u7 Z1137 7) 23)⟩,⟨Z2180,Z5759,Z2180,Z2180⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7183,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩,(R Z4480 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4572,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u121 Z1280 121),(R (R (R Z5172 u20 20) u84 84) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2225,(R Z5817 u112 112),Z2225,Z2225⟩,⟨Z3415,Z7222,Z3415,Z3415⟩⟩,⟨⟨(R (R (R (R u71 Z333 71) u72 72) u79 79) u87 87),(R (R Z4806 u76 76) u112 112),(R (R (R (R u71 Z333 71) u72 72) u79 79) u87 87),(R (R (R (R u71 Z333 71) u72 72) u79 79) u87 87)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5333 u90 90) u112 112),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u126 Z2382 126),Z6744,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3707,Z7493,Z3707,Z3707⟩⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R Z4954 u100 100),(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨(R Z1813 u100 100),Z5486,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6880,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨(R Z4008 u76 76),Z7674,(R Z4008 u76 76),(R Z4008 u76 76)⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5086 u20 20) u84 84) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2016 71),(R Z5653 u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2961 121),Z7046,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4240⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4658 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1361,(R Z5215 u112 112),Z1361,Z1361⟩,⟨Z2245,Z5990,Z2245,Z2245⟩,⟨Z3458,Z7268,Z3458,Z3458⟩⟩,⟨⟨Z452,(R (R Z4847 u76 76) u100 100),Z452,Z452⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R (R Z5356 u90 90) u100 100) u112 112),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u64 Z2462 64),Z6779,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3738,Z7532,Z3738,Z3738⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4987,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1844 u52 52),(R Z5530 u100 100),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2764,Z6900,Z2764,Z2764⟩,⟨Z4070,Z7743,Z4070,Z4070⟩⟩,⟨⟨Z1067,(R (R Z5106 u20 20) u84 84),Z1067,Z1067⟩,⟨(R u57 Z2089 57),(R Z5678 u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3047 121),Z7078,(R u121 Z3047 121),(R u121 Z3047 121)⟩,Z4332⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4744 u76 76) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1390,(R Z5248 u100 100),Z1390,Z1390⟩,⟨Z2261,Z6362,Z2261,Z2261⟩,⟨Z3572,Z7337,Z3572,Z3572⟩⟩,⟨⟨Z503,(R Z4899 u76 76),Z503,Z503⟩,⟨Z1713,(R (R Z5398 u90 90) u112 112),Z1713,Z1713⟩,⟨(R u121 Z2544 121),Z6812,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3808,Z7590,Z3808,Z3808⟩⟩,⟨⟨(R Z704 u94 94),(R Z5036 u112 112),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1922,Z5598,Z1922,Z1922⟩,⟨Z2825,Z6941,Z2825,Z2825⟩,⟨(R (R Z4134 u20 20) u84 84),Z7814,(R (R Z4134 u20 20) u84 84),(R (R Z4134 u20 20) u84 84)⟩⟩,⟨⟨Z1108,(R (R (R Z5127 u20 20) u84 84) u100 100),Z1108,Z1108⟩,⟨Z2151,Z5723,Z2151,Z2151⟩,⟨(R u126 Z3207 126),Z7148,(R u126 Z3207 126),(R u126 Z3207 126)⟩,Z4440⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4763 u20 20) u76 76) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5273,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6674,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3651,Z7446,Z3651,Z3651⟩⟩,⟨⟨Z554,(R Z4925 u100 100),Z554,Z554⟩,⟨Z1758,(R Z5443 u100 100),Z1758,Z1758⟩,⟨(R u116 Z2602 116),Z6848,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3864,Z7635,Z3864,Z3864⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5066 u20 20) u84 84) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1959,Z5621,Z1959,Z1959⟩,⟨(R u120 Z2920 120),Z6993,(R u120 Z2920 120),(R u120 Z2920 120)⟩,(R (R Z4166 u20 20) u84 84)⟩,⟨⟨(R u23 (R u7 Z1145 7) 23),(R (R Z5148 u20 20) u84 84),(R u23 (R u7 Z1145 7) 23),(R u23 (R u7 Z1145 7) 23)⟩,⟨Z2187,(R Z5769 u112 112),Z2187,Z2187⟩,⟨Z3321,Z7192,Z3321,Z3321⟩,(R Z4492 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4592,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1302,(R (R Z5181 u20 20) u84 84),Z1302,Z1302⟩,⟨Z2233,Z5830,Z2233,Z2233⟩,⟨Z3425,Z7241,Z3425,Z3425⟩⟩,⟨⟨(R u1 Z398 1),(R Z4827 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u127 Z1583 127),(R Z5342 u90 90),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u126 Z2394 126),Z6751,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3713,Z7507,Z3713,Z3713⟩⟩,⟨⟨Z635,Z4962,Z635,Z635⟩,⟨Z1817,(R Z5492 u112 112),Z1817,Z1817⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z6887,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,⟨(R Z4016 u76 76),Z7690,(R Z4016 u76 76),(R Z4016 u76 76)⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5091 u20 20) u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u71 Z2022 71),(R Z5657 u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7054,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4276 u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4676,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1369,Z5225,Z1369,Z1369⟩,⟨Z2249,Z6046,Z2249,Z2249⟩,⟨Z3475,Z7279,Z3475,Z3475⟩⟩,⟨⟨Z461,(R (R Z4861 u76 76) u112 112),Z461,Z461⟩,⟨(R u1 Z1672 1),(R Z5369 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2472,Z6785,Z2472,Z2472⟩,⟨Z3763,Z7542,Z3763,Z3763⟩⟩,⟨⟨Z682,Z5008,Z682,Z682⟩,⟨(R (R Z1894 u5 5) u39 39),(R Z5552 u112 112),(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,⟨(R Z2770 u125 125),Z6913,(R Z2770 u125 125),(R Z2770 u125 125)⟩,⟨Z4092,Z7750,Z4092,Z4092⟩⟩,⟨⟨Z1074,(R (R Z5111 u20 20) u84 84),Z1074,Z1074⟩,⟨(R u121 Z2115 121),(R (R Z5687 u100 100) u112 112),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7100,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩,Z4350⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4751 u20 20) u76 76) u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1394,(R Z5256 u100 100),Z1394,Z1394⟩,⟨Z2268,Z6410,Z2268,Z2268⟩,⟨Z3594,Z7401,Z3594,Z3594⟩⟩,⟨⟨Z535,(R (R Z4908 u20 20) u84 84),Z535,Z535⟩,⟨Z1726,(R Z5406 u90 90),Z1726,Z1726⟩,⟨(R u121 Z2551 121),Z6822,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3835,Z7594,Z3835,Z3835⟩⟩,⟨⟨Z774,Z5043,Z774,Z774⟩,⟨Z1928,Z5602,Z1928,Z1928⟩,⟨(R u120 Z2854 120),Z6955,(R u120 Z2854 120),(R u120 Z2854 120)⟩,(R (R (R Z4142 u20 20) u84 84) u100 100)⟩,⟨⟨Z1121,(R (R (R (R Z5131 u20 20) u84 84) u100 100) u112 112),Z1121,Z1121⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5733 u112 112),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u127 Z3256 127),Z7155,(R u127 Z3256 127),(R u127 Z3256 127)⟩,Z4450⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),(R Z4771 u76 76),(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5285 u112 112),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2325,Z6716,Z2325,Z2325⟩,⟨Z3661,Z7450,Z3661,Z3661⟩⟩,⟨⟨Z558,Z4933,Z558,Z558⟩,⟨(R Z1762 u100 100),(R Z5452 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2634 u52 52),Z6858,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3881,Z7639,Z3881,Z3881⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5071 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1968,Z5628,Z1968,Z1968⟩,⟨(R u57 Z2941 57),Z6998,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4182 u20 20) u84 84)⟩,⟨⟨Z1182,(R (R Z5153 u20 20) u84 84),Z1182,Z1182⟩,⟨Z2196,Z5777,Z2196,Z2196⟩,⟨Z3351,Z7198,Z3351,Z3351⟩,Z4520⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4624 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5197 u90 90),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2237,(R Z5841 u112 112),Z2237,Z2237⟩,⟨Z3439,Z7250,Z3439,Z3439⟩⟩,⟨⟨(R u65 Z422 65),(R Z4832 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1606,(R Z5346 u90 90),Z1606,Z1606⟩,⟨(R (R Z2423 u15 15) u39 39),Z6756,(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,⟨Z3719,Z7517,Z3719,Z3719⟩⟩,⟨⟨(R Z649 u79 79),Z4970,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1823,Z5512,Z1823,Z1823⟩,⟨(R (R Z2741 u54 54) u61 61),Z6891,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R Z4030 u76 76),Z7708,(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R (R (R Z5095 u20 20) u84 84) u112 112),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R (R Z2052 u8 8) u39 39),(R Z5663 u100 100),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u57 Z3020 57),Z7061,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4300 u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4714,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1376,Z5238,Z1376,Z1376⟩,⟨Z2253,Z6142,Z2253,Z2253⟩,⟨Z3531,Z7294,Z3531,Z3531⟩⟩,⟨⟨Z484,(R (R Z4869 u76 76) u112 112),Z484,Z484⟩,⟨(R u65 Z1695 65),(R Z5376 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2509 57),Z6796,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3780,Z7557,Z3780,Z3780⟩⟩,⟨⟨Z689,(R Z5014 u112 112),Z689,Z689⟩,⟨Z1903,(R Z5588 u100 100),Z1903,Z1903⟩,⟨(R u126 Z2806 126),Z6922,(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z4100,Z7765,Z4100,Z4100⟩⟩,⟨⟨Z1079,(R (R Z5117 u20 20) u84 84),Z1079,Z1079⟩,⟨(R u121 Z2123 121),(R Z5693 u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3071,Z7121,Z3071,Z3071⟩,Z4392⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u8 8),(R (R (R Z4755 u20 20) u76 76) u84 84),(R (R Z163 u3 3) u8 8),(R (R Z163 u3 3) u8 8)⟩,⟨Z1400,Z5262,Z1400,Z1400⟩,⟨(R (R Z2291 u76 76) u112 112),Z6518,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3632,Z7415,Z3632,Z3632⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R (R Z4913 u20 20) u84 84),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨Z1735,Z5429,Z1735,Z1735⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6831,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3841,Z7602,Z3841,Z3841⟩⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u79 79),(R (R (R Z5057 u20 20) u84 84) u90 90),(R (R (R Z805 u72 72) u76 76) u79 79),(R (R (R Z805 u72 72) u76 76) u79 79)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5609,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u127 Z2865 127),Z6968,(R u127 Z2865 127),(R u127 Z2865 127)⟩,(R (R Z4150 u20 20) u84 84)⟩,⟨⟨(R Z1127 u94 94),(R (R (R Z5136 u20 20) u84 84) u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2171,Z5745,Z2171,Z2171⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7173,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,(R Z4472 u100 100)⟩⟩,⟨⟨⟨Z293,(R (R (R Z4787 u76 76) u90 90) u100 100),Z293,Z293⟩,⟨(R (R Z1470 u30 30) u61 61),Z5301,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2336,Z6732,Z2336,Z2336⟩,⟨Z3674,Z7463,Z3674,Z3674⟩⟩,⟨⟨Z562,(R Z4942 u90 90),Z562,Z562⟩,⟨Z1773,Z5464,Z1773,Z1773⟩,⟨(R u116 Z2645 116),Z6863,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨(R (R (R Z3980 u20 20) u76 76) u84 84),Z7660,(R (R (R Z3980 u20 20) u76 76) u84 84),(R (R (R Z3980 u20 20) u76 76) u84 84)⟩⟩,⟨⟨Z859,(R (R (R Z5077 u20 20) u84 84) u90 90),Z859,Z859⟩,⟨Z1973,(R Z5634 u112 112),Z1973,Z1973⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7017,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4212⟩,⟨⟨(R u57 Z1239 57),(R (R Z5159 u20 20) u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2212,(R Z5789 u112 112),Z2212,Z2212⟩,⟨Z3359,Z7207,Z3359,Z3359⟩,Z4546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z4562 u112 112),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u121 Z1276 121),(R (R Z5166 u20 20) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2222,(R Z5800 u112 112),Z2222,Z2222⟩,⟨Z3380,Z7219,Z3380,Z3380⟩⟩,⟨⟨Z298,(R (R Z4797 u76 76) u90 90),Z298,Z298⟩,⟨Z1490,(R Z5325 u90 90),Z1490,Z1490⟩,⟨(R Z2346 u125 125),Z6740,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3691,Z7479,Z3691,Z3691⟩⟩,⟨⟨Z599,(R Z4948 u90 90),Z599,Z599⟩,⟨Z1802,Z5475,Z1802,Z1802⟩,⟨Z2652,Z6874,Z2652,Z2652⟩,⟨(R (R Z4002 u76 76) u100 100),Z7668,(R (R Z4002 u76 76) u100 100),(R (R Z4002 u76 76) u100 100)⟩⟩,⟨⟨(R Z888 u20 20),(R (R (R Z5082 u20 20) u84 84) u90 90),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u71 Z2010 71),Z5643,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2955 121),Z7041,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4228 u112 112)⟩⟩,⟨⟨⟨Z35,(R Z4650 u112 112),Z35,Z35⟩,⟨Z1349,(R Z5206 u90 90),Z1349,Z1349⟩,⟨Z2242,Z5858,Z2242,Z2242⟩,⟨Z3451,Z7262,Z3451,Z3451⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4840 u76 76) u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5353 u90 90) u100 100),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R Z2449 u79 79) u112 112),Z6761,(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,⟨Z3729,Z7526,Z3729,Z3729⟩⟩,⟨⟨Z657,(R Z4984 u112 112),Z657,Z657⟩,⟨Z1833,(R (R Z5525 u100 100) u112 112),Z1833,Z1833⟩,⟨Z2757,Z6896,Z2757,Z2757⟩,⟨Z4056,Z7738,Z4056,Z4056⟩⟩,⟨⟨(R u23 Z1025 23),(R (R Z5102 u20 20) u84 84),(R u23 Z1025 23),(R u23 Z1025 23)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u112 112),(R (R Z5673 u100 100) u112 112),(R (R (R Z2078 u72 72) u100 100) u112 112),(R (R (R Z2078 u72 72) u100 100) u112 112)⟩,⟨(R u57 Z3034 57),Z7074,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4322 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4738 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1386,Z5243,Z1386,Z1386⟩,⟨Z2258,Z6218,Z2258,Z2258⟩,⟨Z3568,Z7303,Z3568,Z3568⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4887 u76 76) u112 112),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u65 Z1704 65),(R (R Z5390 u90 90) u112 112),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2538 121),Z6808,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3801,Z7582,Z3801,Z3801⟩⟩,⟨⟨(R Z701 u94 94),Z5027,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1919,(R Z5593 u100 100),Z1919,Z1919⟩,⟨(R u126 Z2815 126),Z6934,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R (R (R Z4128 u20 20) u84 84) u90 90),Z7799,(R (R (R Z4128 u20 20) u84 84) u90 90),(R (R (R Z4128 u20 20) u84 84) u90 90)⟩⟩,⟨⟨Z1103,(R (R Z5122 u20 20) u84 84),Z1103,Z1103⟩,⟨Z2136,(R Z5710 u112 112),Z2136,Z2136⟩,⟨(R Z3120 u128 128),Z7141,(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R Z4422 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4760 u20 20) u76 76) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1413,(R Z5270 u112 112),Z1413,Z1413⟩,⟨Z2310,Z6614,Z2310,Z2310⟩,⟨Z3644,Z7429,Z3644,Z3644⟩⟩,⟨⟨Z551,(R (R Z4919 u20 20) u84 84),Z551,Z551⟩,⟨Z1755,Z5437,Z1755,Z1755⟩,⟨Z2596,Z6842,Z2596,Z2596⟩,⟨Z3861,Z7622,Z3861,Z3861⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5063 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1955,Z5615,Z1955,Z1955⟩,⟨(R u120 Z2914 120),Z6978,(R u120 Z2914 120),(R u120 Z2914 120)⟩,(R (R Z4160 u20 20) u84 84)⟩,⟨⟨(R u23 (R u7 Z1139 7) 23),(R (R Z5142 u20 20) u84 84),(R u23 (R u7 Z1139 7) 23),(R u23 (R u7 Z1139 7) 23)⟩,⟨Z2183,(R Z5761 u112 112),Z2183,Z2183⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7185,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩,(R Z4484 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4576,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1282 u90 90),(R (R (R Z5173 u20 20) u84 84) u112 112),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2226,(R Z5819 u112 112),Z2226,Z2226⟩,⟨Z3417,Z7223,Z3417,Z3417⟩⟩,⟨⟨Z387,(R Z4811 u76 76),Z387,Z387⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5338 u90 90),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u126 Z2384 126),Z6748,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3708,Z7502,Z3708,Z3708⟩⟩,⟨⟨(R (R Z625 u5 5) u15 15),Z4955,(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨(R Z1814 u100 100),(R Z5488 u112 112),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 Z2694 116),Z6884,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨(R Z4010 u76 76),Z7675,(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5088 u20 20) u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2018 71),(R Z5654 u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2962 121),Z7049,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4248⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4660 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1364,Z5216,Z1364,Z1364⟩,⟨Z2246,Z6002,Z2246,Z2246⟩,⟨Z3470,Z7273,Z3470,Z3470⟩⟩,⟨⟨Z453,(R Z4850 u76 76),Z453,Z453⟩,⟨Z1659,(R (R Z5357 u90 90) u100 100),Z1659,Z1659⟩,⟨Z2463,Z6780,Z2463,Z2463⟩,⟨Z3739,Z7539,Z3739,Z3739⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4989,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1871,Z5540,Z1871,Z1871⟩,⟨(R Z2766 u125 125),Z6901,(R Z2766 u125 125),(R Z2766 u125 125)⟩,⟨Z4084,Z7744,Z4084,Z4084⟩⟩,⟨⟨(R Z1070 u87 87),(R (R Z5107 u20 20) u84 84),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u57 Z2095 57),(R (R Z5680 u100 100) u112 112),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3048 121),Z7091,(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4340⟩⟩,⟨⟨⟨Z87,(R Z4745 u76 76),Z87,Z87⟩,⟨Z1391,(R Z5249 u100 100),Z1391,Z1391⟩,⟨Z2262,Z6370,Z2262,Z2262⟩,⟨Z3579,Z7359,Z3579,Z3579⟩⟩,⟨⟨Z509,(R (R Z4904 u20 20) u84 84),Z509,Z509⟩,⟨Z1720,(R (R Z5399 u90 90) u112 112),Z1720,Z1720⟩,⟨(R u121 Z2547 121),Z6814,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3823,Z7591,Z3823,Z3823⟩⟩,⟨⟨Z758,(R Z5037 u112 112),Z758,Z758⟩,⟨Z1923,Z5599,Z1923,Z1923⟩,⟨(R u23 Z2838 23),Z6942,(R u23 Z2838 23),(R u23 Z2838 23)⟩,⟨(R (R Z4136 u20 20) u84 84),Z7823,(R (R Z4136 u20 20) u84 84),(R (R Z4136 u20 20) u84 84)⟩⟩,⟨⟨Z1112,(R (R (R Z5128 u20 20) u84 84) u100 100),Z1112,Z1112⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5725 u112 112),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7151,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,(R Z4444 u112 112)⟩⟩,⟨⟨⟨Z247,(R (R (R Z4764 u20 20) u76 76) u84 84),Z247,Z247⟩,⟨(R (R Z1443 u76 76) u90 90),Z5275,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6713,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3653,Z7447,Z3653,Z3653⟩⟩,⟨⟨Z555,Z4926,Z555,Z555⟩,⟨(R Z1759 u100 100),(R Z5444 u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2611,Z6849,Z2611,Z2611⟩,⟨Z3866,Z7636,Z3866,Z3866⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5067 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1961,Z5623,Z1961,Z1961⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6995,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,(R (R Z4168 u20 20) u84 84)⟩,⟨⟨(R u23 (R u7 Z1146 7) 23),(R (R (R Z5150 u20 20) u84 84) u112 112),(R u23 (R u7 Z1146 7) 23),(R u23 (R u7 Z1146 7) 23)⟩,⟨Z2188,(R Z5770 u112 112),Z2188,Z2188⟩,⟨Z3323,Z7194,Z3323,Z3323⟩,(R Z4500 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4594 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5185 u20 20) u84 84),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2234,Z5833,Z2234,Z2234⟩,⟨Z3427,Z7243,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z415 65),(R Z4828 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u127 Z1586 127),(R Z5343 u90 90),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R Z2396 u112 112),Z6753,(R Z2396 u112 112),(R Z2396 u112 112)⟩,⟨Z3715,Z7508,Z3715,Z3715⟩⟩,⟨⟨Z644,Z4964,Z644,Z644⟩,⟨Z1819,Z5497,Z1819,Z1819⟩,⟨Z2719,Z6888,Z2719,Z2719⟩,⟨(R Z4020 u76 76),Z7694,(R Z4020 u76 76),(R Z4020 u76 76)⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5092 u20 20) u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2023 71),(R Z5658 u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7055,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4280 u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4686,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1370,(R Z5235 u100 100),Z1370,Z1370⟩,⟨Z2250,Z6074,Z2250,Z2250⟩,⟨Z3489,Z7283,Z3489,Z3489⟩⟩,⟨⟨Z462,(R Z4862 u76 76),Z462,Z462⟩,⟨(R u65 Z1689 65),(R Z5371 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u64 Z2474 64),Z6786,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3775,Z7547,Z3775,Z3775⟩⟩,⟨⟨Z683,Z5010,Z683,Z683⟩,⟨Z1899,(R Z5568 u112 112),Z1899,Z1899⟩,⟨(R Z2771 u125 125),Z6914,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨(R Z4094 u112 112),Z7753,(R Z4094 u112 112),(R Z4094 u112 112)⟩⟩,⟨⟨(R Z1075 u87 87),(R (R Z5113 u20 20) u84 84),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u121 Z2117 121),(R (R Z5688 u100 100) u112 112),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3058 121),Z7101,(R u121 Z3058 121),(R u121 Z3058 121)⟩,Z4356⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1395,Z5258,Z1395,Z1395⟩,⟨Z2271,Z6422,Z2271,Z2271⟩,⟨Z3595,Z7404,Z3595,Z3595⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R (R (R Z4909 u20 20) u84 84) u100 100),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1729,(R Z5408 u90 90),Z1729,Z1729⟩,⟨Z2556,Z6823,Z2556,Z2556⟩,⟨Z3837,Z7596,Z3837,Z3837⟩⟩,⟨⟨Z777,Z5045,Z777,Z777⟩,⟨Z1931,Z5604,Z1931,Z1931⟩,⟨(R u127 (R u120 Z2856 120) 127),Z6961,(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩,(R (R (R Z4144 u20 20) u84 84) u100 100)⟩,⟨⟨(R Z1123 u94 94),(R (R (R Z5132 u20 20) u84 84) u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2164,(R Z5734 u112 112),Z2164,Z2164⟩,⟨(R u127 Z3257 127),Z7157,(R u127 Z3257 127),(R u127 Z3257 127)⟩,Z4454⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),(R Z4774 u76 76),(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨Z1447,Z5290,Z1447,Z1447⟩,⟨Z2330,Z6721,Z2330,Z2330⟩,⟨Z3663,Z7452,Z3663,Z3663⟩⟩,⟨⟨Z559,Z4935,Z559,Z559⟩,⟨Z1763,(R Z5457 u112 112),Z1763,Z1763⟩,⟨(R Z2637 u52 52),Z6859,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨(R Z3974 u76 76),Z7646,(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5073 u20 20) u84 84) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1969,Z5630,Z1969,Z1969⟩,⟨(R u57 Z2945 57),Z7009,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4184 u20 20) u84 84)⟩,⟨⟨(R u120 Z1223 120),(R (R Z5155 u20 20) u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2198,Z5779,Z2198,Z2198⟩,⟨Z3352,Z7199,Z3352,Z3352⟩,(R Z4528 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4628,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5198 u90 90),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2238,(R Z5843 u112 112),Z2238,Z2238⟩,⟨Z3441,Z7252,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z424 65),(R Z4834 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1637,(R Z5347 u90 90),Z1637,Z1637⟩,⟨Z2438,Z6757,Z2438,Z2438⟩,⟨Z3722,Z7518,Z3722,Z3722⟩⟩,⟨⟨(R Z651 u79 79),(R Z4972 u112 112),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1825,Z5515,Z1825,Z1825⟩,⟨(R (R Z2743 u54 54) u61 61),Z6892,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨(R Z4036 u76 76),Z7713,(R Z4036 u76 76),(R Z4036 u76 76)⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z5096 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R Z5665 u100 100) u112 112),(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56)⟩,⟨(R u57 Z3021 57),Z7063,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4306 u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4716,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1378,Z5239,Z1378,Z1378⟩,⟨Z2254,Z6154,Z2254,Z2254⟩,⟨Z3534,Z7295,Z3534,Z3534⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4874 u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u65 Z1698 65),(R Z5377 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2512 57),Z6798,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3782,Z7563,Z3782,Z3782⟩⟩,⟨⟨Z691,Z5015,Z691,Z691⟩,⟨Z1905,(R Z5589 u100 100),Z1905,Z1905⟩,⟨(R u126 Z2807 126),Z6925,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z4108,Z7769,Z4108,Z4108⟩⟩,⟨⟨Z1082,(R (R Z5118 u20 20) u84 84),Z1082,Z1082⟩,⟨(R u121 Z2125 121),(R Z5694 u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3095 u52 52) u58 58),Z7124,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩,(R Z4396 u112 112)⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),(R (R (R (R Z4756 u20 20) u76 76) u84 84) u100 100),(R (R (R Z164 u3 3) u8 8) u20 20),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨Z1404,Z5264,Z1404,Z1404⟩,⟨(R (R Z2292 u76 76) u100 100),Z6542,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3633,Z7416,Z3633,Z3633⟩⟩,⟨⟨Z547,(R (R (R Z4914 u20 20) u84 84) u112 112),Z547,Z547⟩,⟨Z1738,Z5432,Z1738,Z1738⟩,⟨(R (R Z2585 u54 54) u58 58),Z6832,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3854,Z7605,Z3854,Z3854⟩⟩,⟨⟨(R (R (R (R Z806 u72 72) u76 76) u79 79) u112 112),(R (R Z5058 u20 20) u84 84),(R (R (R (R Z806 u72 72) u76 76) u79 79) u112 112),(R (R (R (R Z806 u72 72) u76 76) u79 79) u112 112)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5610 u112 112),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6972,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,(R (R Z4152 u20 20) u84 84)⟩,⟨⟨(R Z1128 u94 94),(R (R Z5138 u20 20) u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2173,Z5748,Z2173,Z2173⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7174,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,(R Z4474 u100 100)⟩⟩,⟨⟨⟨(R Z294 u72 72),(R (R Z4789 u76 76) u90 90),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5308,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2339,Z6733,Z2339,Z2339⟩,⟨Z3675,Z7464,Z3675,Z3675⟩⟩,⟨⟨Z563,(R Z4943 u90 90),Z563,Z563⟩,⟨(R (R Z1787 u3 3) u39 39),(R Z5466 u112 112),(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨(R u116 Z2646 116),Z6864,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨(R Z3984 u76 76),Z7661,(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩,⟨⟨Z864,(R (R (R Z5078 u20 20) u84 84) u90 90),Z864,Z864⟩,⟨Z1974,(R Z5636 u112 112),Z1974,Z1974⟩,⟨(R u121 Z2949 121),Z7018,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4216⟩,⟨⟨(R u57 Z1242 57),(R (R Z5160 u20 20) u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2216,Z5794,Z2216,Z2216⟩,⟨Z3372,Z7208,Z3372,Z3372⟩,Z4548⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4564 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u121 Z1277 121),(R (R Z5167 u20 20) u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2223,Z5805,Z2223,Z2223⟩,⟨Z3412,Z7220,Z3412,Z3412⟩⟩,⟨⟨(R u71 Z326 71),(R Z4800 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5327 u90 90),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2347 u125 125),Z6741,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3692,Z7483,Z3692,Z3692⟩⟩,⟨⟨Z609,(R Z4950 u90 90),Z609,Z609⟩,⟨Z1805,Z5479,Z1805,Z1805⟩,⟨Z2658,Z6875,Z2658,Z2658⟩,⟨(R (R Z4004 u76 76) u100 100),Z7669,(R (R Z4004 u76 76) u100 100),(R (R Z4004 u76 76) u100 100)⟩⟩,⟨⟨Z897,(R (R (R Z5083 u20 20) u84 84) u90 90),Z897,Z897⟩,⟨(R u71 Z2012 71),Z5645,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2956 121),Z7043,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4232⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4652 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1355,Z5209,Z1355,Z1355⟩,⟨Z2243,Z5962,Z2243,Z2243⟩,⟨Z3454,Z7265,Z3454,Z3454⟩⟩,⟨⟨Z436,(R (R (R Z4842 u76 76) u100 100) u112 112),Z436,Z436⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z5354 u90 90) u100 100),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2459,Z6763,Z2459,Z2459⟩,⟨Z3733,Z7527,Z3733,Z3733⟩⟩,⟨⟨Z663,Z4985,Z663,Z663⟩,⟨Z1836,(R Z5526 u100 100),Z1836,Z1836⟩,⟨Z2758,Z6897,Z2758,Z2758⟩,⟨(R Z4060 u90 90),Z7741,(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩,⟨⟨Z1032,(R (R (R Z5103 u20 20) u84 84) u100 100),Z1032,Z1032⟩,⟨Z2083,(R Z5674 u100 100),Z2083,Z2083⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7075,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩,Z4328⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4739 u76 76) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1388,Z5245,Z1388,Z1388⟩,⟨Z2259,Z6266,Z2259,Z2259⟩,⟨Z3569,Z7322,Z3569,Z3569⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4890 u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1706,(R Z5395 u90 90),Z1706,Z1706⟩,⟨(R u121 Z2541 121),Z6810,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3805,Z7588,Z3805,Z3805⟩⟩,⟨⟨(R Z702 u94 94),Z5031,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1920,(R Z5594 u100 100),Z1920,Z1920⟩,⟨(R u126 Z2816 126),Z6936,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R (R Z4130 u20 20) u84 84),Z7802,(R (R Z4130 u20 20) u84 84),(R (R Z4130 u20 20) u84 84)⟩⟩,⟨⟨Z1105,(R (R Z5123 u20 20) u84 84),Z1105,Z1105⟩,⟨Z2138,Z5715,Z2138,Z2138⟩,⟨(R u126 Z3204 126),Z7145,(R u126 Z3204 126),(R u126 Z3204 126)⟩,Z4430⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R (R Z4761 u20 20) u76 76) u84 84) u112 112),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1427,Z5271,Z1427,Z1427⟩,⟨(R (R Z2316 u46 46) u61 61),Z6634,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3645,Z7437,Z3645,Z3645⟩⟩,⟨⟨Z552,(R Z4921 u90 90),Z552,Z552⟩,⟨Z1756,Z5439,Z1756,Z1756⟩,⟨(R u116 Z2598 116),Z6843,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3862,Z7623,Z3862,Z3862⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5064 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1956,(R Z5618 u112 112),Z1956,Z1956⟩,⟨(R u120 (R u116 Z2916 116) 120),Z6982,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩,(R (R (R Z4162 u20 20) u84 84) u112 112)⟩,⟨⟨(R u23 (R u7 Z1141 7) 23),(R (R Z5143 u20 20) u84 84),(R u23 (R u7 Z1141 7) 23),(R u23 (R u7 Z1141 7) 23)⟩,⟨Z2185,Z5766,Z2185,Z2185⟩,⟨Z3317,Z7188,Z3317,Z3317⟩,(R (R Z4486 u100 100) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4582,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1291,(R (R (R Z5174 u20 20) u84 84) u112 112),Z1291,Z1291⟩,⟨Z2228,(R Z5821 u112 112),Z2228,Z2228⟩,⟨Z3422,Z7232,Z3422,Z3422⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4814 u76 76) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1553,(R (R Z5340 u90 90) u100 100),Z1553,Z1553⟩,⟨(R u126 Z2391 126),Z6749,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3710,Z7504,Z3710,Z3710⟩⟩,⟨⟨Z631,(R Z4959 u112 112),Z631,Z631⟩,⟨(R Z1815 u100 100),(R Z5489 u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6885,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨(R Z4012 u76 76),Z7677,(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5089 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2019 71),(R Z5655 u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2963 121),Z7050,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4256 u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4666 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1365,Z5220,Z1365,Z1365⟩,⟨Z2247,Z6014,Z2247,Z2247⟩,⟨Z3471,Z7274,Z3471,Z3471⟩⟩,⟨⟨Z456,(R Z4857 u76 76),Z456,Z456⟩,⟨(R u1 Z1663 1),(R (R Z5361 u90 90) u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u64 Z2464 64),Z6783,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3754,Z7540,Z3754,Z3754⟩⟩,⟨⟨Z679,(R (R Z4995 u100 100) u112 112),Z679,Z679⟩,⟨Z1879,Z5542,Z1879,Z1879⟩,⟨(R Z2767 u125 125),Z6909,(R Z2767 u125 125),(R Z2767 u125 125)⟩,⟨Z4088,Z7748,Z4088,Z4088⟩⟩,⟨⟨(R Z1072 u87 87),(R (R (R Z5108 u20 20) u84 84) u112 112),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R u57 Z2097 57),(R Z5681 u100 100),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7097,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩,(R Z4342 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4746 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1392,(R (R Z5251 u100 100) u112 112),Z1392,Z1392⟩,⟨Z2264,Z6382,Z2264,Z2264⟩,⟨Z3589,Z7370,Z3589,Z3589⟩⟩,⟨⟨(R (R Z514 u3 3) u15 15),(R (R (R Z4905 u20 20) u84 84) u90 90),(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨Z1723,(R (R Z5401 u90 90) u112 112),Z1723,Z1723⟩,⟨(R u121 Z2548 121),Z6818,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3830,Z7592,Z3830,Z3830⟩⟩,⟨⟨Z770,(R Z5038 u112 112),Z770,Z770⟩,⟨Z1924,Z5600,Z1924,Z1924⟩,⟨(R u120 Z2852 120),Z6949,(R u120 Z2852 120),(R u120 Z2852 120)⟩,⟨(R (R Z4138 u20 20) u84 84),Z7827,(R (R Z4138 u20 20) u84 84),(R (R Z4138 u20 20) u84 84)⟩⟩,⟨⟨Z1114,(R (R (R Z5129 u20 20) u84 84) u100 100),Z1114,Z1114⟩,⟨(R (R Z2159 u46 46) u58 58),Z5730,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u127 Z3254 127),Z7153,(R u127 Z3254 127),(R u127 Z3254 127)⟩,Z4446⟩⟩,⟨⟨⟨Z267,(R (R (R Z4766 u20 20) u76 76) u84 84),Z267,Z267⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5278 u112 112),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2322,Z6714,Z2322,Z2322⟩,⟨Z3656,Z7448,Z3656,Z3656⟩⟩,⟨⟨Z556,Z4927,Z556,Z556⟩,⟨(R Z1760 u100 100),(R (R Z5447 u100 100) u112 112),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2613,Z6852,Z2613,Z2613⟩,⟨Z3868,Z7637,Z3868,Z3868⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5068 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1963,(R Z5625 u112 112),Z1963,Z1963⟩,⟨(R (R u120 Z2928 120) u128 128),Z6996,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩,(R (R Z4170 u20 20) u84 84)⟩,⟨⟨(R u23 (R u7 Z1148 7) 23),(R (R Z5151 u20 20) u84 84),(R u23 (R u7 Z1148 7) 23),(R u23 (R u7 Z1148 7) 23)⟩,⟨Z2189,(R Z5772 u112 112),Z2189,Z2189⟩,⟨Z3339,Z7195,Z3339,Z3339⟩,(R Z4508 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4596 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5188 u20 20) u84 84),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2235,(R Z5838 u112 112),Z2235,Z2235⟩,⟨Z3430,Z7244,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z418 65),(R Z4830 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u127 Z1592 127),(R Z5344 u90 90),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2401,Z6754,Z2401,Z2401⟩,⟨Z3716,Z7512,Z3716,Z3716⟩⟩,⟨⟨(R Z646 u79 79),(R Z4967 u100 100),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1820,Z5504,Z1820,Z1820⟩,⟨Z2735,Z6889,Z2735,Z2735⟩,⟨(R (R Z4022 u76 76) u112 112),Z7698,(R (R Z4022 u76 76) u112 112),(R (R Z4022 u76 76) u112 112)⟩⟩,⟨⟨(R u23 Z935 23),(R (R Z5093 u20 20) u84 84),(R u23 Z935 23),(R u23 Z935 23)⟩,⟨Z2030,(R Z5659 u100 100),Z2030,Z2030⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7056,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4286 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4688,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1372,Z5236,Z1372,Z1372⟩,⟨Z2251,Z6086,Z2251,Z2251⟩,⟨Z3527,Z7287,Z3527,Z3527⟩⟩,⟨⟨Z464,(R Z4863 u76 76),Z464,Z464⟩,⟨(R u65 Z1692 65),(R Z5373 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2476 u46 46),Z6788,(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨Z3776,Z7548,Z3776,Z3776⟩⟩,⟨⟨Z685,Z5012,Z685,Z685⟩,⟨Z1900,Z5573,Z1900,Z1900⟩,⟨(R u126 (R u120 Z2800 120) 126),Z6919,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,⟨(R Z4096 u112 112),Z7754,(R Z4096 u112 112),(R Z4096 u112 112)⟩⟩,⟨⟨Z1076,(R (R (R Z5115 u20 20) u84 84) u100 100),Z1076,Z1076⟩,⟨(R u121 Z2119 121),(R (R Z5689 u100 100) u112 112),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3059 121),Z7112,(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4380⟩⟩,⟨⟨⟨Z141,(R (R (R Z4753 u20 20) u76 76) u84 84),Z141,Z141⟩,⟨Z1397,Z5259,Z1397,Z1397⟩,⟨(R (R Z2289 u100 100) u112 112),Z6470,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨Z3613,Z7407,Z3613,Z3613⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R (R Z4911 u20 20) u84 84),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨Z1732,(R Z5413 u90 90),Z1732,Z1732⟩,⟨Z2560,Z6825,Z2560,Z2560⟩,⟨Z3839,Z7598,Z3839,Z3839⟩⟩,⟨⟨(R (R Z779 u8 8) u15 15),Z5047,(R (R Z779 u8 8) u15 15),(R (R Z779 u8 8) u15 15)⟩,⟨Z1937,Z5606,Z1937,Z1937⟩,⟨(R u127 (R u120 Z2859 120) 127),Z6963,(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩,(R (R Z4146 u20 20) u84 84)⟩,⟨⟨(R Z1124 u94 94),(R (R (R Z5133 u20 20) u84 84) u100 100),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2166,(R Z5736 u112 112),Z2166,Z2166⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7163,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,Z4462⟩⟩,⟨⟨⟨Z290,(R (R Z4777 u76 76) u112 112),Z290,Z290⟩,⟨Z1461,(R Z5294 u112 112),Z1461,Z1461⟩,⟨Z2332,Z6724,Z2332,Z2332⟩,⟨Z3665,Z7454,Z3665,Z3665⟩⟩,⟨⟨Z560,(R Z4939 u90 90),Z560,Z560⟩,⟨(R Z1764 u100 100),Z5458,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u116 Z2642 116),Z6860,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨(R Z3976 u76 76),Z7649,(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1971,(R Z5632 u112 112),Z1971,Z1971⟩,⟨(R u57 Z2946 57),Z7011,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4196⟩,⟨⟨(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R Z5157 u20 20) u84 84),(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,⟨Z2207,Z5781,Z2207,Z2207⟩,⟨Z3353,Z7202,Z3353,Z3353⟩,Z4532⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4636,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1341,(R (R Z5201 u90 90) u112 112),Z1341,Z1341⟩,⟨Z2239,(R Z5845 u112 112),Z2239,Z2239⟩,⟨Z3445,Z7253,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z427 65),(R Z4836 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1638,(R Z5348 u90 90),Z1638,Z1638⟩,⟨(R u127 Z2439 127),Z6758,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3724,Z7523,Z3724,Z3724⟩⟩,⟨⟨Z652,Z4973,Z652,Z652⟩,⟨Z1827,Z5519,Z1827,Z1827⟩,⟨(R (R Z2744 u54 54) u61 61),Z6893,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R Z4042 u76 76),Z7714,(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩,⟨⟨(R (R Z968 u84 84) u87 87),(R (R Z5097 u20 20) u84 84),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R (R (R Z2054 u8 8) u39 39) u56 56),(R Z5666 u100 100),(R (R (R Z2054 u8 8) u39 39) u56 56),(R (R (R Z2054 u8 8) u39 39) u56 56)⟩,⟨(R u57 Z3022 57),Z7064,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4308 u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4733 u20 20) u76 76) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1379,(R Z5240 u112 112),Z1379,Z1379⟩,⟨Z2255,Z6194,Z2255,Z2255⟩,⟨Z3563,Z7297,Z3563,Z3563⟩⟩,⟨⟨(R Z488 u76 76),(R Z4881 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u65 Z1700 65),(R Z5380 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2515 57),Z6799,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3783,Z7568,Z3783,Z3783⟩⟩,⟨⟨Z693,Z5016,Z693,Z693⟩,⟨Z1908,(R Z5590 u100 100),Z1908,Z1908⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6927,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z4116,Z7777,Z4116,Z4116⟩⟩,⟨⟨Z1088,(R (R Z5119 u20 20) u84 84),Z1088,Z1088⟩,⟨(R u121 Z2126 121),(R Z5696 u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u116 Z3105 116),Z7130,(R u116 Z3105 116),(R u116 Z3105 116)⟩,Z4400⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z4757 u20 20) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1406,Z5266,Z1406,Z1406⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),Z6554,(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨Z3635,Z7417,Z3635,Z3635⟩⟩,⟨⟨Z548,(R (R Z4915 u20 20) u84 84),Z548,Z548⟩,⟨Z1743,Z5433,Z1743,Z1743⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6835,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3858,Z7608,Z3858,Z3858⟩⟩,⟨⟨(R (R (R Z807 u76 76) u79 79) u112 112),(R (R Z5060 u20 20) u84 84),(R (R (R Z807 u76 76) u79 79) u112 112),(R (R (R Z807 u76 76) u79 79) u112 112)⟩,⟨Z1951,Z5611,Z1951,Z1951⟩,⟨(R u120 Z2908 120),Z6974,(R u120 Z2908 120),(R u120 Z2908 120)⟩,(R (R Z4154 u20 20) u84 84)⟩,⟨⟨(R u23 (R u7 Z1132 7) 23),(R (R Z5139 u20 20) u84 84),(R u23 (R u7 Z1132 7) 23),(R u23 (R u7 Z1132 7) 23)⟩,⟨Z2175,(R Z5754 u112 112),Z2175,Z2175⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7176,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩,(R Z4476 u100 100)⟩⟩,⟨⟨⟨(R Z295 u72 72),(R (R (R Z4792 u76 76) u90 90) u112 112),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1484,(R Z5314 u90 90),Z1484,Z1484⟩,⟨(R Z2342 u125 125),Z6735,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3677,Z7467,Z3677,Z3677⟩⟩,⟨⟨Z564,(R (R Z4945 u90 90) u112 112),Z564,Z564⟩,⟨(R (R Z1788 u3 3) u39 39),Z5469,(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨(R u116 Z2647 116),Z6865,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨(R (R Z3988 u76 76) u90 90),Z7662,(R (R Z3988 u76 76) u90 90),(R (R Z3988 u76 76) u90 90)⟩⟩,⟨⟨Z882,(R (R (R Z5079 u20 20) u84 84) u90 90),Z882,Z882⟩,⟨Z1975,Z5638,Z1975,Z1975⟩,⟨(R u121 Z2951 121),Z7037,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4220⟩,⟨⟨(R u57 Z1248 57),(R (R Z5161 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2217,(R Z5796 u112 112),Z2217,Z2217⟩,⟨Z3373,Z7210,Z3373,Z3373⟩,Z4554⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29048 ok29048)
