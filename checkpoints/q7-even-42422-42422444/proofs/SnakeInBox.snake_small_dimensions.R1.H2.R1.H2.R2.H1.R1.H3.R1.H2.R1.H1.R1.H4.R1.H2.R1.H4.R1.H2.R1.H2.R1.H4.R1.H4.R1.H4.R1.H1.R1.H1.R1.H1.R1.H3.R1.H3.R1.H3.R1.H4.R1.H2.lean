import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private def s35263 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391821) (lf 122056528871456) (lf 90117)) (node (lf 11208532131) (lf 1117010364392734806) (lf 11208532131) (lf 11208532131)) (node (lf 972891882211819656) (lf 1117004869317623884) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 7181459523) (lf 9150621008329054142554) (lf 7181459523) (lf 7181459523))) (node (node (lf 614411) (lf 3449251) (lf 7674737344151785357360) (lf 614411)) (node (lf 11611234445) (lf 116558702215208) (lf 11611234445) (lf 11611234445)) (node (lf 62127843418185) (lf 8634031089679745056822) (lf 62127843418185) (lf 62127843418185)) (node (lf 1957999) (lf 6272586614173472079880) (lf 1957999) (lf 1957999))) (node (node (lf 1812111379) (lf 131950455947304) (lf 122060286967896) (lf 1812111379)) (node (lf 9076653869361651925142) (lf 1117010365802020950) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232641372183) (lf 8412724213885960978504) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986798679) (lf 104462731952136) (lf 7986798679) (lf 7986798679))) (node (node (lf 10671595675) (lf 918844284206678088) (lf 10671595675) (lf 10671595675)) (node (lf 55531042086981) (lf 1026937269984591912) (lf 55531042086981) (lf 55531042086981)) (node (lf 122060489244874) (lf 8265123246295321624660) (lf 122060489244874) (lf 122060489244874)) (node (lf 3326223) (lf 7969930269934786052116) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1335431) (lf 3227993) (lf 107763145932836) (lf 1335431)) (node (lf 10773348921001831055364) (lf 1144034161180262490) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8634058124478226456714) (lf 1080981569856733270) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 15369789605) (lf 8855491120846208843872) (lf 15369789605) (lf 15369789605))) (node (node (lf 7526974222789667537028) (lf 109960223064075) (lf 13289062470) (lf 7526974222789667537028)) (node (lf 11879702699) (lf 123156846313568) (lf 11879702699) (lf 11879702699)) (node (lf 123709085524113) (lf 9371927874227233570870) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507192090855) (lf 7674566185375712411656) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 14295408787) (lf 116559775956999) (lf 14295408787) (lf 14295408787)) (node (lf 69823216672815) (lf 1144039660147687524) (lf 69823216672815) (lf 69823216672815)) (node (lf 9076798002144061571222) (lf 9371999941716876279880) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 25233924214) (lf 118756383326216) (lf 25233924214) (lf 25233924214))) (node (node (lf 2214846491) (lf 1080973870792310856) (lf 2214846491) (lf 2214846491)) (node (lf 125908377182341) (lf 1080983764853276712) (lf 125908377182341) (lf 125908377182341)) (node (lf 105785658223678075989245982) (lf 8855473099850629562452) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3211553) (lf 8191102048734865047574) (lf 3211553) (lf 3211553)))) (node (node (node (lf 2483200005) (lf 3391845) (lf 104464745218086) (lf 2483200005)) (node (lf 88858040197222780681601030) (lf 1080989262411497479) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114912724082829) (lf 1035953270164340836) (lf 114912724082829) (lf 114912724082829)) (node (lf 1108016365720846534) (lf 9150639029324633423974) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1695883) (lf 117658214260822) (lf 108864805060676) (lf 1695883)) (node (lf 132503030849709) (lf 1080963976596946998) (lf 132503030849709) (lf 132503030849709)) (node (lf 6107586579) (lf 9372062982216054931510) (lf 6107586579) (lf 6107586579)) (node (lf 1974385) (lf 828753600028393480) (lf 1974385) (lf 1974385))) (node (node (lf 12282224791) (lf 126455380754443) (lf 12282224791) (lf 12282224791)) (node (lf 17114325151) (lf 125355869110312) (lf 17114325151) (lf 17114325151)) (node (lf 12691900407449987498068) (lf 9150548943038434689100) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 140203773386943) (lf 882806691430170636) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 14966579355) (lf 1080976069815566412) (lf 14966579355) (lf 14966579355)) (node (lf 127007486189767) (lf 1144050653250650152) (lf 127007486189767) (lf 127007486189767)) (node (lf 140202699579551) (lf 8486511197877514797142) (lf 140202699579551) (lf 140202699579551)) (node (lf 3178801) (lf 8781587010278994346006) (lf 3178801) (lf 3178801)))) (node (node (node (lf 188423) (lf 3342703) (lf 12349423658) (lf 188423)) (node (lf 1400875) (lf 1144040757645852683) (lf 1400875) (lf 1400875)) (node (lf 6375989319) (lf 7822320307239519846454) (lf 6375989319) (lf 6375989319)) (node (lf 16040943787) (lf 76974940848136) (lf 16040943787) (lf 16040943787))) (node (node (lf 3288604689) (lf 139648446742539) (lf 118760544075846) (lf 3288604689)) (node (lf 3422855189) (lf 1117004868243882060) (lf 3422855189) (lf 3422855189)) (node (lf 1531270608053633044) (lf 9150539933640156676168) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1666396739890462770) (lf 7305703361494888349704) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12416360585) (lf 900819990092513334) (lf 12416360585) (lf 12416360585)) (node (lf 13624713411) (lf 1008916274136809512) (lf 13624713411) (lf 13624713411)) (node (lf 16711885013) (lf 9150611993433217990732) (lf 16711885013) (lf 16711885013)) (node (lf 3383707) (lf 90169885884436) (lf 3383707) (lf 3383707))) (node (node (lf 1319069) (lf 1117009264881107028) (lf 1319069) (lf 1319069)) (node (lf 44535120437257) (lf 981894681473007688) (lf 44535120437257) (lf 44535120437257)) (node (lf 1585320401054597152) (lf 9371999949413457674326) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3350935) (lf 8191102054232423186464) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155659) (lf 3244369) (lf 91270471270436) (lf 155659)) (node (lf 11476983971) (lf 1008926172627337306) (lf 11476983971) (lf 11476983971)) (node (lf 58829979607107) (lf 1008922876307046484) (lf 58829979607107) (lf 58829979607107)) (node (lf 15369789603) (lf 9371999951612480929882) (lf 15369789603) (lf 15369789603))) (node (node (lf 1663115) (lf 3187075) (lf 8191327243009885143088) (lf 1663115)) (node (lf 11611185293) (lf 125354795368488) (lf 11611185293) (lf 11611185293)) (node (lf 53331750363153) (lf 8265105215404137693238) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856929839) (lf 7969687068957837836296) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10403094675) (lf 136348770959400) (lf 10403094675) (lf 10403094675)) (node (lf 1515703) (lf 1035947771532460122) (lf 1515703) (lf 1515703)) (node (lf 119311441748167) (lf 9371954905720602493000) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130791) (lf 7453376393276635529224) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698127515) (lf 963880280480464968) (lf 14698127515) (lf 14698127515)) (node (lf 97926090784102505085681668) (lf 1144030862041055272) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1826911) (lf 9371927890719907987540) (lf 1826911) (lf 1826911)) (node (lf 3293461) (lf 122055723565076) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1335443) (lf 3473755) (lf 114360215797796) (lf 1335443)) (node (lf 125355869642914) (lf 1035951066443415563) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535388921925) (lf 1026940573351444570) (lf 44535388921925) (lf 44535388921925)) (node (lf 1892455) (lf 9372026976508780085344) (lf 1892455) (lf 1892455))) (node (node (lf 139275) (lf 126452897726475) (lf 13960151120) (lf 139275)) (node (lf 11745452199) (lf 131952939335792) (lf 11745452199) (lf 11745452199)) (node (lf 8855378520966094717072) (lf 9150593966940080570422) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 140203907735727) (lf 6125057697579801018376) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14295408773) (lf 119858310889479) (lf 14295408773) (lf 14295408773)) (node (lf 11732696719070564040734) (lf 1080992563899269226) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1777753) (lf 8043735291414593568844) (lf 1777753) (lf 1777753)) (node (lf 16712122552) (lf 6125012663782550487052) (lf 16712122552) (lf 16712122552))) (node (node (lf 2080595991) (lf 1117002668079775816) (lf 2080595991) (lf 2080595991)) (node (lf 8412670170696942895236) (lf 1080987063388209192) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 123710025195679) (lf 9150639019429028773972) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326241) (lf 891813891356016662) (lf 3326241) (lf 3326241)))) (node (node (node (lf 10000343173) (lf 3539301) (lf 8191246172719034187814) (lf 10000343173)) (node (lf 127005875364007) (lf 1117018059967332363) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912724033677) (lf 1144039661221429348) (lf 114912724033677) (lf 114912724033677)) (node (lf 1108016365720617126) (lf 9372026982006338224234) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1433759) (lf 125354795655268) (lf 114362363281476) (lf 1433759)) (node (lf 132503030833297) (lf 954873082634993736) (lf 132503030833297) (lf 132503030833297)) (node (lf 14295916691) (lf 8412634141893413404744) (lf 14295916691) (lf 14295916691)) (node (lf 1657386792661942320) (lf 7674593206973476683784) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10805764245) (lf 128654404313194) (lf 10805764245) (lf 10805764245)) (node (lf 12416589985) (lf 139649520484392) (lf 12416589985) (lf 12416589985)) (node (lf 14564384981) (lf 8486484170782192386124) (lf 14564384981) (lf 14564384981)) (node (lf 140203706269886) (lf 12349177868) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1318945) (lf 981901276059746388) (lf 1318945) (lf 1318945)) (node (lf 8486430125394151096454) (lf 963870387358842934) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9371954918371161129118) (lf 9371954913417183887446) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3391797) (lf 7305649328194964455450) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1237127) (lf 3457393) (lf 7674755355251759988778) (lf 1237127)) (node (lf 11745468587) (lf 1117021358502264843) (lf 11745468587) (lf 11745468587)) (node (lf 14027448519) (lf 8412616117599299239990) (lf 14027448519) (lf 14027448519)) (node (lf 1071985919098699946) (lf 7231790284410349322248) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 10805715085) (lf 11543052299) (lf 7969930299621600002122) (lf 10805715085)) (node (lf 30239992635415) (lf 1008922875233304660) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311307415701) (lf 8412679177889687191624) (lf 119311307415701) (lf 119311307415701)) (node (lf 1859795) (lf 96766150443016) (lf 1859795) (lf 1859795))) (node (node (lf 14563942537) (lf 963870384875814966) (lf 14563942537) (lf 14563942537)) (node (lf 14161600707) (lf 1080973869248479272) (lf 14161600707) (lf 14161600707)) (node (lf 16711885001) (lf 8855491109851092566092) (lf 16711885001) (lf 16711885001)) (node (lf 3260681) (lf 8781397857995132813332) (lf 3260681) (lf 3260681))) (node (node (lf 15100813469) (lf 981902375839809622) (lf 15100813469) (lf 15100813469)) (node (lf 12101460469257547055112) (lf 1053952275511066696) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 123709958062288) (lf 8412724223781565628506) (lf 123709958062288) (lf 123709958062288)) (node (lf 3342661) (lf 882806692772347936) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424597) (lf 96768029491236) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 1053962168632688730) (lf 15235113123) (lf 15235113123)) (node (lf 120410416455883) (lf 1080980470345105492) (lf 120410416455883) (lf 120410416455883)) (node (lf 8634112179769926238370) (lf 8486529217773582450784) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 9887797105876965343236) (lf 3383707) (lf 891820490707484740) (lf 9887797105876965343236)) (node (lf 3288719399) (lf 136349911810088) (lf 3288719399) (lf 3288719399)) (node (lf 123709085573325) (lf 8855401025763917086774) (lf 123709085573325) (lf 123709085573325)) (node (lf 69826572574799) (lf 6125039683181291503624) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14161207443) (lf 100067101958198) (lf 14161207443) (lf 14161207443)) (node (lf 12819259547) (lf 1026943870812586080) (lf 12819259547) (lf 12819259547)) (node (lf 122609976631495) (lf 9150611991234194735176) (lf 122609976631495) (lf 122609976631495)) (node (lf 17114783959) (lf 108860778528776) (lf 17114783959) (lf 17114783959))) (node (node (lf 88521223397525) (lf 1008916276754251848) (lf 88521223397525) (lf 88521223397525)) (node (lf 117111747289283) (lf 1035945568885194792) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332690001999) (lf 8855446078252865290324) (lf 53332690001999) (lf 53332690001999)) (node (lf 3277079) (lf 8191075027137100775446) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1089541) (lf 3342687) (lf 130852890460196) (lf 1089541)) (node (lf 1368103) (lf 1080987063388209163) (lf 1368103) (lf 1368103)) (node (lf 1495239061920104516) (lf 1117012565899018330) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 61029808136231) (lf 9150621013826612281444) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 81605370723245044590002182) (lf 10469310475) (lf 14899675230) (lf 81605370723245044590002182)) (node (lf 16040452263) (lf 918834390011314230) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 8855464076158700388406) (lf 1728595) (lf 1728595)) (node (lf 140203773452495) (lf 7010501413119470108680) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 47832446984211) (lf 123156845821959) (lf 47832446984211) (lf 47832446984211)) (node (lf 2089151) (lf 1144050655263965304) (lf 2089151) (lf 2089151)) (node (lf 53332287348809) (lf 8855392030659290234956) (lf 53332287348809) (lf 53332287348809)) (node (lf 69826438225983) (lf 8781343810401557757964) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 6375596055) (lf 981896878013235276) (lf 6375596055) (lf 6375596055)) (node (lf 47834058006599) (lf 1117018059967332392) (lf 47834058006599) (lf 47834058006599)) (node (lf 140202833862863) (lf 9372062998708729348180) (lf 140202833862863) (lf 140202833862863)) (node (lf 3260711) (lf 8191210135125922136086) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074117765) (lf 3457383) (lf 114360350015526) (lf 11074117765)) (node (lf 1035927981531652230) (lf 1144039659006836836) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1695823) (lf 1144040760733057126) (lf 1695823) (lf 1695823)) (node (lf 61030076604459) (lf 5903588682303826657288) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187857) (lf 128653330300935) (lf 122058944790596) (lf 1187857)) (node (lf 450611) (lf 1026930676673052744) (lf 450611) (lf 450611)) (node (lf 14698569923) (lf 9150503904843137646664) (lf 14698569923) (lf 14698569923)) (node (lf 16174948529) (lf 8781397851398063046664) (lf 16174948529) (lf 16174948529))) (node (node (lf 10805764233) (lf 136350985674872) (lf 10805764233) (lf 10805764233)) (node (lf 12752126112) (lf 1035927976698888232) (lf 12752126112) (lf 12752126112)) (node (lf 136903762043081) (lf 9371927886321861476428) (lf 136903762043081) (lf 136903762043081)) (node (lf 3260675) (lf 111060070252556) (lf 3260675) (lf 3260675))) (node (node (lf 1297089471455674384) (lf 1008922874092453972) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 1646665) (lf 1035927981396901942) (lf 1646665) (lf 1646665)) (node (lf 53332690018385) (lf 9150611998930776129622) (lf 53332690018385) (lf 53332690018385)) (node (lf 3359031) (lf 7305703371390492999706) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9740205138888510980100) (lf 3391859) (lf 891813893100847152) (lf 9740205138888510980100)) (node (lf 15772016811) (lf 1117024658312331376) (lf 15772016811) (lf 15772016811)) (node (lf 14966972619) (lf 9371846809433940754486) (lf 14966972619) (lf 14966972619)) (node (lf 1925293) (lf 81372987424776) (lf 1925293) (lf 1925293))) (node (node (lf 11879456905) (lf 112155286634507) (lf 118760812511306) (lf 11879456905)) (node (lf 11437512780695877238806) (lf 1080980469271363668) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 117112082825364) (lf 9150548940839411433544) (lf 117112082825364) (lf 117112082825364)) (node (lf 2023543) (lf 972878683709308936) (lf 2023543) (lf 2023543))) (node (node (lf 972865490509791368) (lf 1035927978913873974) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1613893) (lf 981896874993221672) (lf 1613893) (lf 1613893)) (node (lf 52232909840411) (lf 9372062994310682837068) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244301) (lf 12349243412) (lf 3244301) (lf 3244301))) (node (node (lf 15100813457) (lf 1026938371845161046) (lf 15100813457) (lf 15100813457)) (node (lf 119311039013063) (lf 954875282731991116) (lf 119311039013063) (lf 119311039013063)) (node (lf 123709555343520) (lf 9150593986731289870426) (lf 123709555343520) (lf 123709555343520)) (node (lf 3260743) (lf 8191237162221244547104) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1335429) (lf 3408215) (lf 972878685588357156) (lf 1335429)) (node (lf 6778298403) (lf 1080983766665396314) (lf 6778298403) (lf 6778298403)) (node (lf 129207314800843) (lf 1008923975818674262) (lf 129207314800843) (lf 129207314800843)) (node (lf 1603336999258325028) (lf 9371972933313251541088) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 95118293049477) (lf 3506559) (lf 13154844740) (lf 95118293049477)) (node (lf 4228243499) (lf 112161730035788) (lf 4228243499) (lf 4228243499)) (node (lf 132505178579145) (lf 8412697182392592056374) (lf 132505178579145) (lf 132505178579145)) (node (lf 69826438324271) (lf 7010483398720960593928) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 5704425491) (lf 112161729380359) (lf 5704425491) (lf 5704425491)) (node (lf 12752142490) (lf 1035953269090599012) (lf 12752142490) (lf 12752142490)) (node (lf 135804653068439) (lf 9150620998433449492552) (lf 135804653068439) (lf 135804653068439)) (node (lf 16577650871) (lf 8191291192222633558024) (lf 16577650871) (lf 16577650871))) (node (node (lf 87971467575444) (lf 1026930675532202056) (lf 87971467575444) (lf 87971467575444)) (node (lf 117111478853765) (lf 1008926169741606952) (lf 117111478853765) (lf 117111478853765)) (node (lf 69825364451415) (lf 8855464092651374805076) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195163) (lf 8191093041535610290198) (lf 3195163) (lf 3195163)))) (node (node (node (lf 4630585349) (lf 3473761) (lf 936849888703545382) (lf 4630585349)) (node (lf 56628540153895) (lf 1144037459110920203) (lf 56628540153895) (lf 56628540153895)) (node (lf 1495237412451287052) (lf 1053965469650600032) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 13208400242012120989734) (lf 9371999957110039068772) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 1433745) (lf 100066027552779) (lf 7969930293024530235454) (lf 1433745)) (node (lf 62125695639569) (lf 1008906382558887990) (lf 62125695639569) (lf 62125695639569)) (node (lf 5704933395) (lf 8855491097756464660534) (lf 5704933395) (lf 5704933395)) (node (lf 8855513644349823500462) (lf 7969732104954111623176) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10256777044239291965446) (lf 125355869110279) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 17114325151) (lf 116559775957032) (lf 17114325151) (lf 17114325151)) (node (lf 66526963769429) (lf 8412679180088710447180) (lf 66526963769429) (lf 66526963769429)) (node (lf 1720444884026638398) (lf 91268860657676) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 12819112095) (lf 1026932871938015243) (lf 12819112095) (lf 12819112095)) (node (lf 98531217785703672605851654) (lf 1117021358502264872) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 122610245099679) (lf 8855419057754612645974) (lf 122610245099679) (lf 122610245099679)) (node (lf 3195179) (lf 8191246163922941165590) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221798021) (lf 3457387) (lf 8781623047872106397734) (lf 13221798021)) (node (lf 26940786663433) (lf 1117019160485757030) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449747535) (lf 1117024660526923888) (lf 7449747535) (lf 7449747535)) (node (lf 1630363545428901930) (lf 7010393326728413020168) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 5435957261) (lf 136349911933048) (lf 7969930297422576746566) (lf 5435957261)) (node (lf 1466531) (lf 1117002669220626504) (lf 1466531) (lf 1466531)) (node (lf 46734814781461) (lf 8412670170690432434248) (lf 46734814781461) (lf 46734814781461)) (node (lf 974899) (lf 93467615510536) (lf 974899) (lf 974899))) (node (node (lf 14563860617) (lf 139649520558206) (lf 14563860617) (lf 14563860617)) (node (lf 5033730115) (lf 918844280247222312) (lf 5033730115) (lf 5033730115)) (node (lf 136904298930389) (lf 9371954907919625748556) (lf 136904298930389) (lf 136904298930389)) (node (lf 3449251) (lf 122055186694156) (lf 3449251) (lf 3449251))) (node (node (lf 123705863954589) (lf 1053958868151468039) (lf 123705863954589) (lf 123705863954589)) (node (lf 48933703852103) (lf 1144014372453990454) (lf 48933703852103) (lf 48933703852103)) (node (lf 1585320401457315920) (lf 9150621006130030886998) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3162431) (lf 828752502127362080) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1138699) (lf 3252619) (lf 1071957878195994672) (lf 1138699)) (node (lf 97318390292621) (lf 11544002600) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040845519) (lf 7896161326730020814902) (lf 16040845519) (lf 16040845519)) (node (lf 1876173) (lf 7674521149379438624776) (lf 1876173) (lf 1876173))) (node (node (lf 14027202705) (lf 119852807553035) (lf 8781623070961850581072) (lf 14027202705)) (node (lf 105015642841255) (lf 1008923974744932438) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232775720983) (lf 8634058121173113978952) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121147447) (lf 7231979435594699227144) (lf 8121147447) (lf 8121147447))) (node (node (lf 972878685320413320) (lf 1116992772206690358) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 55531042021443) (lf 1117004865827602472) (lf 55531042021443) (lf 55531042021443)) (node (lf 1558295504352788506) (lf 8634040113371674230868) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211535) (lf 7969885233938512265236) (lf 3211535) (lf 3211535))) (node (node (lf 2886000675) (lf 1053959969609433174) (lf 2886000675) (lf 2886000675)) (node (lf 972891882211819716) (lf 1026932876770050124) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 6778806339) (lf 8855464095949909688410) (lf 6778806339) (lf 6778806339)) (node (lf 3162443) (lf 7969930276531855818784) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 155653) (lf 3440973) (lf 828753601907441700) (lf 155653)) (node (lf 11476967587) (lf 1117010363385823243) (lf 11476967587) (lf 11476967587)) (node (lf 972891882211803272) (lf 1144026467081896012) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 7181459491) (lf 9371981937213971415130) (lf 7181459491) (lf 7181459491))) (node (node (lf 1155211) (lf 3473785) (lf 7969885249331675054128) (lf 1155211)) (node (lf 97318390243469) (lf 117658213859368) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192781) (lf 9150539923744552026166) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856929895) (lf 6493947543058389352456) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1812127763) (lf 131950724382760) (lf 8781650096957661364312) (lf 1812127763)) (node (lf 9076626847213796245654) (lf 1144031963566293078) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038939215151174) (lf 8634085142770878251080) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986798647) (lf 7453367386077380771848) (lf 7986798647) (lf 7986798647))) (node (node (lf 120407194837147) (lf 954873081225707592) (lf 120407194837147) (lf 120407194837147)) (node (lf 46734412128261) (lf 1053958868151468072) (lf 46734412128261) (lf 46734412128261)) (node (lf 122060489244826) (lf 8634058127770183745620) (lf 122060489244826) (lf 122060489244826)) (node (lf 3178773) (lf 114359142055956) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597575) (lf 3359067) (lf 8191246171619522560036) (lf 1597575)) (node (lf 125905692565667) (lf 1026943869403299936) (lf 125905692565667) (lf 125905692565667)) (node (lf 8634058123378647646346) (lf 1117010366875762774) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 125909316706469) (lf 9150639026026098540640) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 7527046280383705464964) (lf 112159246352395) (lf 936859785516154954) (lf 7527046280383705464964)) (node (lf 11879702695) (lf 125355869569124) (lf 11879702695) (lf 11879702695)) (node (lf 132506252353681) (lf 8412724203990356328502) (lf 132506252353681) (lf 132506252353681)) (node (lf 140203907735787) (lf 7969714090555602108424) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 117108525670547) (lf 116559776374868) (lf 117108525670547) (lf 117108525670547)) (node (lf 69823216672799) (lf 1053968767111741542) (lf 69823216672799) (lf 69823216672799)) (node (lf 9076770979996205891734) (lf 9150666034429723279432) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 206716307161176) (lf 122054918258696) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 2214846487) (lf 1080973869248479243) (lf 2214846487) (lf 2214846487)) (node (lf 8412670172896167502018) (lf 1117012562409111592) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 123710025195735) (lf 9150621005030519259220) (lf 123710025195735) (lf 123710025195735)) (node (lf 3244321) (lf 91269531746326) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4630683653) (lf 3424613) (lf 107763280150566) (lf 4630683653)) (node (lf 88859811084653856798556166) (lf 1080989263955099748) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 112713566560397) (lf 1053967668673855588) (lf 112713566560397) (lf 112713566560397)) (node (lf 1108016365720846502) (lf 9150666050922397696102) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1302663) (lf 123155772399712) (lf 111063828348996) (lf 1302663)) (node (lf 16174686383) (lf 1116992773615976502) (lf 16174686383) (lf 16174686383)) (node (lf 14430150867) (lf 7822338331533634011208) (lf 14430150867) (lf 14430150867)) (node (lf 62129856716849) (lf 7231871349203642138632) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14429708439) (lf 128654404042759) (lf 14429708439) (lf 14429708439)) (node (lf 12819308721) (lf 128654404042792) (lf 12819308721) (lf 12819308721)) (node (lf 123709622509781) (lf 9371909871923351961676) (lf 123709622509781) (lf 123709622509781)) (node (lf 140204243271902) (lf 909828289194442764) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 12819095703) (lf 1117004866834595916) (lf 12819095703) (lf 12819095703)) (node (lf 127008023060679) (lf 900819992575541302) (lf 127008023060679) (lf 127008023060679)) (node (lf 9371954918371161194702) (lf 8634085150467459645526) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3211569) (lf 8191327228716233981974) (lf 3211569) (lf 3211569)))) (node (node (node (lf 319495) (lf 3375473) (lf 7453367404769078444074) (lf 319495)) (node (lf 1342097980609806346) (lf 1080992562489983082) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 7449731143) (lf 7896107283534492270646) (lf 7449731143) (lf 7449731143)) (node (lf 15772246187) (lf 5534689829625983565832) (lf 15772246187) (lf 15772246187))) (node (node (lf 5436088337) (lf 139648446849150) (lf 122059079008326) (lf 5436088337)) (node (lf 303125) (lf 1144026466008154188) (lf 303125) (lf 303125)) (node (lf 1531272257522401300) (lf 9371900862525073948744) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2023651) (lf 7453277314084833198088) (lf 2023651) (lf 2023651))) (node (node (lf 14563844233) (lf 900819985864507403) (lf 14563844233) (lf 14563844233)) (node (lf 14161584323) (lf 1026930672914726952) (lf 14161584323) (lf 14161584323)) (node (lf 136904298930377) (lf 9371972922318135263308) (lf 136904298930377) (lf 136904298930377)) (node (lf 3178761) (lf 7305658332095684329492) (lf 3178761) (lf 3178761))) (node (node (lf 15100813469) (lf 1144030862645379156) (lf 15100813469) (lf 15100813469)) (node (lf 48933166948361) (lf 1008916279237279816) (lf 48933166948361) (lf 48933166948361)) (node (lf 123710025179345) (lf 9150666042126304673878) (lf 123710025179345) (lf 123710025179345)) (node (lf 3547567) (lf 91270202834976) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548875) (lf 3342673) (lf 7453250307880231714852) (lf 548875)) (node (lf 12013854883) (lf 1026940568519524363) (lf 12013854883) (lf 12013854883)) (node (lf 99739700883462732043010058) (lf 1026937274816561236) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15772475619) (lf 9150666044325327929434) (lf 15772475619) (lf 15772475619))) (node (node (lf 1155085) (lf 3219847) (lf 118759067680816) (lf 1155085)) (node (lf 792728653582860428) (lf 126454307012648) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 101553310987325458780586000) (lf 8412679167994082541622) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 69826572574823) (lf 84671522357256) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 12013707411) (lf 139646432772103) (lf 12013707411) (lf 12013707411)) (node (lf 16711622839) (lf 1053962170041974874) (lf 16711622839) (lf 16711622839)) (node (lf 122610110881991) (lf 8486529204579442917448) (lf 122610110881991) (lf 122610110881991)) (node (lf 16712130775) (lf 7674737322161552801800) (lf 16712130775) (lf 16712130775))) (node (node (lf 14698143899) (lf 963880277192015883) (lf 14698143899) (lf 14698143899)) (node (lf 97926681079912863791333380) (lf 981902372551442472) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332690034775) (lf 8412724220483030745172) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162391) (lf 130851816718356) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597587) (lf 3490139) (lf 8191327236412815376420) (lf 1597587)) (node (lf 125355399856260) (lf 1053965467167572064) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535388921869) (lf 1035947772606201946) (lf 44535388921869) (lf 44535388921869)) (node (lf 61029808365639) (lf 9372063005305799114848) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 253969) (lf 131950455947275) (lf 1071971072872398928) (lf 253969)) (node (lf 12819226795) (lf 136350985846904) (lf 12819226795) (lf 12819226795)) (node (lf 8855446076609906966672) (lf 9371954895824997842998) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 140203773485287) (lf 6272631650169745866760) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 117108525670533) (lf 119858311258202) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564855) (lf 1117021360918298730) (lf 1564855) (lf 1564855)) (node (lf 53332287348821) (lf 8412670172889455689804) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905708208312) (lf 6272586616372495335436) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 4228112411) (lf 1144024265575612488) (lf 4228112411) (lf 4228112411)) (node (lf 8412670172895966150788) (lf 1117015860944044072) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123710025162959) (lf 9371999948313946046548) (lf 123710025162959) (lf 123710025162959)) (node (lf 3309861) (lf 972878684648833046) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074084997) (lf 3359079) (lf 108862791794726) (lf 11074084997)) (node (lf 819750800901554310) (lf 1117018061242564708) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14027432077) (lf 1053968768185483366) (lf 14027432077) (lf 14027432077)) (node (lf 9076870067985174806694) (lf 9372063010803357253738) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1695903) (lf 125354795368459) (lf 8781587035567761784900) (lf 1695903)) (node (lf 16174686353) (lf 963880281889751112) (lf 16174686353) (lf 16174686353)) (node (lf 14698602707) (lf 8486421118188385828936) (lf 14698602707) (lf 14698602707)) (node (lf 202317723467824) (lf 7969741112153366380552) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 10134659209) (lf 131952939163760) (lf 10134659209) (lf 10134659209)) (node (lf 104465954111648) (lf 900819985864507432) (lf 104465954111648) (lf 104465954111648)) (node (lf 123709622509769) (lf 8634058123372137234508) (lf 123709622509769) (lf 123709622509769)) (node (lf 3162371) (lf 107761535320076) (lf 3162371) (lf 3162371))) (node (node (lf 158331889238032) (lf 1008922871206674439) (lf 158331889238032) (lf 158331889238032)) (node (lf 8486466154191170060422) (lf 981884785868357686) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9371954918370892693662) (lf 8486529212276024311894) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3473717) (lf 7305658335394219212826) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1368199) (lf 3482023) (lf 8191264189316566958122) (lf 1368199)) (node (lf 11611234467) (lf 1117021359777448042) (lf 11611234467) (lf 11611234467)) (node (lf 14966989007) (lf 8633977046484216512566) (lf 14966989007) (lf 14966989007)) (node (lf 1974507) (lf 7305577260705321746440) (lf 1974507) (lf 1974507))) (node (node (lf 11879456909) (lf 100064618266664) (lf 8191291228506517274698) (lf 11879456909)) (node (lf 34638307581975) (lf 1026937273742819412) (lf 34638307581975) (lf 34638307581975)) (node (lf 118761551708356) (lf 8486466154184659615816) (lf 118761551708356) (lf 118761551708356)) (node (lf 1859763) (lf 882806691161735176) (lf 1859763) (lf 1859763))) (node (node (lf 14564139169) (lf 981884783385329718) (lf 14564139169) (lf 14564139169)) (node (lf 15235342531) (lf 1117002666804314152) (lf 15235342531) (lf 15235342531)) (node (lf 9150593986187843240136) (lf 9150639015030982262860) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3293449) (lf 891813891221798932) (lf 3293449) (lf 3293449))) (node (node (lf 1319057) (lf 1008923973335646294) (lf 1319057) (lf 1319057)) (node (lf 114912455614661) (lf 1080973873275338824) (lf 114912455614661) (lf 114912455614661)) (node (lf 123709958062240) (lf 8486511200076538052698) (lf 123709958062240) (lf 123709958062240)) (node (lf 3162439) (lf 999900283084193824) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1106053) (lf 3473749) (lf 882806693040783396) (lf 1106053)) (node (lf 8338730055520019054755) (lf 1053962166686400523) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 120410282221763) (lf 1117009267364134996) (lf 120410282221763) (lf 120410282221763)) (node (lf 1876069) (lf 8634103170363527299168) (lf 1876069) (lf 1876069))) (node (node (lf 86321394720901) (lf 3408255) (lf 909834889216999492) (lf 86321394720901)) (node (lf 4228259887) (lf 139648446742568) (lf 4228259887) (lf 4228259887)) (node (lf 123709085573321) (lf 9150548930943806783542) (lf 123709085573321) (lf 123709085573321)) (node (lf 69826572574767) (lf 6272613635771236352008) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12013756563) (lf 100067101294603) (lf 12013756563) (lf 12013756563)) (node (lf 12819194011) (lf 1053965468576858208) (lf 12819194011) (lf 12819194011)) (node (lf 122609976631447) (lf 9371972920119112007752) (lf 122609976631447) (lf 122609976631447)) (node (lf 17114783927) (lf 8781541966586139164680) (lf 17114783927) (lf 17114783927))) (node (node (lf 88521223397517) (lf 1008916274136809483) (lf 88521223397517) (lf 88521223397517)) (node (lf 125908377182403) (lf 1080981565829988392) (lf 125908377182403) (lf 125908377182403)) (node (lf 69825498701911) (lf 9150593983432754987092) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293463) (lf 87970996813846) (lf 3293463) (lf 3293463)))) (node (node (node (lf 872488965) (lf 3375457) (lf 828759099599880230) (lf 872488965)) (node (lf 25841275035683) (lf 1117015861950873696) (lf 25841275035683) (lf 25841275035683)) (node (lf 12248998395249496195084) (lf 1144034163663290458) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 13208400242012121219142) (lf 9371981942711529554020) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1187979) (lf 11544002567) (lf 1071978769453793374) (lf 1187979)) (node (lf 16040583343) (lf 954863187030343734) (lf 16040583343) (lf 16040583343)) (node (lf 5839167571) (lf 9150611981338590085174) (lf 5839167571) (lf 5839167571)) (node (lf 140203773452463) (lf 7305649318299359805448) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 47832447049751) (lf 123156846141536) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819292319) (lf 100067101294632) (lf 12819292319) (lf 12819292319)) (node (lf 66526963769431) (lf 9150539935839179931724) (lf 66526963769431) (lf 66526963769431)) (node (lf 1720444884563640414) (lf 6272631652368769122316) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 6375858207) (lf 981896878281670732) (lf 6375858207) (lf 6375858207)) (node (lf 56630687899719) (lf 1144039658134208552) (lf 56630687899719) (lf 56630687899719)) (node (lf 140202833862815) (lf 8265123247394833252438) (lf 140202833862815) (lf 140202833862815)) (node (lf 3309863) (lf 107762206408726) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221601413) (lf 3359083) (lf 8781587019075087368230) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 1053968763756265483) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436465227) (lf 1080992564973011050) (lf 5436465227) (lf 5436465227)) (node (lf 58830516477995) (lf 6124949611188743929864) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1140957193) (lf 128653330300939) (lf 130855037943876) (lf 1140957193)) (node (lf 1499315) (lf 1035937875927810120) (lf 1499315) (lf 1499315)) (node (lf 14698569875) (lf 9371864833728054919240) (lf 14698569875) (lf 14698569875)) (node (lf 132507124760752) (lf 6494019600652427411464) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 12416458903) (lf 136350985551883) (lf 12416458903) (lf 12416458903)) (node (lf 12349472928) (lf 1080963973643681832) (lf 12349472928) (lf 12349472928)) (node (lf 14564384969) (lf 8412724216084984234060) (lf 14564384969) (lf 14564384969)) (node (lf 3285391) (lf 114358605185036) (lf 3285391) (lf 3285391))) (node (node (lf 158336117121040) (lf 1026937272333533268) (lf 158336117121040) (lf 158336117121040)) (node (lf 44535120453701) (lf 1053942379906416694) (lf 44535120453701) (lf 44535120453701)) (node (lf 53332690018337) (lf 9371972927815693402198) (lf 53332690018337) (lf 53332690018337)) (node (lf 3408183) (lf 12349292570) (lf 3408183) (lf 3408183)))) (node (node (node (lf 79791760605864921497911300) (lf 3424627) (lf 936849889374634032) (lf 79791760605864921497911300)) (node (lf 15771984035) (lf 1144046255204073483) (lf 15771984035) (lf 15771984035)) (node (lf 16040714443) (lf 8633995060882726027318) (lf 16040714443) (lf 16040714443)) (node (lf 1974501) (lf 6051207670890045292552) (lf 1974501) (lf 1974501))) (node (node (lf 14026940553) (lf 116557292929064) (lf 130855440597066) (lf 14026940553)) (node (lf 101717107957927) (lf 1117009266290393172) (lf 101717107957927) (lf 101717107957927)) (node (lf 118761551593620) (lf 9371909869724328706120) (lf 118761551593620) (lf 118761551593620)) (node (lf 8523817079) (lf 999900281473581064) (lf 8523817079) (lf 8523817079))) (node (node (lf 972878685320429716) (lf 1053942377423388726) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 46734143692867) (lf 1026932871938015272) (lf 46734143692867) (lf 46734143692867)) (node (lf 1558297154224275530) (lf 8043744303011894837332) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260685) (lf 7969876226739257507860) (lf 3260685) (lf 3260685))) (node (node (lf 1335331) (lf 1026938369496236043) (lf 1335331) (lf 1335331)) (node (lf 114912455614601) (lf 963882481986748492) (lf 114912455614601) (lf 114912455614601)) (node (lf 1859683) (lf 9371954915616207143002) (lf 1859683) (lf 1859683)) (node (lf 3342663) (lf 107762877497376) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 999900283352629284) (lf 1597573)) (node (lf 2751766533) (lf 1117012563415990362) (lf 2751766533) (lf 2751766533)) (node (lf 129207314768067) (lf 1026938374328189014) (lf 129207314768067) (lf 129207314768067)) (node (lf 1603336999258325028) (lf 8855473106447699329120) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 112710479093893) (lf 3539327) (lf 936857586492899398) (lf 112710479093893)) (node (lf 4228243495) (lf 116559776546900) (lf 4228243495) (lf 4228243495)) (node (lf 132506252353741) (lf 8486484158687564480566) (lf 132506252353741) (lf 132506252353741)) (node (lf 110620845065368920025317422) (lf 7231844327605877866504) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5704425477) (lf 112161729863756) (lf 5704425477) (lf 5704425477)) (node (lf 12752076954) (lf 1053967667600113764) (lf 12752076954) (lf 12752076954)) (node (lf 135804116066455) (lf 9371981927318366765128) (lf 135804116066455) (lf 135804116066455)) (node (lf 9372063017957162926262) (lf 114358336749576) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 87971467575436) (lf 1035937874518523976) (lf 87971467575436) (lf 87971467575436)) (node (lf 125907571875973) (lf 1026940568519524392) (lf 125907571875973) (lf 125907571875973)) (node (lf 69825364451407) (lf 9150611997831264501844) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244315) (lf 90170020102166) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1409392645) (lf 3490145) (lf 972878685722574886) (lf 1409392645)) (node (lf 30239724199971) (lf 1035953265466703883) (lf 30239724199971) (lf 30239724199971)) (node (lf 1495239061920055308) (lf 1080987067414872160) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 127008828350631) (lf 9150666049822886068324) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1695889) (lf 109961632866376) (lf 8781587032269226901566) (lf 1695889)) (node (lf 1369121227842846736) (lf 1026920781068402742) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 6107619411) (lf 9150639002936354357302) (lf 6107619411) (lf 6107619411)) (node (lf 9372026984762365821102) (lf 90169080578056) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 84023517546408279781031942) (lf 125355869397092) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819292319) (lf 117659287601192) (lf 12819292319) (lf 12819292319)) (node (lf 66526426865737) (lf 8486466156383682871372) (lf 66526426865737) (lf 66526426865737)) (node (lf 140204310388959) (lf 7453250294686092181516) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 14966595743) (lf 1035940071326973963) (lf 14966595743) (lf 14966595743)) (node (lf 98531217821735768159698950) (lf 1144042956669141032) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 140202699612367) (lf 9150566962934502342742) (lf 140202699612367) (lf 140202699612367)) (node (lf 3244331) (lf 108861718052886) (lf 3244331) (lf 3244331)))) (node (node (node (lf 7231862348606289805445) (lf 3506539) (lf 122056931524646) (lf 7231862348606289805445)) (node (lf 26940786647049) (lf 1117019159478976523) (lf 26940786647049) (lf 26940786647049)) (node (lf 5302214727) (lf 1144046258291196016) (lf 5302214727) (lf 5302214727)) (node (lf 1630361895557480490) (lf 7231754255613330292744) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 2214731785) (lf 136349911810059) (lf 114362497499206) (lf 2214731785)) (node (lf 1466515) (lf 1144024266984898632) (lf 1466515) (lf 1466515)) (node (lf 48933972254741) (lf 8486457146985404858440) (lf 48933972254741) (lf 48933972254741)) (node (lf 811091) (lf 828759097586614280) (lf 811091) (lf 811091))) (node (node (lf 10805747849) (lf 139649520484363) (lf 10805747849) (lf 10805747849)) (node (lf 5033746499) (lf 954873077803057192) (lf 5033746499) (lf 5033746499)) (node (lf 15101272277) (lf 8486529206778466173004) (lf 15101272277) (lf 15101272277)) (node (lf 3482023) (lf 130851279847436) (lf 3482023) (lf 3482023))) (node (node (lf 1319071) (lf 1053958868151468043) (lf 1319071) (lf 1319071)) (node (lf 44535120453641) (lf 918844286689706056) (lf 44535120453641) (lf 44535120453641)) (node (lf 1585320401457315872) (lf 9371981935014948159574) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3244351) (lf 90170691190816) (lf 3244351) (lf 3244351)))) (node (node (node (lf 106507) (lf 3375481) (lf 7305793455477668479024) (lf 106507)) (node (lf 11879686315) (lf 100066027552808) (lf 11879686315) (lf 11879686315)) (node (lf 1712209) (lf 8265096208204882935862) (lf 1712209) (lf 1712209)) (node (lf 1876141) (lf 7969669054559328321544) (lf 1876141) (lf 1876141))) (node (node (lf 7674638256168252833928) (lf 123154362794024) (lf 122059750096976) (lf 7674638256168252833928)) (node (lf 105015642742935) (lf 1026938373254447190) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106488855) (lf 8855419050058031251528) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800679) (lf 7305766411889671651336) (lf 8523800679) (lf 8523800679))) (node (node (lf 1269787) (lf 1116992772475125814) (lf 1269787) (lf 1269787)) (node (lf 46734412161093) (lf 1144026463994478632) (lf 46734412161093) (lf 46734412161093)) (node (lf 122610245066907) (lf 8855401042256591503444) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244303) (lf 8191246162823429537812) (lf 3244303) (lf 3244303))) (node (node (lf 3422871587) (lf 1053959967663112203) (lf 3422871587) (lf 3422871587)) (node (lf 7969930299079227113608) (lf 1035940076024807500) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 6778806307) (lf 9150612001129799385178) (lf 6778806307) (lf 6778806307)) (node (lf 3195211) (lf 114359947362336) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 286725) (lf 3457357) (lf 7305658340891777351716) (lf 286725)) (node (lf 12013838499) (lf 1144031962157006934) (lf 12013838499) (lf 12013838499)) (node (lf 1663051) (lf 963886880033259604) (lf 1663051) (lf 1663051)) (node (lf 15504023779) (lf 8855491117547673960538) (lf 15504023779) (lf 15504023779))) (node (node (lf 1269899) (lf 3506553) (lf 108863462883376) (lf 1269899)) (node (lf 11879686309) (lf 119857237147688) (lf 11879686309) (lf 11879686309)) (node (lf 53331750395921) (lf 9371900852629469298742) (lf 53331750395921) (lf 53331750395921)) (node (lf 69826572574827) (lf 7305604282303086018568) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 5570224147) (lf 136347495235591) (lf 5570224147) (lf 5570224147)) (node (lf 9076653869361651826838) (lf 1008926173768187994) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038939215151126) (lf 8855446071655795523656) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986667575) (lf 8191237149027105013768) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537361555) (lf 954873077803057163) (lf 10537361555) (lf 10537361555)) (node (lf 55530505150469) (lf 1080980466318344232) (lf 55530505150469) (lf 55530505150469)) (node (lf 122060489179290) (lf 8855419056655101018196) (lf 122060489179290) (lf 122060489179290)) (node (lf 3195157) (lf 8191327227616722354196) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335435) (lf 3391835) (lf 108862657576996) (lf 1335435)) (node (lf 125905692565637) (lf 1026943867054456843) (lf 125905692565637) (lf 125905692565637)) (node (lf 8634058124478159274122) (lf 1144031964640034902) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15369543845) (lf 9371999954911015813216) (lf 15369543845) (lf 15369543845))) (node (node (lf 7527046286980976582794) (lf 117656804573195) (lf 13557497930) (lf 7527046286980976582794)) (node (lf 12819243183) (lf 126455381196902) (lf 12819243183) (lf 12819243183)) (node (lf 8855446076609906966728) (lf 8486511180285328752694) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 140203907735783) (lf 8191075019440519381000) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10537312389) (lf 116559775957003) (lf 10537312389) (lf 10537312389)) (node (lf 1432179319744348190) (lf 1117019161895043174) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 9076798002144061472918) (lf 9372026963314640552008) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 25233924184) (lf 8781650052977196253192) (lf 25233924184) (lf 25233924184))) (node (node (lf 4228128799) (lf 1080973871060746312) (lf 4228128799) (lf 4228128799)) (node (lf 7822338331541218279556) (lf 1144034160575987752) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 123710025195727) (lf 9371981933915436531796) (lf 123710025195727) (lf 123710025195727)) (node (lf 3277089) (lf 7305703369191469744150) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630814725) (lf 3457381) (lf 7674737338654227218470) (lf 4630814725)) (node (lf 88859811120685952352403462) (lf 1080989262411497483) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13758980237) (lf 1080989266438127716) (lf 13758980237) (lf 13758980237)) (node (lf 1071983720075411622) (lf 9372063008604333998182) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1433735) (lf 123155772080139) (lf 7969930296323065118788) (lf 1433735)) (node (lf 11879686289) (lf 1144014371380248630) (lf 11879686289) (lf 11879686289)) (node (lf 14698586323) (lf 7896125307828606435400) (lf 14698586323) (lf 14698586323)) (node (lf 202317723713616) (lf 7305658325498614562824) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 14429905047) (lf 128654404280426) (lf 14429905047) (lf 14429905047)) (node (lf 12819308705) (lf 131952938975272) (lf 12819308705) (lf 12819308705)) (node (lf 119311441764553) (lf 8265123241897275113548) (lf 119311441764553) (lf 119311441764553)) (node (lf 140204243271870) (lf 936849886958714892) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 14966579351) (lf 1144026464867303500) (lf 14966579351) (lf 14966579351)) (node (lf 127008023044291) (lf 918834391085056054) (lf 127008023044291) (lf 127008023044291)) (node (lf 8265145767599913156766) (lf 8855446079352376918102) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3244337) (lf 118757322850326) (lf 3244337) (lf 3244337)))) (node (node (node (lf 581639) (lf 3408241) (lf 107763548586026) (lf 581639)) (node (lf 1342130966160039946) (lf 1080992560946429963) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 7449862223) (lf 8043681236124437119030) (lf 7449862223) (lf 7449862223)) (node (lf 131407411962027) (lf 6124985639985762959368) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 5436219409) (lf 11543052295) (lf 8781650087062056714310) (lf 5436219409)) (node (lf 169328146415636) (lf 963886878959517780) (lf 169328146415636) (lf 169328146415636)) (node (lf 119311307530437) (lf 8043744296414825070664) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023635) (lf 7674638242969750470664) (lf 2023635) (lf 2023635))) (node (node (lf 14564139157) (lf 918834388602028086) (lf 14564139157) (lf 14564139157)) (node (lf 15235326147) (lf 1035937872303685672) (lf 15235326147) (lf 15235326147)) (node (lf 15101272265) (lf 9150621000632472748108) (lf 15101272265) (lf 15101272265)) (node (lf 3211529) (lf 8191102047635353419796) (lf 3211529) (lf 3211529))) (node (node (lf 10805813393) (lf 1144030862041055243) (lf 10805813393) (lf 10805813393)) (node (lf 48933703852041) (lf 1026930677746794568) (lf 48933703852041) (lf 48933703852041)) (node (lf 123710025113761) (lf 9372026971011221946454) (lf 123710025113761) (lf 123710025113761)) (node (lf 3178821) (lf 7453250305681208459296) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 286739) (lf 3375445) (lf 828759099465662500) (lf 286739)) (node (lf 15235080355) (lf 1035947770123173978) (lf 15235080355) (lf 15235080355)) (node (lf 99740291179273090748661770) (lf 1035944474071318612) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15504007363) (lf 9372026973210245202010) (lf 15504007363) (lf 15504007363))) (node (node (lf 1206973497100812292) (lf 3416479) (lf 130853695766576) (lf 1206973497100812292)) (node (lf 1433647) (lf 128653330300968) (lf 1433647) (lf 1433647)) (node (lf 101553901350691461298487312) (lf 8486466144289054965814) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 62129856897103) (lf 8781343808202534502408) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 14161191059) (lf 139647037456424) (lf 14161191059) (lf 14161191059)) (node (lf 16711622839) (lf 1117012564825276506) (lf 16711622839) (lf 16711622839)) (node (lf 135804653084887) (lf 8634103157169387765832) (lf 135804653084887) (lf 135804653084887)) (node (lf 16712130743) (lf 7969885227341442498568) (lf 16712130743) (lf 16712130743))) (node (node (lf 14698111123) (lf 981894678989979720) (lf 14698111123) (lf 14698111123)) (node (lf 117111478853827) (lf 1008923970718318632) (lf 117111478853827) (lf 117111478853827)) (node (lf 69825498701915) (lf 8486511196778003169364) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211543) (lf 7969687076654419230742) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597603) (lf 3277151) (lf 118758262374436) (lf 1597603)) (node (lf 1026915284114751620) (lf 1053965465221333003) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 42336231399437) (lf 1053962171115716698) (lf 42336231399437) (lf 42336231399437)) (node (lf 61029808365607) (lf 8634112179761805312100) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 647185) (lf 136348502523915) (lf 999917876880851032) (lf 647185)) (node (lf 16040452267) (lf 139649520730238) (lf 16040452267) (lf 16040452267)) (node (lf 8855446076609906933904) (lf 8486529194683838267446) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 140203773485263) (lf 6493992579054663139336) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 954848892909928580) (lf 119858310889483) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1564847) (lf 1144042958682570858) (lf 1564847) (lf 1564847)) (node (lf 48934106603593) (lf 8486457149184428113996) (lf 48934106603593) (lf 48934106603593)) (node (lf 16711876792) (lf 7305604284502109274124) (lf 16711876792) (lf 16711876792))) (node (node (lf 6375596059) (lf 1144024264971190283) (lf 6375596059) (lf 6375596059)) (node (lf 8412670172896167501956) (lf 1144037459110920232) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 140202833862871) (lf 9150666041026793046100) (lf 140202833862871) (lf 140202833862871)) (node (lf 3162407) (lf 999900282413105174) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221568645) (lf 3408231) (lf 111061815083046) (lf 13221568645)) (node (lf 1035923583015338118) (lf 1144039658134208519) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13758931085) (lf 1080990365949755494) (lf 13758931085) (lf 13758931085)) (node (lf 1925227) (lf 9372063014101892137072) (lf 1925227) (lf 1925227))) (node (node (lf 1695919) (lf 126454307283046) (lf 8191327254005001420868) (lf 1695919)) (node (lf 1080961229026328720) (lf 981894680399265864) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14430134467) (lf 8633995070778330677320) (lf 14430134467) (lf 14430134467)) (node (lf 16175194289) (lf 8191102041038283653128) (lf 16175194289) (lf 16175194289))) (node (node (lf 12416376981) (lf 131952938975243) (lf 12416376981) (lf 12416376981)) (node (lf 12752191664) (lf 963870381587218472) (lf 12752191664) (lf 12752191664)) (node (lf 136904298930391) (lf 8855419052257054507084) (lf 136904298930391) (lf 136904298930391)) (node (lf 3195139) (lf 7969885229540465754124) (lf 3195139) (lf 3195139))) (node (node (lf 1297089471455674384) (lf 1008922873824018516) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 8486466157489772093574) (lf 1008906383632629814) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9371950412022486253726) (lf 8634103164865969160278) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3506485) (lf 7453250302382673575962) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1630343) (lf 3506545) (lf 111062083518506) (lf 1630343)) (node (lf 15772000427) (lf 1144042956669141003) (lf 15772000427) (lf 15772000427)) (node (lf 16040730831) (lf 8855337975369133785142) (lf 16040730831) (lf 16040730831)) (node (lf 1925349) (lf 7674512142180183867400) (lf 1925349) (lf 1925349))) (node (node (lf 14026940557) (lf 109960223064104) (lf 114362765934666) (lf 14026940557)) (node (lf 11437512784544503578662) (lf 1035944472997576788) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 118761551708308) (lf 8634040106774604464200) (lf 118761551708308) (lf 118761551708308)) (node (lf 1728691) (lf 891813890416492552) (lf 1728691) (lf 1728691))) (node (node (lf 14564139145) (lf 1008906381149601846) (lf 14564139145) (lf 14564139145)) (node (lf 14161633475) (lf 1144024264971190312) (lf 14161633475) (lf 14161633475)) (node (lf 1794139) (lf 9371999943915899535436) (lf 1794139) (lf 1794139)) (node (lf 3178765) (lf 936849887495585812) (lf 3178765) (lf 3178765))) (node (node (lf 15100813457) (lf 1008923970718318603) (lf 15100813457) (lf 15100813457)) (node (lf 119310502125765) (lf 1117002670294368328) (lf 119310502125765) (lf 119310502125765)) (node (lf 123709957996704) (lf 8634085152666482901082) (lf 123709957996704) (lf 123709957996704)) (node (lf 3211591) (lf 12349341728) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138821) (lf 3490133) (lf 909828290805055524) (lf 1138821)) (node (lf 1351717) (lf 1080983766396960858) (lf 1351717) (lf 1351717)) (node (lf 129207314784459) (lf 1144030865128407124) (lf 129207314784459) (lf 129207314784459)) (node (lf 195719848542276) (lf 8855464099248444571744) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 95118293082253) (lf 3441023) (lf 936856486981271620) (lf 95118293082253)) (node (lf 7449485359) (lf 100067102130230) (lf 7449485359) (lf 7449485359)) (node (lf 132506252353743) (lf 9371909859828724056118) (lf 132506252353743) (lf 132506252353743)) (node (lf 69826438324327) (lf 6493974564656153624584) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14161240211) (lf 109962706608200) (lf 14161240211) (lf 14161240211)) (node (lf 12013887643) (lf 1117015863360159840) (lf 12013887643) (lf 12013887643)) (node (lf 135804653068487) (lf 8634112164368642523208) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577781975) (lf 111059801817096) (lf 16577781975) (lf 16577781975))) (node (node (lf 88521223348365) (lf 1026930675263766600) (lf 88521223348365) (lf 88521223348365)) (node (lf 117111747322053) (lf 1117010363385823272) (lf 117111747322053) (lf 117111747322053)) (node (lf 69825498701903) (lf 9371954912317672259668) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326231) (lf 7305649325995941199894) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1409359877) (lf 3408225) (lf 96768163708966) (lf 1409359877)) (node (lf 30239321546787) (lf 1117015860944044043) (lf 30239321546787) (lf 30239321546787)) (node (lf 12248998395249496195084) (lf 1026943871886327904) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 13208400242012121219110) (lf 8855491123045232099428) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1187975) (lf 11544002571) (lf 15973417070) (lf 1187975)) (node (lf 1450033) (lf 963870386285101110) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 9371972910223507357750) (lf 6107603027) (lf 6107603027)) (node (lf 9372026984762366017742) (lf 7453223270889304653832) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10256632915856606773254) (lf 123156845821963) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 17114325175) (lf 109962706092072) (lf 17114325175) (lf 17114325175)) (node (lf 66526426882121) (lf 9371900864724097204300) (lf 66526426882121) (lf 66526426882121)) (node (lf 1720444884563640382) (lf 90169349013516) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10805829787) (lf 1008918475777507404) (lf 10805829787) (lf 10805829787)) (node (lf 56630687883331) (lf 1117019159478976552) (lf 56630687883331) (lf 56630687883331)) (node (lf 122610245099727) (lf 8412697199984778100822) (lf 122610245099727) (lf 122610245099727)) (node (lf 3457321) (lf 7674737329858134196246) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11074183301) (lf 3391851) (lf 8191327237512327004198) (lf 11074183301)) (node (lf 26940786663461) (lf 1080990363466727526) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436465223) (lf 1117021361992040554) (lf 5436465223) (lf 5436465223)) (node (lf 1630363545429098570) (lf 6493884492663606050824) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 2214731789) (lf 131951865233419) (lf 7969903275824812474438) (lf 2214731789)) (node (lf 12282388643) (lf 1053952274437324872) (lf 12282388643) (lf 12282388643)) (node (lf 1744981) (lf 7896161336625625464904) (lf 1744981) (lf 1744981)) (node (lf 974947) (lf 7305676339897124077576) (lf 974947) (lf 974947))) (node (node (lf 14563942551) (lf 136350985707640) (lf 14563942551) (lf 14563942551)) (node (lf 1597507) (lf 1116992771199516712) (lf 1597507) (lf 1597507)) (node (lf 16711885015) (lf 8634085144969901506636) (lf 16711885015) (lf 16711885015)) (node (lf 3318163) (lf 8191327223218675843084) (lf 3318163) (lf 3318163))) (node (node (lf 10805829789) (lf 1035944471588290644) (lf 10805829789) (lf 10805829789)) (node (lf 48933166964805) (lf 1080963977670688822) (lf 48933166964805) (lf 48933166964805)) (node (lf 53332689952801) (lf 8634112172065223917654) (lf 53332689952801) (lf 53332689952801)) (node (lf 3424567) (lf 8191327230915257237530) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13490069641) (lf 3473779) (lf 972878686393663536) (lf 13490069641)) (node (lf 8633859947400709554314) (lf 1144050653854679160) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14966972615) (lf 9150503894947532996662) (lf 14966972615) (lf 14966972615)) (node (lf 1974477) (lf 7010438362724686807048) (lf 1974477) (lf 1974477))) (node (node (lf 11879587985) (lf 117656804573224) (lf 8191327260602071187536) (lf 11879587985)) (node (lf 105015777091751) (lf 1144030864054665300) (lf 105015777091751) (lf 105015777091751)) (node (lf 1761367) (lf 8265123239698251857992) (lf 1761367) (lf 1761367)) (node (lf 8121147495) (lf 12349145096) (lf 8121147495) (lf 8121147495))) (node (node (lf 972878684649324680) (lf 1053942377691824182) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 55530236715075) (lf 1053954470104891432) (lf 55530236715075) (lf 55530236715075)) (node (lf 1558297154224275482) (lf 8265105231896812109908) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326221) (lf 107762072190996) (lf 3326221) (lf 3326221))) (node (node (lf 2617548835) (lf 1035945571099918422) (lf 2617548835) (lf 2617548835)) (node (lf 114912455598217) (lf 981896880496263244) (lf 114912455598217) (lf 114912455598217)) (node (lf 6913040483) (lf 8486529214475047567450) (lf 6913040483) (lf 6913040483)) (node (lf 3457353) (lf 8191246169420499304480) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1138823) (lf 3490135) (lf 12349374500) (lf 1138823)) (node (lf 6778331173) (lf 1117012562409111563) (lf 6778331173) (lf 6778331173)) (node (lf 8043708269824413548682) (lf 1035945573582946390) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 195719848296484) (lf 9150621011627589025888) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 112711552966797) (lf 10470088715) (lf 972886383511928902) (lf 112711552966797)) (node (lf 7449468967) (lf 117659288174678) (lf 7449468967) (lf 7449468967)) (node (lf 123709085556881) (lf 8634058111277509328950) (lf 123709085556881) (lf 123709085556881)) (node (lf 110621361578709332567638062) (lf 7305631303900850290696) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1243039678052057092) (lf 112161729380363) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 11946770586) (lf 1080989265364385892) (lf 11946770586) (lf 11946770586)) (node (lf 9076798002144061571270) (lf 8855491107652069310536) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2039929) (lf 8781587002582412951560) (lf 2039929) (lf 2039929))) (node (node (lf 86321998758028) (lf 1035937872303685643) (lf 86321998758028) (lf 86321998758028)) (node (lf 125908377247941) (lf 1035947767908483112) (lf 125908377247941) (lf 125908377247941)) (node (lf 69825364418639) (lf 9371972926716181774420) (lf 69825364418639) (lf 69825364418639)) (node (lf 3277083) (lf 7305658333195195957270) (lf 3277083) (lf 3277083)))) (node (node (node (lf 2483134469) (lf 3514795) (lf 999900283486847014) (lf 2483134469)) (node (lf 56628540137507) (lf 1053967664244621319) (lf 56628540137507) (lf 56628540137507)) (node (lf 114912724082885) (lf 1117015864433901664) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407143297191) (lf 9372026978707803340900) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1302667) (lf 109961632899144) (lf 8191327250706466537534) (lf 1302667)) (node (lf 1369155862660497424) (lf 1035927980323160118) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 5839151171) (lf 9371999931821271629878) (lf 5839151171) (lf 5839151171)) (node (lf 9372026984762097385646) (lf 8781388844198808289288) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 12282159251) (lf 125355869110283) (lf 12282159251) (lf 12282159251)) (node (lf 17114325175) (lf 119858310889512) (lf 17114325175) (lf 17114325175)) (node (lf 66526963769417) (lf 8634040108973627719756) (lf 66526963769417) (lf 66526963769417)) (node (lf 140204310388927) (lf 828759097855049740) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10671579287) (lf 1053954470104891399) (lf 10671579287) (lf 10671579287)) (node (lf 118210990497987) (lf 1117024657037197352) (lf 118210990497987) (lf 118210990497987)) (node (lf 140202699612319) (lf 9371927891819419615318) (lf 140202699612319) (lf 140202699612319)) (node (lf 3260715) (lf 7969930271034297679894) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1105927) (lf 3285391) (lf 8781650069469870669862) (lf 1105927)) (node (lf 1333091880732508196) (lf 1117019160754192486) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 6375989323) (lf 1144050656337707128) (lf 6375989323) (lf 6375989323)) (node (lf 13355938164155175485482) (lf 7305541231908302716936) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 3288473609) (lf 136349911965816) (lf 8781587036667273412678) (lf 3288473609)) (node (lf 417829) (lf 1026932875696308300) (lf 417829) (lf 417829)) (node (lf 1531272257522516036) (lf 8634031099575349706824) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 811059) (lf 7010555456314998652936) (lf 811059) (lf 811059))) (node (node (lf 12416458901) (lf 139649520590974) (lf 12416458901) (lf 12416458901)) (node (lf 6644359235) (lf 963880277192015912) (lf 6644359235) (lf 6644359235)) (node (lf 136903762026697) (lf 8634103159368411021388) (lf 136903762026697) (lf 136903762026697)) (node (lf 3514795) (lf 8191029990041315360788) (lf 3514795) (lf 3514795))) (node (node (lf 15100813471) (lf 1080980467862077524) (lf 15100813471) (lf 15100813471)) (node (lf 48933166964745) (lf 954873083708735560) (lf 48933166964745) (lf 48933166964745)) (node (lf 1585320401457250336) (lf 8855491115348650704982) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3277119) (lf 7305658338692754096160) (lf 3277119) (lf 3277119)))) (node (node (node (lf 221195) (lf 3408249) (lf 7969876242132420296752) (lf 221195)) (node (lf 95119232770189) (lf 109961632350248) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750412361) (lf 8412670160794827784246) (lf 53331750412361) (lf 53331750412361)) (node (lf 1679533) (lf 8191029983444245594120) (lf 1679533) (lf 1679533))) (node (node (lf 1204243) (lf 123151745089547) (lf 8781650092559614853200) (lf 1204243)) (node (lf 7010591510958326464662) (lf 1035945572509204566) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232641470535) (lf 9150566955237920948296) (lf 52232641470535) (lf 52232641470535)) (node (lf 8523800663) (lf 7674701293364533772296) (lf 8523800663) (lf 8523800663))) (node (node (lf 1270031589404983306) (lf 1144014369970962486) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 55530505183301) (lf 963886874261880872) (lf 55530505183301) (lf 55530505183301)) (node (lf 122610245001371) (lf 9150548947436481200212) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260687) (lf 108861583835156) (lf 3260687) (lf 3260687))) (node (node (lf 6644097059) (lf 1080981567373705302) (lf 6644097059) (lf 6644097059)) (node (lf 936859236700815496) (lf 1053954474534322252) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7181492323) (lf 9371972930014716657754) (lf 7181492323) (lf 7181492323)) (node (lf 3293515) (lf 8191327234213792120864) (lf 3293515) (lf 3293515)))))) (node (node (node (node (node (lf 548869) (lf 3490125) (lf 7969741127546529169444) (lf 548869)) (node (lf 15235063971) (lf 1008926169741606923) (lf 15235063971) (lf 15235063971)) (node (lf 58829979623499) (lf 981901278542774356) (lf 58829979623499) (lf 58829979623499)) (node (lf 15369789635) (lf 9150639022727563657306) (lf 15369789635) (lf 15369789635))) (node (node (lf 1400971) (lf 3539321) (lf 7969930285327948841008) (lf 1400971)) (node (lf 11879686285) (lf 123155772080168) (lf 11879686285) (lf 11879686285)) (node (lf 62128917192777) (lf 8043744286519220420662) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856929871) (lf 7453178234893030866952) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10134659219) (lf 136348502523944) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 1026940572277702746) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511405016791359471638) (lf 9150593976835685220424) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17114800375) (lf 107761266884616) (lf 17114800375) (lf 17114800375))) (node (node (lf 120407060603027) (lf 963880277192015879) (lf 120407060603027) (lf 120407060603027)) (node (lf 55531042021381) (lf 1117009263874179112) (lf 55531042021381) (lf 55531042021381)) (node (lf 120410617757850) (lf 9150566961834990714964) (lf 120410617757850) (lf 120410617757850)) (node (lf 3227925) (lf 118757188632596) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597579) (lf 3440987) (lf 111061680865316) (lf 1597579)) (node (lf 94569074278532) (lf 1035951068658057312) (lf 94569074278532) (lf 94569074278532)) (node (lf 1679437) (lf 1008926174841929818) (lf 1679437) (lf 1679437)) (node (lf 125909249589412) (lf 9150666047623862812768) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 7527046286980775231620) (lf 123154362793995) (lf 972891881070067792) (lf 7527046286980775231620)) (node (lf 16040468655) (lf 128654404452458) (lf 16040468655) (lf 16040468655)) (node (lf 8265082710607389065360) (lf 8855446061760190873654) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 140203907735759) (lf 87970057289736) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14295474325) (lf 117659287601163) (lf 14295474325) (lf 14295474325)) (node (lf 1432213954964602910) (lf 1144040759659315302) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 9076798001593970114710) (lf 9372062992111659581512) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712122584) (lf 130851011411976) (lf 16712122584) (lf 16712122584))) (node (node (lf 6375612447) (lf 1117002667811340360) (lf 6375612447) (lf 6375612447)) (node (lf 8412634141899923931268) (lf 1026943867054456872) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 140202833862875) (lf 8855491114249139077204) (lf 140202833862875) (lf 140202833862875)) (node (lf 3293473) (lf 96767089967126) (lf 3293473) (lf 3293473)))) (node (node (node (lf 9463472261) (lf 3506533) (lf 7969885243834116915238) (lf 9463472261)) (node (lf 127005875298467) (lf 1117018060974129252) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027432133) (lf 1117018063457157220) (lf 14027432133) (lf 14027432133)) (node (lf 1108012517094375590) (lf 9150666053121420951658) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1695879) (lf 125354795368455) (lf 8191291225207982391364) (lf 1695879)) (node (lf 16174686381) (lf 918844285615964232) (lf 16174686381) (lf 16174686381)) (node (lf 14295916739) (lf 8043699260418551283784) (lf 14295916739) (lf 14295916739)) (node (lf 202317723713584) (lf 7453232278088559411208) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 7896026205551422750854) (lf 128654404042763) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819243169) (lf 136350985551912) (lf 12819243169) (lf 12819243169)) (node (lf 136903762043093) (lf 8412697194487219961932) (lf 136903762043093) (lf 136903762043093)) (node (lf 140204243140798) (lf 999900281742016524) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 14966841503) (lf 963886877550231636) (lf 14966841503) (lf 14966841503)) (node (lf 7896134315035445444742) (lf 954863188104085558) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9371954918371161194654) (lf 9150593984532266614870) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3309873) (lf 130851950936086) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1122439) (lf 3441009) (lf 108863060230186) (lf 1122439)) (node (lf 1342130965958639626) (lf 1117021359509012586) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 14027448523) (lf 8265042165009354391606) (lf 14027448523) (lf 14027448523)) (node (lf 131407411765419) (lf 828743704423596040) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 9731940489) (lf 11543830568) (lf 130855172161606) (lf 9731940489)) (node (lf 1499191) (lf 981901277469032532) (lf 1499191) (lf 1499191)) (node (lf 117112149942421) (lf 8265105225299742343240) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023603) (lf 7969786148149640167432) (lf 2023603) (lf 2023603))) (node (node (lf 12416458889) (lf 954863185621057590) (lf 12416458889) (lf 12416458889)) (node (lf 13624729795) (lf 1053952271081603112) (lf 13624729795) (lf 13624729795)) (node (lf 16711950553) (lf 9371981929517390020684) (lf 16711950553) (lf 16711950553)) (node (lf 3227913) (lf 91269397528596) (lf 3227913) (lf 3227913))) (node (node (lf 123705863938193) (lf 981902375571374166) (lf 123705863938193) (lf 123705863938193)) (node (lf 12101460473106039095364) (lf 1035937877001551944) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 123709622460577) (lf 9372062999808240975958) (lf 123709622460577) (lf 123709622460577)) (node (lf 3227973) (lf 96767761055776) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548883) (lf 3391829) (lf 7453277329477995986980) (lf 548883)) (node (lf 12013887651) (lf 1035947767908483083) (lf 12013887651) (lf 12013887651)) (node (lf 99740291233317385788735498) (lf 1053958872580833364) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15504007331) (lf 9372063002007264231514) (lf 15504007331) (lf 15504007331))) (node (node (lf 9887797105876965343236) (lf 3359103) (lf 12752191550) (lf 9887797105876965343236)) (node (lf 3288719403) (lf 131951865233448) (lf 3288719403) (lf 3288719403)) (node (lf 101553901350691461298454544) (lf 8634040096878999814198) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 62129856897071) (lf 6051252706886319079432) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10403111059) (lf 139646432772107) (lf 10403111059) (lf 10403111059)) (node (lf 2039993) (lf 1144034162589548634) (lf 2039993) (lf 2039993)) (node (lf 135804250415303) (lf 8855464086054305038408) (lf 135804250415303) (lf 135804250415303)) (node (lf 17114783975) (lf 8191246156226359771144) (lf 17114783975) (lf 17114783975))) (node (node (lf 8043492070650799079562) (lf 981894679258415176) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 125907571876035) (lf 1026938369496236072) (lf 125907571876035) (lf 125907571876035)) (node (lf 53332690034719) (lf 8634085149367948017748) (lf 53332690034719) (lf 53332690034719)) (node (lf 3227927) (lf 84672461881366) (lf 3227927) (lf 3227927)))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 122056797306916) (lf 7158066364012550996100)) (node (lf 125355869642884) (lf 1080987064931844192) (lf 125355869642884) (lf 125355869642884)) (node (lf 44535388872717) (lf 1080983768879988826) (lf 44535388872717) (lf 44535388872717)) (node (lf 56631493189671) (lf 8855473108646722584676) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 647215) (lf 10470088744) (lf 14497022040) (lf 647215)) (node (lf 12819226791) (lf 900819991501799478) (lf 12819226791) (lf 12819226791)) (node (lf 8855446076609772716176) (lf 8634103147273783115830) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 140203773485231) (lf 828752500516749320) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1237015) (lf 119858311290970) (lf 1237015) (lf 1237015)) (node (lf 1564831) (lf 1117024659453182064) (lf 1564831) (lf 1564831)) (node (lf 66526426882133) (lf 8634031101774372962380) (lf 66526426882133) (lf 66526426882133)) (node (lf 2089087) (lf 7453178237092054122508) (lf 2089087) (lf 2089087))) (node (node (lf 4228112407) (lf 954875280248963148) (lf 4228112407) (lf 4228112407)) (node (lf 47833655337027) (lf 1080989262411497512) (lf 47833655337027) (lf 47833655337027)) (node (lf 123710025162911) (lf 9372026969911710318676) (lf 123710025162911) (lf 123710025162911)) (node (lf 3227943) (lf 12349259798) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000375941) (lf 3424615) (lf 7969930279830390702118) (lf 10000375941)) (node (lf 1035927981061849222) (lf 1144039658134208523) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 936861435992506508) (lf 1117019162968784998) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 61030076801099) (lf 5534653800828964536328) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 7600842271574581133446) (lf 126454307012619) (lf 118760409858116) (lf 7600842271574581133446)) (node (lf 1466419) (lf 1008916278163537992) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 8855355999663247949896) (lf 14430134419) (lf 14430134419)) (node (lf 132507191877809) (lf 91268592222216) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14563860629) (lf 136350985551879) (lf 14563860629) (lf 14563860629)) (node (lf 12752191648) (lf 1008906378532012072) (lf 12752191648) (lf 12752191648)) (node (lf 15101272279) (lf 9150566957436944203852) (lf 15101272279) (lf 15101272279)) (node (lf 3227907) (lf 108861046964236) (lf 3227907) (lf 3227907))) (node (node (lf 158336117121054) (lf 1008922871206674443) (lf 158336117121054) (lf 158336117121054)) (node (lf 8486466157489704943750) (lf 1026920782142144566) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1843297) (lf 8855464093750886432854) (lf 1843297) (lf 1843297)) (node (lf 3522869) (lf 7674611231267590848538) (lf 3522869) (lf 3522869)))) (node (node (node (lf 9740061023700435124228) (lf 3359091) (lf 130853293113386) (lf 9740061023700435124228)) (node (lf 11745452195) (lf 1117024658043895920) (lf 11745452195) (lf 11745452195)) (node (lf 13893198023) (lf 9150485880549023481910) (lf 13893198023) (lf 13893198023)) (node (lf 1925325) (lf 7969660047360073564168) (lf 1925325) (lf 1925325))) (node (node (lf 10805715081) (lf 112155286634503) (lf 8191327257303536304202) (lf 10805715081)) (node (lf 11437512784544503578646) (lf 1053958871507091540) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 972894631594852500) (lf 8855401035659521736776) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 135255098540210) (lf 936849886690279432) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 828750302433935496) (lf 1026920779659116598) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 15235375299) (lf 954875276826345512) (lf 15235375299) (lf 15235375299)) (node (lf 52232909905995) (lf 9150666036628746534988) (lf 52232909905995) (lf 52232909905995)) (node (lf 3195149) (lf 999900282278887444) (lf 3195149) (lf 3195149))) (node (node (lf 1843361) (lf 1008923973604081750) (lf 1843361) (lf 1843361)) (node (lf 110514274869385) (lf 1144024268058640456) (lf 110514274869385) (lf 110514274869385)) (node (lf 1013431976446263456) (lf 8855446081551400173658) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3227975) (lf 7969876233336327274528) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204357) (lf 3359063) (lf 936849888569327652) (lf 1204357)) (node (lf 55528088969251) (lf 1080983764853276683) (lf 55528088969251) (lf 55528088969251)) (node (lf 120410416439491) (lf 981902378054402134) (lf 120410416439491) (lf 120410416439491)) (node (lf 195719848542244) (lf 9150612004428334268512) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 112710479126669) (lf 3473791) (lf 999906881764573252) (lf 112710479126669)) (node (lf 3154468903) (lf 109962706780232) (lf 3154468903) (lf 3154468903)) (node (lf 123709085556937) (lf 8265123229802647207990) (lf 123709085556937) (lf 123709085556937)) (node (lf 69826438324303) (lf 828750301493461000) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1220629) (lf 109962706092043) (lf 1220629) (lf 1220629)) (node (lf 12752142506) (lf 1144037461124431968) (lf 12752142506) (lf 12752142506)) (node (lf 122609976533143) (lf 8855473093253559795784) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577781943) (lf 7969930263337716285448) (lf 16577781943) (lf 16577781943))) (node (node (lf 720662262378037388) (lf 1026930672914726923) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125908377215173) (lf 1144031961552699432) (lf 125908377215173) (lf 125908377215173)) (node (lf 69825498701855) (lf 8634103163766457532500) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162395) (lf 7969732112650693017622) (lf 3162395) (lf 3162395)))) (node (node (node (lf 2483101701) (lf 3440993) (lf 891813892429758502) (lf 2483101701)) (node (lf 30239724216359) (lf 1144037459715145824) (lf 30239724216359) (lf 30239724216359)) (node (lf 1495239061920104460) (lf 1035951071141085280) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 13208400238163494748198) (lf 9150639028225121796196) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1302673) (lf 100066028216374) (lf 108864402407486) (lf 1302673)) (node (lf 62125695688745) (lf 981884784794615862) (lf 62125695688745) (lf 62125695688745)) (node (lf 5704933443) (lf 9150620988537844842550) (lf 5704933443) (lf 5704933443)) (node (lf 9372026984762366017710) (lf 7674584199774221926408) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10256777031044682629126) (lf 123156846174304) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 17114325167) (lf 112161729380392) (lf 17114325167) (lf 17114325167)) (node (lf 53332287332425) (lf 8043744298613848326220) (lf 53332287332425) (lf 53332287332425)) (node (lf 1720444884563509310) (lf 7305658327697637818380) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10805829783) (lf 1026932874287022156) (lf 10805829783) (lf 10805829783)) (node (lf 98530627489893313900199942) (lf 1080992560946429992) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 140202699612375) (lf 8486484176279750525014) (lf 140202699612375) (lf 140202699612375)) (node (lf 3522857) (lf 7969885235038023893014) (lf 3522857) (lf 3522857)))) (node (node (node (lf 13221666949) (lf 3441003) (lf 118758396592166) (lf 13221666949)) (node (lf 22542605918217) (lf 1080990361923141643) (lf 22542605918217) (lf 22542605918217)) (node (lf 6376005711) (lf 1144042959756312682) (lf 6376005711) (lf 6376005711)) (node (lf 1630363545429098538) (lf 828739306377019400) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 3288473613) (lf 136349911810055) (lf 111063962566726) (lf 3288473613)) (node (lf 12282388627) (lf 1080973872201597000) (lf 12282388627) (lf 12282388627)) (node (lf 48933972369429) (lf 8265096218100487585864) (lf 48933972369429) (lf 48933972369429)) (node (lf 974931) (lf 7453250292487068925960) (lf 974931) (lf 974931))) (node (node (lf 12416376969) (lf 139649520484359) (lf 12416376969) (lf 12416376969)) (node (lf 4765294659) (lf 1144014369366392872) (lf 4765294659) (lf 4765294659)) (node (lf 123709622493385) (lf 9150593979034708475980) (lf 123709622493385) (lf 123709622493385)) (node (lf 3350935) (lf 118756651761676) (lf 3350935) (lf 3350935))) (node (node (lf 10805829789) (lf 1035944469373550603) (lf 10805829789) (lf 10805829789)) (node (lf 40136939708425) (lf 1116992774689718326) (lf 40136939708425) (lf 40136939708425)) (node (lf 53332287299617) (lf 8855473100950141190230) (lf 53332287299617) (lf 53332287299617)) (node (lf 3522871) (lf 118757591285786) (lf 3522871) (lf 3522871)))) (node (node (node (lf 900799099506311300) (lf 3506547) (lf 12349472816) (lf 900799099506311300)) (node (lf 97318390292645) (lf 1144050654123114616) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714439) (lf 9371864823832450269238) (lf 16040714439) (lf 16040714439)) (node (lf 1974445) (lf 7305586267904576503816) (lf 1974445) (lf 1974445))) (node (node (lf 14027071633) (lf 119855827861544) (lf 118761215164496) (lf 14027071633)) (node (lf 135802102669479) (lf 981902376980660310) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232775721031) (lf 8412697192288196706376) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121147479) (lf 1071957875511640072) (lf 8121147479) (lf 8121147479))) (node (node (lf 972878685320429704) (lf 1080963975187660854) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 46734412128323) (lf 1080976068271767592) (lf 46734412128323) (lf 46734412128323)) (node (lf 1558297154224209946) (lf 8412679184486756958292) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3162383) (lf 7674737328758622568468) (lf 3162383) (lf 3162383))) (node (node (lf 2885984291) (lf 1035945568885194763) (lf 2885984291) (lf 2885984291)) (node (lf 119311039013001) (lf 1008918478260535372) (lf 119311039013001) (lf 119311039013001)) (node (lf 7181475939) (lf 8634103167064992415834) (lf 7181475939) (lf 7181475939)) (node (lf 3490121) (lf 108862389141536) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1204359) (lf 3178841) (lf 104464611000356) (lf 1204359)) (node (lf 6778298373) (lf 1117012563684425818) (lf 6778298373) (lf 6778298373)) (node (lf 8634004080183119200394) (lf 1053959972092461142) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15369789637) (lf 9371981940512506298464) (lf 15369789637) (lf 15369789637))) (node (node (lf 6346382602072256233604) (lf 9060024331) (lf 999907981276201030) (lf 6346382602072256233604)) (node (lf 7449600047) (lf 119858311430234) (lf 7449600047) (lf 7449600047)) (node (lf 132506252353737) (lf 9150566945342316298294) (lf 132506252353737) (lf 132506252353737)) (node (lf 110621361578709332299202606) (lf 7453205256490795139080) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10537312403) (lf 112161729896524) (lf 10537312403) (lf 10537312403)) (node (lf 1564735) (lf 1117018062383415396) (lf 1564735) (lf 1564735)) (node (lf 8191327264458147414166) (lf 9150639012831959007304) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 206716307161176) (lf 8191327221019652587528) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 87971467526284) (lf 1053952271081603083) (lf 87971467526284) (lf 87971467526284)) (node (lf 117111747289221) (lf 1053962166686400552) (lf 117111747289221) (lf 117111747289221)) (node (lf 105785658228184424395685918) (lf 8634112170965712289876) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3178785) (lf 7969741119849947774998) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4630618117) (lf 3375461) (lf 12349390886) (lf 4630618117)) (node (lf 56628540203047) (lf 1053967664244621323) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027432139) (lf 1144037462198173792) (lf 14027432139) (lf 14027432139)) (node (lf 135805189808295) (lf 9372063007504822370404) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1433739) (lf 116558702633044) (lf 118760007204926) (lf 1433739)) (node (lf 11879702701) (lf 1053942378832674870) (lf 11879702701) (lf 11879702701)) (node (lf 6107586627) (lf 9150666024534118629430) (lf 6107586627) (lf 6107586627)) (node (lf 9372022478413690945710) (lf 6494001586253917896712) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14429642899) (lf 126455381024870) (lf 14429642899) (lf 14429642899)) (node (lf 17114325167) (lf 123156845821992) (lf 17114325167) (lf 17114325167)) (node (lf 12691792317210438565960) (lf 8855401037858544992332) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 140204310257855) (lf 96766418878476) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 12819095707) (lf 1053954470104891403) (lf 12819095707) (lf 12819095707)) (node (lf 118211393167559) (lf 1144046255204073512) (lf 118211393167559) (lf 118211393167559)) (node (lf 140202699579599) (lf 8412724221582542372950) (lf 140202699579599) (lf 140202699579599)) (node (lf 3309867) (lf 114359276273686) (lf 3309867) (lf 3309867)))) (node (node (node (lf 73735) (lf 3309935) (lf 130853024677926) (lf 73735)) (node (lf 1333088032240467976) (lf 1144040758250029158) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 7449731147) (lf 7527172402059630149686) (lf 7449731147) (lf 7449731147)) (node (lf 16040943819) (lf 8190984947447971807240) (lf 16040943819) (lf 16040943819))) (node (node (lf 5435957257) (lf 139648446816382) (lf 8191327255104513048646) (lf 5435957257)) (node (lf 417813) (lf 1053954473460580428) (lf 417813) (lf 417813)) (node (lf 1531272257522515988) (lf 8855392028460266979400) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 679987) (lf 7231916385199915925512) (lf 679987) (lf 679987))) (node (node (lf 14563942549) (lf 900819985864507399) (lf 14563942549) (lf 14563942549)) (node (lf 13356277955) (lf 981894675969933352) (lf 13356277955) (lf 13356277955)) (node (lf 14564368585) (lf 8855464088253328293964) (lf 14564368585) (lf 14564368585)) (node (lf 3547567) (lf 8191075026037589147668) (lf 3547567) (lf 3547567))) (node (node (lf 10805813393) (lf 1080980466318344203) (lf 10805813393) (lf 10805813393)) (node (lf 48933703852101) (lf 963880282963492936) (lf 48933703852101) (lf 48933703852101)) (node (lf 12986944728738332016672) (lf 9150639020528540401750) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3309887) (lf 7969741125347505913888) (lf 3309887) (lf 3309887)))) (node (node (node (lf 352267) (lf 3424633) (lf 107763951239216) (lf 352267)) (node (lf 11611234469) (lf 112160655638568) (lf 11611234469) (lf 11611234469)) (node (lf 53331750395977) (lf 8486457137089800208438) (lf 53331750395977) (lf 53331750395977)) (node (lf 1080992568731861164) (lf 82472499068936) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 1543675923) (lf 126452897726504) (lf 130855843250256) (lf 1543675923)) (node (lf 9076653869361651925158) (lf 1053959971018719318) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 47834326425623) (lf 9371927884122838220872) (lf 47834326425623) (lf 47834326425623)) (node (lf 8523800631) (lf 8191210127429340741640) (lf 8523800631) (lf 8523800631))) (node (node (lf 10404368998033136959498) (lf 918844280247222279) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 55531042054213) (lf 1008922871206674472) (lf 55531042054213) (lf 55531042054213)) (node (lf 120410684874907) (lf 9371909876321398472788) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293455) (lf 8191264177221939052564) (lf 3293455) (lf 3293455))) (node (node (lf 3422904355) (lf 1080981567642140758) (lf 3422904355) (lf 3422904355)) (node (lf 972888033719779464) (lf 1080976072298594380) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 6913024035) (lf 8855473103149164445786) (lf 6913024035) (lf 6913024035)) (node (lf 3375437) (lf 118757993938976) (lf 3375437) (lf 3375437)))))))
set_option maxRecDepth 524288 in
private def p35263 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19c03b5115810a44520c7c085031d0f2e03683ca879b01b41e643c780da0f1a928c7090e4d44c61b39130a49f012c292510d80d64432926c7a30395492e907806ea49301f4080817ca3bf03748ef45518aa21f0e38587268f731f0c3dc52098356018c17592089f0b17947c243cf80da0f3a3edc78f0fb5491e2e485cb248b132c2c352438d461d223efc82f0fbd49062c98c16a47f1db43cbc8890f2d48f607f8134a47700ac1d55239810a07049145237843a448291ac1b7019d48ce1e18522a4630ab435f522f80ce012c03b477d88ea192a058c77d016148b62a785f0a45715942f8522981f2475623580ce81234754048522783c20d4a912c2eb0ea5473e3f587628eaf017c0408757239d488e3d9884c8fdb1fb43fdc88b0ff5488604382a1019d1086044842085930b24067400780be001a8e4c0b1239204da003c071000e0eda212c0890849487e1f0848aa43b07bc1a8521b88d6173290cc0330121473e229805f06b60f6c1dc47818f0202c28ddc05f026d21c63b388088eef1ddc05847b3911a21c4370479380be095c01b806e8ed71d9c3e2400d81b60964148800c891f1754247400d80be1dac41787b30482003400291ba8ed7017c3b58793239d485e39883288fbb21743ee52158f1e1e6a8e0c011016247043a647bf905e1efa3f3c8790fcd1fce3f087f2a3ab4754058521380a209f4908c203044d1de63bc80b0a41f47840e5520d8402471a8f1c05523c5482e02f80d3011a01c43b38770a413040c09a52078976162c2ba52058b163862434c06b10d1480e25a84dc84c701fc131520180be036c0d181cb026a1e3c3d151ff90161f843ba51fd8de616348d051fb83c206628fcc1ef0be147de151824a8f6b21ac3da51f582920d3a434c2a310d112be25785daa3e71bcc39051f1912620964468824a3df176c257872290ff220443f477f8efe02c28f6c81d107a2262407c88d101d47ae0f48350a3d31bf42c98736813f03a404f488f9122223c8ca51e788da033a8f2c4790b91478e10082268f5f21e43d751e18f461d9e43c8766a3bf018c12c91de8277018405891c90275477e01a806e8edf222c3b751dda22e20fa8edc617236b1b848da883ea3b3222c3dc51d783d20d4a8e8c06323a147563bb88890ed9474e023804903391d5e3f980b10eae1e023bdc77b01611fbe43c87eea3a307e412151cf80de000c09a47c78f8e02c23e1c88b0f8547360448467019d472e8e480b08ea71d4c058478f90f21e3a8e4c78f10f21dea3a9c7530ef91f1e3bf82bd0eab1d543e3409f8106065404f478b91121e2a8e3c2af00d60bd4125479d90ba1e728dbc3eb074d1e463f5879e8ea71d4c3c881348f5b46dc3d651c5835204d28e1c8890f591e6644587988fd722243f551c191161de28dfc79f039946f607091b3839602c48d9879e8f631e4442e87b0a37704d403791b98f1646de44487628f0b222c3c251b5912221ba897c089225d2156449822f911a2152114c229003208ba3e0c2bb01621f048d9c8890eed027e027809ea36301ac15788698402092a3adc75b10d146be37987610e6946b600d802d044d0fd602683f4a3570c7c39a51a981e20b3288cc6f32231469e2948722a34b1a943a251a38e320c240a282d50601468629e8487229d1f5e1ca84ea8ebf1d7c3eb519f8a8e1caa106c20b041a1bba8cec55d0e4d466e26f875d902a1c8c3ae88848ec31d844475199828a0c0a8cbc6f50e3d46563798736a32721f43e4c88d0f911d863b0887b0e45464638083b30a05463e386830b0e5546363798722a31744cc01751899022137a8c3c6ff0e6d1f4644887d0a30b1764407888d1069460e0ef9181824e06628bfc4bb0ae945f6261854922f7049c2765179896a137a8bbc70b0aaa1c9a439c8730dc120464408810a2eb1c1c3a251738b62457a8b8c3430da545be40688239122208a8b6c823112221ea8b5c1e90be11d663ac87d505dd45a62ba91678dc2209c4408872a2cb140c40688179122205a8b1c31906360b6413a516186a2457e16582c3019d4576014802b0c21456e04b81e70335456610882ad04e9455e0f28097033545561548274898312d4260838900221f94444874aa2a71ccc3629151911e2244431514f8e3e1764257c87f110220da252c4a5017612ba8a6c52d229712cc26e5149802e00ac1d25147840a080c18e514586320c740438203055609d28a1c33106314506044846f06ce10923ecc8890fb144fe1ec8f10a26f44a489b8522a27b01b41e48715078d44ee3f8913990ba1e4289bc1bb22521c442e451358182031c0175133840a081c377513180da11bc1e3512f88e21092896c479019d44ae37186e90a413e1623591289ebb3e147ae84fb1ef544a60dd85c4a24f16342ee452580ce03c403b451f8a4a1b9428f51258a42147c38a85c788d201b41f5835f0791170e2e380cb0b850fd603380f307ea01da1f9c46907e60f1a891c4070cb144863908617223f21f4420c88d108144762038578a237124c25080cea2331c8439a887b222f22444475115822a063a889c6e90dca191c32082b1049537168898d910a5e3712889c5330a7235ea888c6f90e45443e26384c9005d443610482a904a5442e2c584bb0ae54416298847f220944268848c630a7a3222884c5330a6a319a883c481090e355a882c3b307cd) (ReplayFast.packedGroup 6 0x4ba450792e500f2233a974c07d01024aa425a9189a312209a454c8a9137619bc97440798baa072429c843f14c21bcc0c4819b009e01e439148a989060e0452b8673147501e608b843f14c21bcc4548079010201fc43e887b101e08bc88b84df0e6e12c436d831f0b0e0c6408582d9005e106c974c65b14a54b9629c85db087e29842c989f70b1a4b9450752e790fa1c8a972c4cb0b124b8e46792e18312160a966c835106e203c43f84df0dae1c8a963c12b09e14aee3048607005d4a962628580887f10fc41488591e770b249668a3a859319ec4a042c185820b2232fc579141d079e35480ce83b3079c0ec80ce887f4b3c52b92bb1452020403d807f25c2283c2d392c7137610fc2c285810dca1d1c3a182b30d02197c52986b90cb211b442d85e9100e10dc24085651339197e0df82b3257628a44548079010201ec03f86ad019e198479d80ed254a17b221fd2c7137610fc4eb92bb1452169c97192e50cbe1d0a972c08100f61bc4388870713ee296c297872310fa200421c83810cda28ea971c08100fe294c8d3868108e6196435c8857056621fc3a386f10e221c1c4fb8a5b0a5e1c8a8d3c3310e9110fe95d8a290b4e295c262858125c61bc43838a5b0e4221f440092e513764aec51485a7082a294c973885710fe10fc8d385e8a5cf4b2433c8a3aa5cb020403d843708f612042f4855713394b8e95d8a290b4e13142c087470e860acc239865f0d714b8695d8a2900fa020495485770af2275c2c484b1097627dc38885430a3a17a42e384eaa5bf0b1c1a852dd8b124b6e1988746a5b305940cc52d784da0c5a96ac80510514aee95d92d394ae4b3e33b8940a583080c13a52bba5764b0496752d18cde19e452992c914754afe040807b257d4b3e040807f259a28ec3368a530cb21a0495852cda592294c965c67112814b26040807f25554b06040807b10b6201c96092c78cfa2502962c71f258721fc42b52bb8e2227dc3838a5b0de21b9c03e91432576283c0c488cea58326ec95fc483086d4af60e48350a57714cc95b52b98e7e0c6295bd207256b209c959c87f0e454ac61988744a55f11ac25180cea55b020403f86730cd628ec52992ab8bee196a954c4b50af14a9e040845f0eed4a9604180e9019d4a8e00b8226a5430d7c1f683c6a447488c31a529f8396496c046529d80aa08aa7d8c1a9035a06ac7d8529b837603dc8ea52998076018406a808d10d64a5e3c5876ca39f1dfc3ef8324a0fb00e41eb83b9239e01c283dd07d21060f8c83d507d87ae0f7483e5295854e1b3c23686b8a52702142d885a7019e007c0c752918b6a132c2c0528f8af64452946c7110e894a2e2b285eea5130a94943c67505994a16046925b03994a0e0d782eb02694a061af851724a949fe166927d819a12a21b5c6110ddd0da61b583690ddd49ee23483c8a4f3130c2754881850e220293bc84324eb209c2b952738d4e1d0a938c2a70e891eb60fa87930f5a0902937c475079d49b638885ad0e8d49ae3c591bea46b01a491a526985a60c72933c32f019d499615281c7245144b60e3912ca4c71e9400852618a8a130c3eb525f820e051a92ec1cd011e496e3b787a0a25b0acc89652598f0e1dc292bd1e10399495623a83c6a4a710bc047523d874e00b4115521f88d20f1a3d8c5d7039909163d88244a43304dc905d139002146ee23484a6a27f00b41d3489189b60472446d147044d222e09b921502fd22261af83ce80bf1d9c02f48818896028a43cc7110e8521de40e86e08f2f1db43cb817c8343068401a924a86cb03b422480a286c70d941b186ee889b0144144844d01451f7638885ad0e851ef641d85d8860b12d41bd84dc85fb0bf4373830489831ef43ee8324812301ec04844bf897e13023abc45b0ead21d606f921e891f115c247487380f6482a435c1a3247921860d191ba801b068c006485f80f6486242ec055044d01ce1f2913e80bf017c039406f80be01ba038c05f00e105f603e817c8483018c120426780fe099a0bfc07d02fd0ee603283b8811b01ec046440d810210321dbc065076d0eee03283ba848b018c122424380c6090a09bc061026d04e60308138826b018409a440b8102102a047c07b011d213e2418430881f0204207426580fe0992421c88110e520f6440884e9037220440d47d591021f52410c8811085200644688008e9f21e43a747f990f220823c3c8790f0d1dde44487768e9722243a547e391121fe23e7c7e30f9d1ede3f187b6907720f441d482b907a20aa40ec83d1039205641e8814900f20f440347f7907a1fda42cc86b10b121464358850900b21ac40247f590d61fd2422c86b10891d46448875090a72244429484b9122212a3f0c7e110c120c63f0883090171f8440547e98fc21fa2417c82f10bd1eae41787aa905b217441647a590ba1e923a6c88b0e991b8643b86e090df21d4370475190de1b82008c75100211d3e3a780108e9b1d34008474b8e960042925c0db00be492a8e2c10300c24712924c1a1249147de03591f6a33b1c248ce519f8e16467a8acc08722b14556043915487e701b41f9441d81121072053c083014d028e04180a2849701ac125441f8112107a211c0890845094e0358252849f01ac127424d80d60932128c06b04a109d60438274879301b41e4414780d2051a050c0830141029604180a480ef)) (q (ReplayFast.packedGroup 6 0x27fc4fe8317063209840bd93df1a7e44749f1d12327c3216441453dfa7be19f413a53df819e00a4123818f060e0bfc0ec8097029a067a9eec309069d4f6e034806727b307bc0b853d790fa210430a53d58e1e1d0a9e9c4c327a31c6437753cf898e0e9a9e6c55d0fad4f2e36e82e4a7930dfc9e3c5f70c294f1638993c3866a1d1a9e0c37d0c29464e9e088450c2e1b5436e872123260b929e0c7cb11060b9436c8720a77b16349de86db0dae4efe32a88550e654ef62c69309275d4eee10e82e50f961f3442288150c2e1b6c26f53b986fe4ba29dbc6db09b2186a9dac19b0332013c05153b38bea185421893b1900e211a9d7c58d0ae54eb62fb883f10a619521cdc6830bfa19521c7c38f073600ba91dc01724754eae02980a6a7530d349d3c2b50d8d4e964108866a74708e481f53a18ac21caa9cfc083010a07840cb539d872e0ffa9cdc8170a094e660f7834ea34b1c3c8d2539789021b129cac089010a16129c9c7090e514e4626185ad0e2214829c7c1ef06a54e3624b85f0a717445c39a538987024e1e3709385902a13729c1c6810e894e062ab84eaa6ff1be4890537d8e2a48ca9bdc54325e14de62fb8616a6ef022404285a70b094dd62038572a6e7151c3e1536f811202149b75371880e196a9b7c4c50b0d4db62c48574a6d700549b4c0250455221e44387208eb31d6444a48878ebe221a9b3d24f06a54d962d685eaa6c716342ba536181120214922535f83c20d3a9aec083010a078c0cd535b908622529acc2b50d914d5e05f80b30599155638585550e554d56154820904994d4e02980a296df2e045b7837d16b5083e10782110ddd4d46377821106391fb603f828f0efd103e22d835b07761fb4207534f81f212aa9a6c06303ea1d2a9a5c08108ba1dda728c0d701c2394278cc5d30bae3c62866c04f26913fc686685d10bae3fc2866d0cd0baa3fba9a4c0eb04f2028a9a3c6fb0e694d160dc80cea68703d49a0c1bb019d4cfe23b83cca67b0a8413a866b05994cee7a4803b1ee1223e447887aa67317dc8905337896a15d299ac61d2667447c390532580d24c92998c4cb25c14cbe2fb861a936f4cbc4c0837f136d4cbe1c0837b13294cb6363932b8eb6220a994d1f10ae94c9e334866f08394c96036851ea64706a4081817c9123010c4485321810e0aac067531f84b23ce298ec2af04954c6e22580a30cee12aa8e4c061239148560d4817d242a04da98cc60d262f1c5c3775315817602e43a086ba8f730a3c15d87b904c54c4e0de810f028d4c0e23a83cca39711bc98141398346472c09c5311a59a1762987c657261b0c7c985c261062d4c264158899105221643428655260f1b5439952cf850e03ac05151db86561a5e16983168b37166c34b87329e7702740cf4a5394a60d4a530c4290bb1296e1878a3a94af0c3c2b0872c886707bc2194a53a4ca17c251dc5670e5928a621f852b0b2627dc18f880f069e20d40e485da941f17d430b49f7896614ac26f49d78c6a212c41f443f896610fa4ddc5f523b52676295859323d2176c32fc83b113110fe29591e909be204444a43ad8ace17aa164c6850e6901e603c885b1e7501e603c83ad0592283c03e808100f6201c41592a913ae197c3eb84eb13760dc421c40798592283c03c8a5b087e159c514443f887e2984294807914b601f4040858d1152209c4128811103620d42ec85610ad215544eb899d13ee12d48a686fd07a6140a4a0c4c50fad0b264a082c9147525069678a57087e2984040807f128219c433e8a531376233c42d880700f2296c040807b257e10dc21c8a2909020dc41c0899d13ae158c982c4c509d54c0e1b383c8a5df13ac3728726875b0eb44a044338be217ac1a99265069d0eb61d6867b14750eb64ce808100f619f433b86711376295c529837d090210ca1d1c3a300360eb2219c43325de4b2297ac0ed01454b462c685daa55b1314276407980f221f497a4079845e4ab452b8079145208bc40092bf25a226ea974c80f108210d630a86db09b901e69748a3b14ae200403c808100f64c0c4dd843513ae0e0421c4435904a2004040807b0cbe13c427683710aae10d4240899ca60708bc9685301901e137297fc4c509e14ba697a887d045e10fc530808100fe19cc33692e914ad4bf60a287190a4d4bee38c8300a5f3130c27752f7872e13ca97ac43f23e62982979c49f0be14bc626184eca5a71c640a2830080f301e496952cb84da0c7203cc079145210fc53086f3010201fc9658a530d0a233c42b8859045e21fc44b88650e661624362871f08f614a42f452ed8a5e466a974ca53119f1a1432c441583d20d3a03cc8cf13ae14e408b92cd022e01e446789d70a724bb49748a0f010201ec03f85d90b124bc443e8801101e08bc26f86db086e196c4dd8a53082a1602978c43f14c2233c4eb853923194bbe42987fea5db4ba4507843f14c212c426584df13ee4bae407859325cb20d42ec48cf824e233a971c719028a1524290407980f2275c971853313ee45f446752e3887e2984379807d01021c7c43e887b110a209488b883b25c615dc39b85db141e0c7c0e488cf0312066c18d828112814b8e03c89d7104a197c21f8a610b1216349718a0e915316342bb465f80fa020425884c50cbd01e608b808100fe14e403c8835101e08bc26f84e30db622a203cc1170a72) (ReplayFast.packedGroup 6 0x11f47a783d100da1a742f181650ab612248489094a387059484f469d87a2156c2448165212d12260118013262111f62449425146611f48e185290d3a289c1d986f513d61c7c43e880f249a0f5c294854927f949368e1924d1e9d4ff627189cc8d3b470c7a7869d249b019c0b28ef48d3b50941e8806d0046004c0b287e109d215ac34e83a88f2705943c951c3a3861224a128a3300ce273429d8f210912509451989cd0a7611f41e8802300264934988c3a90cf20e92926c3d7219d217e036806702ca3bb223ec489284a28cc7a791c3139a14ec42f816508f9470e2448f4f024e230a89cd0db07ca43827a7c64907a250bc1ed83dd1f0e3e0c7c485e328053c4e12c88fa9e13156c1d24f018e16153439341fb83fa07ec3a84efb8e3e1d4443d49c19cde0f6473644898b9e12244e0942e8fe31fc43f791390ef6002409b49c18b9e270276ac239120d2706a1289c10912019c77a8165091239760338f2094c71ba4371852294ab4ff47674a1582ca3bba4eed1c30485270629e853713c222ae09388d889130ba424483d100da500c86d448987ba0f4424488ab02ca0ba4a0190f691570ba41e894031f0519260368f7c8c8b1924371864489133dc4244815f05d20f444559403214d22ae03682e907a20f74a01909a911742bc1ee90a0891301a4033817709120f44a12806d0ad613a43f0d09907ae42823c9d09b0d3f0f5c84a44898a520ba42a490a907a2031c05a84ad091201ac81f82590da241da244c2e9284a241c98888f288fb01b485042e980da277485089dd00da01a417487931f710ba64ee847d00da3df434f83d1284a12244ee82e9111615ac26a816b00da03fc3c98ff503461f82451c581031d1f8601a811d0f0e49323c9c2e90d3e0f44a12848708fe277423e888b0ad60f841f280c70186171426284f10fc20e743c947e18046004c3f083a691170f9442fc06d21c11f8633c867313811e4e33a8a6314de290c2fb93d70e491a7e17489dd08fe122423e84f507ca01b40358069002600848258fbb21c23df40b580ff1fee21843c691390ede1da43c991df204a4214113828310be3d3a34ec715247d12f6379873288fb0ba41f289dd08f904e6175829b027111f6036816521c10ba64ee942500da019c17485290a7a14dc2eb85311402278474e815d25e10ba6243847f13ba019c0368f0f114601ac76280691cee11f424483d1284a031c061805d00463c340b2816b1cd63a7407f81a3111613d42b585c50b9615b4262872f09e222ac3a9877b0ef21e0417482eb0ff61f8477d87411e261a7434f864d0bfa08f443b84bd0e9e102c01d8f091cba110c20f48ab80d601b40338ec5053a0a6c78987411df5222e033806d00d239dc0d180ff00d63b1406380c323920a7414b829b1e263b5477d87410b9215b4189888b1d09228e451867511552776a128487287a29bc1ec872510fa203c1ed847d0912019c8718ef51e4250b40b28e7101fe2774033806b07b63b3ca1683d91e4222ac06380c300da15240b589fd0b9650ac1d981a314aa50e4387864905363c024eec06707b20f6c79083d308fa11fc24383d1284a15ac4ee84f509ba50dc25a8a14a87b0f4c1ed83d100ce50ec7834f018e823c02a1dc023002619d433983a6a86f0f6c03383d91e420594738942d21c650dc0b5942aa86f068c2b680ff111604dc745878d0afa1feca1b8f14a7f31c3c9fc54398e5e019c0358ecf00ba1d4c3c082eb0fc23c0434f87411e4d50d60638023286950de1ad840aa4b3023c92c811ca86b19d4335841ea8674244776543180ce3bd2a17c0671ce150b603480671cfd50ae0338ea694c719d43378a62a8531c1c3945427a7f61712a12c30f0e52501485854238bea1852a10c2c706a5507e4b0823911d942461ed83e121215076386830b0e51438e036806721c60f6c791541b8cf608aaa0cc709247d504e1689412a0fb0d5c83e4ea9843a3aa2a0bd4170a5614dc4c45417932214b44f554158a6214dc47a941111e5501e06380c300da01a42e594070b91504e2fa8a0f0e0646d2a08c06d00d2130c2915405818e030c3859404a81f25b4513823911f550363838726a81701b403480671e3e39f427d8f0ea81327d44b4823911e9501e2658522a80b1c1c2e55403818e02d42568675094d3bfe03480671cfa0bac77f54018f7a1cda9ffc7330f7b1ef444c53fd84aa3ba2116c013004219e433e822ca7f706240cc53f980da01ac35286489fcf3f9c75353f786620d429fac5c50e8d4fce10e893aa7e301ac034833d05a60c1a9f7c06b00ce3c6c82882572051403612c8257201948fe036806b23231814323507180da019c776825920e121de3808877232115c600c824a800f1da43f883db000d06b6169831882ff03640d6857124a648fc0bf53ed86ae0f541db480995f614cc588405f80be20229f5c01b0046009c016910f09dd4fa689a83c8a7cf182c3344fe79fce09647f1417f820205fa417c7130e891ff6106824a8d37103434d882f0ff9485e0d9829f242d4f9602b83a7075613a4200488b8352040c44553df81ce01da4ffc9ff27870cc493653918a864dec9b28149272127fe37b86f90de232444ff8db90b4e4f0a4ffc6f70df2324419e89fe9a7f07642f649ff8dee1b5c37886f90dea375c64887470e8a16cc2d886810d661aac1698ddd0ada))) (q (q (ReplayFast.packedGroup 6 0x41dc0348faf01fe00d4037805d0102116c1ad82330f1a4a0c84783471fda21ac0d18f37046e1dea119c0691f5e01ac81f805d0e9a08d41198753034606bc7f68347211d1fce1b983db027200d41e880c7016a01b43b2876f0fc2222c8548f6d0bce129c2138449011e3d22324c1b10a0204da1b9c06d21420dcc0368349210a0dcc09c86490fe51da601180131e260e92324cf4d01fe01b4035904b23be1d8c3c59283068a42da2c8d0c107c2436a1b9c37300da3fda1b9c06d00d20dcc3b4859103463eea2c8c7f30272036c01a83d100da01ac0348f77208a3ed484080ff23be096414887631cce1e2c2e788610c92436444f85909eef1fcc09c80db00da01ac17481cd0f461d9c7bb91df20953dde03690849e27135408e47699eda0d0c3b442e98b9e0ba23b4c7f31e2604e47a680ff00da480417590b68b23068c07f80db006a01743b187650ed21e2c3bb87850f4a218408e81cd09ea13542e78591284a15aa7b9c2e911853db609c81171ed701a4033816e86e70dcc0d18f4d80d201b47dd437387a20dcca014f378f1e03fc43582350e9d3c4e036806b2095227614a92a686e73c4c2cf87f3027200d43d0876f08f6045c036806b00d2019c02e819f113a05c4294855b0a9e159c45f88c111b212cc37b871f110621ec3fa881707ce141c1bd837301fe3acc3a681fb1e6d3c4e2e787f31e1b036c0e6459f87a2167a174c5d505d13c2e03f81f90e993bb601d8eb381aa023a750d325140139c64e6853d13c1285601d811c82ff010c0bf48318076035492c47f380ce01b4788464989f214c429a9425146504e609c86490fe6019c73847f38c9250c23c0c06d00ce3c4478383d31e35167e06380b50896285425442978392019c02e82970f02394406a8e54852f0a4414b43bb88c2069c2e780c7018a019c3f988310776167c31486310e5e1af479349af87a2031c05a84a90ce60f444d74e7182ca39c274ed32b0d890a5e14b8ed2801b0bac0064e67a4ae01ba324cea11cce3a743244e679cce01b43f04ea391061c92750c3d71cce04e403687e102ca3dd2733ce670272059475083d11dc23e0a750cea100ce0f6c7384ea18c92399c74ec165027139de03680690dd21b8c2934e679cce39be1e88ee09ccf04e403680671cd213a47338f6b07b63db2734c3d109111e563ca88310b3d397637686e70a4d270637b8722845b007c009812c827308b42c481391cba3acc4e08e691cde39dc2f4815d1d4539de7378589264a019c1ec84f70bd227ac0ae8ea09cdf01b40338589264a01a47858f0d1cee174427c85e913d539a6734806d227139a62c4932500d601a41ee83db209e3ef477690869cbb01a472e8e6907ba3f1411681391cba39a41ee8e6f0b124c94776908a9cdf01ac82b4e6980da01ac825806d00d23eec09c8e5d07a201b47348ee120f539a672e8259045a04e474e8f130b124c94734806d1cde3de2789c589264a3c4c03580691e9a422c82b8eed1f893d362c493251e260f4406380b5094e01b4035806900ba420c7db90471e2e03740d88259052210f422490d51e9a4d2c019876300dd3c4e03683dd1e2627ac2e98f7d02ba3fda789c3dd00da01ac03484f90a623e947898f9c9d3b39740368139045a1624992806b00d23a7484e8fab207641d4776c50104b223d274ec06d045a1624992806b00d20f747d4903720e239a627c88f49cbb019c77a8e69045a16249928f731cba0574776806d00d2019c74e4f73845a39a42c48e6f82ba17aa735d32b23e539a61e8806d00ce39a209cc3d100da019c09c89c11ee639a67358e6f07aa3b847344f73827227041e8864907ae0f747708f72938301b44e08f811ef20f947bb4f8187ba0f6c7c049c180da019c4e08e6a9d43174c7504e9d9cee3a7427c85d313d53bb603384f713d6174c753413987a201b403381391d663fe47768ef107aa3b847754ff980da222a759c06d1d663fe41ee83db214d3fe684e83e5213504e609c822c9e33019c23e8e5d07b23c6a78bd0c107c6438234ec3d707ba433a09cc58902ba17ac09c447d87ba11f209cc3d12806019c1a18f1902723a8c1ec869c9d471624992806900ce3a8c78b8e7b0baa3d3e28089ea827311842c4932500d601a402e83db07ba3fe48278fbd2172036c28088a502713c661e8940300da44e42c4932500da01a40338e9d1e1a3c6473b84f913d51a761ee8f1a88fb0f6c87b422d845a4fc47a7847d0d3a470c1ee83d707a23b8486751c387ba0f6c8e190a6a7e33d3c23e869d045a01b49f893fd07ca470c84d53fd80da470c84e53f18d3a01b49f890e0a3a30a5c8e853f1845a0f8c1e8806d21823b8606380b5088e3b823d6c2570f5908b634e847d1e9e08b48e18eb2a49b223c8f951c382ba17c2759c06d00ce3bb477883d91ddd08b634e822d1cba3acc1e880b5018e3b86a1d84a89d6701b403389b7936e3c4250ac0130cee4bd2116c47d0d3a111c0338f21045a126c50a806700da3acc0358ec5018a02d433e82cd1dc209544734a1580ce26de1ea8f0690bf1aac3a2469d88fa3d3c033869d10be178c0b28ef290bf3d3c23e869d10be0f4403389b707a605942ad84891dd526de34e8067142a3d3a4d7c9b7135e0df44e9485f8d3a217c7a747938e264fc234ec47d1e9e1a741eb83e106e201b43c985e323851e4e03687928d3b) (ReplayFast.packedGroup 6 0x23e44658a0b118a15e419884bb0e8e1c444f648cb9196289474ac1e90bd923161c08a0b118a281c4e78e9383121ad2505c5ed0bd214a44c281e90e4a236a47cc07d010216242bb8a0b1cd223f42d388f89d1f01f4040807f0db617f42fb80790e1e0cc43a287470d02196442d880710564afc2bc8a0b9416289217ac7290e4e190c32082af05ea11d428592a10c4e08041254e7192b619ec5274993930a28944c983810aba273a4c2c5630ab2265c1c08984937326e433d8679123926e673889b90cfa24f2505c5a7141539c673886710cfa26fc96485f710ae208473488f09ce324743378947259217dc42b88211cd223a2737c2d305fd39a610e86169ccf17a42f581492249397e2a284ea9cb7201c4364e558daa196a728c70f256120be19a882e9a37154c28f4d15854609424ebc029002e08aa179c2f3049d27363758646936b1b2c9958724935f1bb418145df8392177a44fd1b900e1222e07680a490c311cc15686670d71202e23c81c70e8217223f9c05502591fb685290b50ca241823f0c381265d16461ed85908f571ea468d86831a411ea634586851a291e0638b86050c8111f618e8277228901ce23e8f1b00e63c8223ec47d22711d361c0837f16b11ade54c8aa307022a6a35ac4c50b050d8e37783630b3f183c01741398de604e2244c35f243d113610491548893064488a43b188e215f42e4437394f2087455142e98d6a033435b42978bea283c34589d6847b01f408181a9238108ee37a85f527ae1c82119c233139a14cc4e342338a7214bc4f540ad815a0dcc1e8823304760f5c0348ee11f6508ee056942c846702b4a168373015a01a41ed8fbe844312d498041398ec21cca056c3d1015a112409c855b091104e622480ad02721524734413982721124119816b044250aa09cc373044202b411d80c701860ba44f583b30a02289c09c8481145e438c9fc85ca82730dcc09c8221015a08ec17488a701fe017414b87ed04790a5e09c83730466112411080ad04760ba44da80e3034611540b581171ee6073479d87a9075e202c360848c847b038c0d187ab03a108ee1e88ee100ce3c6a057c57d031d02b61108449046605ac09c80ff06e60f4406380b500d6019c02e844d0f021f8411e942b03460a5c2538427088202b47618edf1cb60a440708eed0ede0ec2056c3d1018e02d42538441084e068c07f806700ba0d5c021823b015e02b41d8876f1d66398211dc0c7016a129c22080671cc2031c05a84a7084e01ac033805d04763b3a14bc16b0fc250ac07f85cf0bc6156c14b8357008626bc0d18067084e11042cf80ad08c2497472f459f80d6019c02e859f1d7e08ec72a459f834603fc035806701c2497472987f31cbd0a5e0d1806b00ce3b0c76f8f05052203842808461239108f61b9844904421e043f0844d046605ac09c80ff00d6019c02e82970b3e116c1ad823d1d863a6c76f8ef90522068c0709224847b03fc035806700ba010c11e8e911d2a3a6414881af25060bac3a9878d1ca21d3478581f51d26484c747423d808603fc035806700ba068c11e8edd1d7e4a0c175829b0f1a1d4c3a68f0b01aa07d47698e5524263ab211ec04307a201ac0338ecf01c2068c07f80c7018602d402e82910ef61d4c1dd8f370e9e08f427a85011dfe178c2e584ad234a23fa2cfc0671e290a5e1b9844904421e043f0844d046605ac09c80ff00d6019c02e82971d3e3b1c7818ee303460d5c02180e105220ec43cc8f0b1dae0c4c9918e868777068c07091c8852f0dcc119844904421e04226813907a2167ca0187e102d6019c2f1855b052e068c0d88ea4852f0314033802110c2109c33e849b0cde09d4753806b00ce3b3c1ad845b00ce017411d82971cbe14041dd486180ce26bc78347f383621404070829123911fb603580671dd20a4476747e18b3e01ec0338e6087631e341d887788f0308843c047bf84c61efc3f647ab8f461e7c3c7877707630ec409b444d844211343c0478980761d9606a929e889b1b441e880c7016a12a433e83af818a02d41664221875e08841b983d7089208cc0b58e6f1fe50ebe110837307ae04e422483d1280603fc2f185cf0346036c770926b0c924342110c37307b604e4224823302d601ac3c487ab20a2113406d83db07ae00d407f83d100ba43249f7902900de07d43b1876504421e2c221886121da0ebc040874c889b0f5c1ed80b5089a43223d5c3db1ea60f6c035905100f6036c01a805d0f5601bc3f0878d0ede02323f0c1a301b600d407f886b10c208dc11a83af076247023d5c1a301b6483a3c4c3db1ff51da61eb90c888930dcc78c8e6f08921a741b9444986e63c6409c844906e613ec119811727b60f4406380b500d6019c0098021094e1da4a0b89eb138e14f42768a0109e61b941869251073a08aca0a94091d5227c23b4c06d00d2147c9788589284a39c429b853b1465112609c811700d2019c0b883731e320dcc1e8940300ce17949928f1f0a02078c460423380ce08cc77a423b807601ec07f81a31d6603543b8876d0f1e1d3c3bb823b026908ce1b983d1018e02d403683db0466034c06d87e1111642a47a48fed0892179c25342218046004c1d387690c261e243d5822084670dcc1ed90a900da1f841e880c7016a01b40118013111608cc852843d1e12129a119c3730fe604e4035903f23be)) (q (ReplayFast.packedGroup 6 0x4a12003c0df000d244e1be93b291fb0704949475781be1d5a2c8c47b0b2123a60808a148d3b1a7478b48d58d0a4ef21d6c1e30759232e06c92529103040c90a487380760232435c03310e50bce10582f2876307041d840af838202ba41cc30f274119960768880891f01844354435808e4f7a04fc1c1251d01fe332915880f319dc335867500be01e405d80a50146264c00d842280f319dc335867500be108420f89930036029a02fc8e10152028a000c09f000219ac338894c8003000402f807b01023d4202fc09f1196017c03c894c80fb108420f84c506c213c203cc673013e232c02f80011372109c03d807f091e10d403e807b089a20e4066847308de09d40168211084606242c18f291e623cb437280789073108420f836d25c1123e04f88cb00be22d221ac22911d23cca054c019003609d4066841e80bf10d44dc8427010201ec33d8677148a4b2442d8807087210dc1c0837d08f6277c4d189ad146220e448988d48003027c46588fd133e25344fd80ed01d217b407380eb0172267c4dc84270ce600044f98839126a24b41a883310b1a256a000c0a90002020403f93ab014e0064028827520d6402c8318ed720d23f9449383e100be123a4fdc435133e25344dc84270146013c052935300fa0204339893d13e64b24496885b105615e495484b109e224924f9c1890b09267e040807f050241b247ec09f119626e421388fd0176108420f801b133e23844c980a6933f19dc04a88d491fb26e421388fd014a028c00c801b0846107c0668275132706242c189858dda0c72474c8e9124f087449e48fd886a26e4213808100f619ec33b8a452592216c4038439086e0dc41c0837d08f6277c4d188fd135a0284518883912273a4c50b84210b1a11cc8d38a7291fb006c02792ff0845238605c80bb04ea00b420f48cb813e162441c48b988f20ab4067486d90da3ad412c900e90db095412b8ee280f318c43258078907310d441c88d50cee22d241cc9b900fa020403d8839129a19cc49e92c910b6201c41584390aee0dc41c0892d0cb2249241cc9b900fa020403d867b0cee2914964885b100e20ac21c857706e20e0450b89df0cb31314224c12709e110d65328677128d027e4dc807d010201fc32c886d0b12027c2248577142610d43ff8805222e20e44c989470312232c45c84830bba07240cd8281012a02647e68fcf08e24c6a465c5890b4e168c0f48a6d13f6066c37e82870e6e231618f91ea8f87120c2ec44358cb202044dc807b0869112632c89b9010201ec4148805086b4afc21b88b908f623142f881e91325027e43686710b12196403e80811326027c3ff8805222e208c41c8577125a062421a8925098a161c33191db0636244c18f8331230e256a21ac65911fa26e42138435089222e424185d90a5614e449387c312a511260f485f1033603b49da409f8cb223f433889b9010201ec21c809f0702249204fc08100f626e421b847b08720dc432c92bf117219c403e807f119617c427984eb0376027c26284491e5e198c79548c58cb226e4465898513b521b632c89b911c222e495f88030ffe21fc4089117104627cc43688c5133e280c1988e8f0e8d267e0c493310b061614376914306320c7418f866313f647a453648c580fa020433888c513b60e049548a1303124cc42c189fb096214ac26e486d8cb226e495f880513e6201c43688390ffe208c241807d0102267c7498a030ce229b44548a12940701f4040895b115224b24cfc331133e1d1c0e486e50dce17848a18529032213b24f9c659132527963738316933f0cc43a483510d024d624cbc2b506a1264e469867111692386470891783de17aa470c6591372232c4708435122e19b44c2c9850aca267a4c2c08100f612041bd8437100620448a6854f13f5245e040807b0aca265c240837b086e200c408914d0a9e27ca47ec8c5127a19b44a344358a5226e4040807b070210e44018821102210d2470c9db0ce22492465c5290cb226e4040807b0aae15642a188e10cda232c338891709020df421b880310fe208430a86d50e3e254a465c08100f6265c52489f309021bdc21b88cb0e3d2386040807b133e29a4240843711b71c94465c87f1005231633d8671147d22e65168671126919664dc807d010201ec32c88c50cf623f442b885b10fe201c41592bf087210dc1b8847b11721204465838111b628e44e788e109d612c42628579140d23862948993231a28d246dc8e10bda17a40f48529130a463446d49ad8aae17a245cc9b90cb2231433d88b911fb020403f92c9119e293a45cc58913721964462867b00fa020403d885710b6216441088071056225c95f8439086e15dc23d848111721a144708a38917322e451285f71cd223f245cc58911c21ccc25e86ff0dfa26b44c9918f0be207a445c49ad9406168c50e48e19ce223844d6838103d227942ab85f0918b020403d807f12b622d434288cf10b621644038897257e10dc49a847b090207a448b85f10bda158c2c484bd12a519664dc808100fe231433d833114163a64442885b1d1e4e0c32c4e998b1201f4040880710564afc2bb89350b4e24b2747c6f10e0e1c844a94a0b810201fc3a487470d021bc4383865912a627b642b88f990fe1c82462c9b900fa020403d807f1d1e196c42b885b10fe2084403882b257e10e421b847b0902) (q (ReplayFast.packedGroup 6 0x41c60c7831c9f4b12d4489c4b31b751096239842087f30cc43a4908108e61aa498d842480f302a433a80790842119c50a40798cee02a433a8421084619cc1b0836f08e6119c8a0840500f23b8c7d28c4317fa30e4625891307f22fa27d2c0a90cea108c1b7842108e6450403c8ee30cee033401682750ce60d8423384051f4a432c2fb92c707f24fc49d584b50cba2f4461b82d10dfe41c29d5cc271856244c5f050cba7de0fe4865865d18813e9633a86770ce63e929acc1e1033d3e96211836f084211cc8a08ee306c2119c2028c4907f24d2a03cc0a90cee101403c8c5727fa30b203cc405015219dc03c86730cea1084211802d019a09d47d293ab23b64ef4379942b096a4d642fb8bf7179a0e04168875109ae2034270542b984e14e43798bf517960e04168872309ae21f44078a6ca82f1b9ca0ac24b0c954eae9d58c469f4b101421080cd084600b413a91db186630fc62e8aad0a722f6437c8fa4a8070e041bf8ccca18f11fc86353fd987239c462a53f197ea19745fd534b987e2fbc62889131805197625a85fd0d2a1bec8d3865d10ae224c421934b0e69432e6f48cf7219637d29f7cd471aa6356c2c686fb0cba224c9ef530188ce4c028b6c87d23e519762fe84b5104a08bc3d992a922da19729efc6950df61cca865c69506f611fc86553d7a566200c21853bd986212d494f85f7105220ac42c92ab04c2476c5eb82d10dfe1b829dbc2d11df54ece1c092e8a75730a47388c34a6b312d42fb86f31dae163441388291056210c42c8899059e4aac9869194a6970c7c1678316a63700b413a5301893610828b6c26122d94b960bd831aa54300a413a529f98623b5c61e52858a5210028b6c17b224b0b3c18e40a98cee19d494280a90cee2a6a054c0a924e623861988675286a19dc0448749210211cc35488e1019d43b613092aa9f030cc484040a98cea19dc94280a9154d083e13091da815319dc33a9285041e4a7c9508aad0cee02a49498aaa815319dca1a8675224a02a454a86ff05a20e042fb908709ae43b441f88470ea2205425884b309c62a742948f80a1db19dc339916c89af0e042fb82e321da1f8426b91b4a54319dc33a928515314a7e33b8675250a19cc551420f8ce619dc202929f25422a941078aaca58f0b4c8ed832b0e1a0c2c22682fea54f08745a452a18cea19dc54c529f8ce619dc551508b803247da107d1a710ae20848b640a98e2e02247a691db0afe02a4107908b005d4a4e3848f12a51f164c3995285a2de264a939c18b0682160c3728746a4b3212c43d52578bea1bd48904ed385a21c0c3a8481d9076207440a86fd0966164c7695253889a39ba928c49b0bd948969868734a42b1c541e1851ca41f1c1c3a152018d0219528e1d3b1278d46e637a8720814f014405351af8a5e14e46df51a78bfa1a5432a5189904218528b7c05f031207840cd516d86e61f828acc4b109bd455623385ec9ea73d4c44a513981da0282892c4d3031a160a489c47f122543b6391887d1082203c9db84dca1cb0c241a650e38dce450a86cc467083d435670b852b1ba142e63738726a16f0e048a550a78e2a1902845c2d32631421e1b3846f083d420e3768318a10327943a3507b8a5e2be2838d1671dad41b62978dc2837f0c5c0df818ea0d710f423384eb098e131421250698292147a831c7110ddd4186384864aa09f1c5432550458112443c27584ed06c2048c0174edf8d2a3b7a807c5990ae5402e2c98db49fcb0d847f24ff9873e4b1a7fbc85710424f1a7f2c56109d53f3e05689aa9f9b02b44d34fbf904a4b927dec1e106a13eee16882e49f07008c7c14fb78dd219027d2c4b51f493ed60a28d1a9f67045c79d4fab8df21c820eac1d5019d3e96391887d101e209426f92a9022e05ec0ce4f83818e10927c0c7150a393df6385851c94d317f437d8a689ef320544234f779e12287650e88949ee714e429d8d029edb14e429d8d049ea721fc8c64f51860206f60de810f031d3d3619581ac9e6f11cc35d4f3390fa1c82798ced7096a14e48c44f2f90fe1c92796c87d0e4926e619889b89e570c7c0bd83189e5345bc2704f19845e3c5e43286c49e270c3c3944f0b890e1b1276fc5991dbd3c2637d868b0e653c162fb8e689e0708745074eff941e1b1c12a86349b3f367c6d34ee986760c02771c7090c813b7e1d990e49b3f1a2c6cf4d178d0a1a5468b43f98ad20fe276ec6850d2a386a6d0c6850d2a368266ac5330a7a335276bc4b5275d39c625a93af0de639c2769c4dd0a060f4c2ec4ec7805e0b6c761c4cf0ddd3afe38392729d6b12d4954916f09b93ace2cc8dc09d5b0c7c9264ea98d2a04e2750d2e910f93a7e711858d1c0d3a6e2c6924c9d3317dc91b4e8f803608aa738d16d0e4129ce0da835094db14e42714a69942e1972532c6831b49223e447872294930ecc319465d8bfa1a5432e4a3f8d0a04e232dc84310ae196a51cc37f229928d640a888523191ea63d48d1c94631a148d747618ec247a2512c859112e1cd250ec87f23e5285e4218856942b07bc2f64a138d164d1a505c30905f9281e29b85391a21280e29485390a563a824fdc6f32241277e056898293731d243a3870f10c10fc61f88644935b1c1c3a349a3821204b24cfc5370a7214ac678494d840608aa49ac2ad0d751a6e05688ba88bf117c34d492781aa) (ReplayFast.packedGroup 6 0x14cc29e917d19e521de62b88770ce619e462d8c331806120c203891b22fa309248dc58b1f7e442a43bc52910ed0ec69778397073a396c1d88c4121d619cc252891b123e26c4497892b186230bc5f092c711c21a145e58c170dfe164c9f449b1890611fc67d491f87420e5c1c9839d1a9e35344d889b3198e238434284871a6e164c29890fd21ea0ba427286050e1250541b1491b872e0e742c6919d11aa1a142038c01123e246c5ed88e1090e2fcc37e93e98a624ffa875cc411cb619cc616858d27d131069778397073a396c1d88673094a3104875944b185e2f8434284830a7a3a72a25cd4d2896331c34284871d3b3a748c650eb8de61634a23840711aa43aca24c47f17d5511e5ff91a117b531066208c2ca61f1f643cf53018bfa1a549879346a5df511c72d9301185a30c496393f10ce62f2c33c8c17185e1bfc5fa85930d0a1ccc24188991076176429492eea603511c72d83b10b1a19cc9f48679233a1a1446a840718024fc49638bf3178a1bf425d82d10e66224c3d985fd17f61c2441c519d8b1a2ffc62c840726024674a2453e998a631549638bd30cf21bfc5fe8483289a4fa4625544da33a129487d52e58dae0c7c32b857504c24b92a23c3b11cb619cc3798679288e30b46178bf50d0a120ca28944d182d51462c98533289f1ef425e544d898613ac2948e9d0e45512e299917d1a6d511e379858d288e512c46a91a1080e51045ed544b97fe101c5ff858d289643ac23f944117d5512ea2084a4a8932fac252847f21d5511e6209441824e157c279543b80a2028c967943983ca0d42a18d1db0e2e11348fe53e98d16454a9acc12726b1396e61f8e5b184d42ae17490aaa3fb0cac1848e6e9cb730e433983b11cb647f41ce8397094a24cc61d8937187a2fdc5f188e1080e120460c859921d523861d083970726130c470854725e2048c9f4870b005e0b6437753e98c1218149f451fd9872396c3398679187630f45fb93f1080e47f2891c17b2239396e339912306e20e741cb8c3b17ee2f8c3428407090210c472d86c4a24719cc61d867917ee101c34289310de6448c2cd8bcca2473d348ed817b04c2448c42b885b10fe20ac391911d0a5212c4275542fa65a47caa0ac2db0ddd4fc6261854709d527b634586c4876302244f68471076217249a5c0c9038e458a980c58d11aa4e1462649ed9d2619e44f6525384c25102920c5930a6604e28fecc1923a312ec2cc90c7a61215ca2cdc6850dfe47cc88c887d110621ec1908323045e1d6c88b88cf0caa1b1c362859b0c0603943df50458b321cca807d133044d402e25d900e9f0707240cc4f8185a60cf418c4f7d932619e48b74363805e0b641b14ee3a3b60cac92948e18986238275fc81b104d26e64dc8f80997b1bcc37c8cbc9883314c62b91fd17d1041608b919280f319dc33a810506da01e44f68aa690ef049c279436d80f2041433b8e93154d041603c810506da15642f4846720d64c0420f84c506c213aa1b6cf7d00f2041433a842108460db41b084eb0aba119c23986730cee14a41b791411dc64fc44708ebf080a21dc9a58c411f0630ac2c68bfb17ce0df48634f83a70a3b7e2c6924098833e0c61b487790ee3b7c7f2938518813b7e6808dbf1c223b7c6f448779bfa374c7198d13196a38642c584bb0bfa0b4443b4fe58b1a402a7bec079098a041433a90871fca107c23386731efa1584a174f8397c650ec60c4f7d8aba4ab4396816108012f4610e8b3e91c3151c7be41058cee238433a8079020a27b6211836d06c21122082c10515551a6610e8b4687f316642c68dc686ab113418b42ab863a0c641558274820b238403c86750842119c33b8a1507f219d4211802d08420334239867704ea476c1b0836f06da0d5400d86731f0645042029439208a13c42948117000219dca2385f70cee50c437989ed0e4648dc43e887b10fe1f2411787d12556195434c8bd105a21ecc1728219043e098c3dd87af23a20bc403081050e9d2f465e88bcb179a50543738424a86319dca18544798921bcc391887d10fe30a461a822f084a469c3739415188150e633a842108e619dc211802d019a09d41b7802b019645040c78f4d063a1b9ca0a8677080a50e4556544588fe176281cd03904b23bbaa21c2d327a5510618f831aa87f16646df543d8a6a36fa470c8e100f219dc7498aaaa8771bf42fb8695234e0ecc42b883d0c65238603c86730cee3a4c47086f3154617dc91b8a78a87327b455248e1898a160c0c588e10cee3a4c5565437a46e2ccaa18cbd90df248dc5a4542f898a13ac9568361285b015c1d3542b8e2a1bba9d5c55f09d93cae2628c0d80b2015427844258b1a209c44a88a901533cac8ca407980f202a433b8c0e815319d4212807901524504210842308e60dbc77186770ce63afc2028c15181a469c42b882127554ff634a91a710aa4d1a9f8c2d30e1a1bba9f7c275277b0cbc18b53ab98163c1459c44258cea109403c80a92282108421180cd005a0dbc33b8275275619dc60953aba3b619dc5e386f905a211cc33b91db019a10149d594150dce1c5418b831d063e05ec9de8825180e15e425d8c04a77b1f4c17682310c894eae33b8c15181a27b637989ed234d4cce99993c6a70b469c42a93de80f301e4212c0a906621d2433a8424a197432c9e3531b86fe4f24865d385108d))))) (q (q (q (ReplayFast.packedGroup 6 0x30ba26cc6570e6a0a640fb874f0f76098a1c7c4b3182e1b6c2588c33125e24ac08d84d903c2154c1c78c2b0c0a0f0c38a90a70a4614740a191e4871f1a549ef86570e6a16242cb8261063e0c6c18b818505b20e3c7f78ff10c031d9421d458f901e1ecc26f84dd0be6045c1b8867303c2189c617819f0d0a46aca1d42df8762301c29c8c2d05a6526c8ed8c3304c2113437982df09621b6c98b8c2b0d2a4b1432b42df8de614e4391832b10fa21ec40784df05be1d4418485fd1cde1c5c615440984065152110c67917f60f443098f330faa14e4110949b0812163c41388292566216436a86f10df22f4c203833128a5163e25a94790a7212d45e986f90af24acc391883710fa203c26e84290bb216242c592db0e22307a204c4b5178a24645fe891d05a21be49598723104e21f42bc880f0f66102426e84df0c06046408d874b0fca0e2a110c539096a3954a588221080e39c44ab8bd905a21be4959872310fa203c3d984dd09be1804301895b104e0e0c08c8011292a15cc3ce858f02f9088629c8cbd18ae4acc391883710fa29841105495896a525488e8c569cab14e425a8f4d23b605ec130949518ae300c203911d104e20a495988591ca952a6302862694c314e42c68a611ce1449618492d28fab12d43ea8c3917ee101c2bc882710fe526c7d58bcc94d30f0c853498584c244923eac4b518722fdc61f84070de607849ee8bcd05a2197461b8605130a209c41587d5256622642978c1907861c5432390a704621a0417884bd025e162468d4985880e44742b9817b0b12166460c85531309197625a865d04c229a24c2d48907861c54323851d089a26129eec32b27b9519616882ee9e670ec4a3294a9296e526c6078407178e1be4799920186622094117910b0af2301494686db240152dea5494650762303c2038c15296b23543398c10a9530ec45f85465876230229ebc10129553b5e2c493fe8af315cca32857897f7529433c8ed727ae52a45fd8c3118aa30045f684b5080e52ce29b94ad86f611fca564bfb8a722fec5fa8bcb17c21be41bd847f0e4621f44428801101e20ec21d8a6d0bb2178401d81a70ec92fee29c84b517f652cc37c92b30e46209c43e880f24060dec5f49479880e51e488e54b3896a2f0c5e9837b08fe101ca56c4dd0862511e402881297f72f145fe82d10df20cc4391887d0f6617f45fd870f234a4b6c2c49446a95330f45fb8be3179a309c29d837b0df21d729ebced7076230246078c0717e2304c5e38bdd080e1be429e847f0e46246c4428c0510761c4496e85d89daf0ec4a5494ad27ae30c462a8c0117da3b5c62e53d78a724f5c5e58be117ea30cc37c837b08fe1c8c43e88851002203c41d843b14da17642f0803b0b2e1d929ebc539296252cc5ec8bef18ae1be41bd847f080e4f5aa59c5390de639c42c692b3080e20dca228be8a96312d429c8bc518062ff416886f91ce216349598723112a21f4399864f0f6552be3278732a95b0ec4a548c3d17ee30fc5f18c270de614ec1bd875d8eba480aa55c17d0f3a0042a54cc09180e30545f88c1317ba1bcc2c6853d08fe453a76bc40706f611fc76b92d5a5aa10c2a52c3092949529e0cc819d01d2028aa52c32b26bd525629c9494a94712d488e54a18906527e34286c4a93b006401683a4a92b1bcca4a549ba3b6113438991fca933101c1bd8eb4a62f181498b5497880e39c2a4ad2b5292712d49b154918b6e4cc2a47cd950a7a338aa46c2d9062d522e16886f905d952263758609055551fe8f4918719254d2e05e934a86db0db49a58d7586da335623885ca803b021400e9466933f35d44cf8cd528fd521e87b8fff0baa4402a40d45b062d51c6010821304de033a6bacd75290e5202a2fd47128bd35d66ba8d930a6a335aa43c52f0a76339aa42c3c70c89520e042802505555206683852d1b8d51fe6be853119c151f62b0940c9073049c2b084ed0dca20e28c1c12723064d4c0ce54518e0e0cc496d917508f2171405e9450a8f7481c2c58fbea8f315cca32c17b28c951de2fe86830cad51d634294738dfe454a8e8c40723a151c60628274a8df0aac0cc819d00320794051546d862e0d44a35c2a128d303ac166546786320c6c043945aa8cb162487150e99862300462c8407090643a2a31c085010e0c6a32cc47922510ec61d88659073a049c19881e1033e0d440759352a8c3130c831545fa8b600bc0c282aaa8bb30c49038c22a8b70b6416d802ea1d7077c0cf80e702e1196632c917d21d5513e18d8319010e513aa2cc0cd01760b32871d0e325b5515e198834ea8ab0a8413a5453a7061952a28c1c12695513e373944d8662458c18d944b855a1d12a0ac6f70df232229ffc71125b543ae8758448a7d30b4c19e871306aa0c1a875d0eb07620cc437686e506320704977c5c5233b11e43a250f5819a1712875d0eb089101fe18b807f0ddd43ae1d886e525b50ec61d884c50312161c749847126de4d2c8be85ca9cb71a14241944e98830d8420f495d8d0a12f248fc40711aa31621d8c3b122fa170a470c2d90c121bba46dc40711a921de187872c87630ec472d88db10ee30cc1cb891f12b231744ae8bef11c214c4612491f872e0e744ac8c5718ba300c4ae8bef080e238423f891b1849236e62b887706e20e741cb891f0ce6316c6198c030906101c46d8430923f) (ReplayFast.packedGroup 6 0x255c7144f13843a2cf26bac18929721bb418c832f1aea19d497589f299230b443828842984305ec0cc421fa2ee087a5f3c2d129a11fde3fb884686db151c978421fa58e43a4110821f189253041b68fe518520c3c0f08353069e0a9418f8737112620946218c1b240e442c0bd840717f219d48ab82cc86db43a4a5c86e51e25087e874822106da170c96c8be7258e30842c6830f03c20d3c1a9832f1922087410f82e31fd63dbc092925f1f5a068c92587651de63d1c07880a299230c3c2c694c69843315c2fb8c2518062f6425d840705a21c148b3910a97cf4b6487492c717ce315c2c6830f03c20d3c1a9831f2642224c4128c1f240e05ec8ab928897cf19d496c92c70bee532c2c694bf061e07841a7831f0b1a17dc9638be718422f5464886fd09760b449ad4be7861e1a1439c8893112e21043ad8a0f1e162fec394870917cd52fe10e82dd168a2cec59986fd297d53469ad894ea99f1a1439994cda3ba4de2a65c36d25b243a42e1822129764a9c18794c78452406aa5dc58b18494c868f49187191d32468f4918719214b66874836d0b8608846198edf04522cf410e902ea2df14ac85b4a17861e4d7a1b6d0e904420624a5c84b10dd21bb4a41831d06320aac1978021142e19fc8b7836d25b2491a50bc32f063e11341308189258e455c33a9321082227cc2c4912d08ea418450b94c7183e2f4ca5d8c4b0dfa0b4444994c98bea1ecaa63d4c50d0a1a5462654c5a97a215439c4a1798b6315c2fb8c5117b21c0c34182d1142e52f2983d3070cad4b962c685f70d0a1ce49728732a9870dc430d54c18dfa1bfc64554bf929e12ec9ad4a25944a52f62fb8656a97747a46108a13183952dea5b945aa6a34d44155516f831245bc2c254b983124b842c3934b19a952de092809b033952d6222819aa9674e9436554b18bfa1c0c34194af847218d2a56d17508f226b2a4cc39528813afe75f8504a92b11c42e252a9a5524f869f08654a91313847bc93c69cb7396c99b50ed880e10c275ac4070702480c75a881302f62164876831ca1d324b40c490e8a8eb208c41f545386d20f3aa27c381240651367bc861ca8930ac43fe543b89664e1a9f4c56928194c5e05d85caa5d7172c96cc0bb03c24ed2962c18912594ace62e843f1845479637b92b6a3570ecc87050e9a2ee514217ac60505e9429e06682ad1fdd3fc60c084790b893fbe94685c50e913efe387874494db3efc2b9442188e2108232ec4cd0ddd0ec6342942e874b14dc975914c84430ec411086790cba06245368bfb074929b63738f128cbb088472a865c92a7120ca24465d94da0ec4110865d12a630b46078c570b1a3df45fd8be89efb0dec23f85371e674614901495394da0ec4110865d17f6254c60a8c07080e52d24a9cf33080e12d44a994b30ce62faa799d41d17c22f2c61986ff05a23ccc8bb8c169e6714dc1bd84b3103a164c9c394ad113252ba72dc8271022480a536c2210cba29b472ac30f285129b633c8bfd14da2fee2b4887694db19e4339941d17b62f146018bf517fe1bfc2c68685090e454a530cc1528ea2f1a4a9c407096a2354a598bee925f014c0ce43a5a9120aac8a28019005a0e94313465d84420ec432e8679125a05ec0c49451281a15442948bf7187230245f19499184d1f960b592d88cbb30fc11089530ce619e496383b118722fdc6048c3b179a0b4437f865d184e1f942c4894f112a24bc2fe938510861014530465d880e1972530c4b10b0d256e425886292af1a0c70f495384420ec40c492c70cf230e46048bf7187e309c5e6840705a2197632e892fa52630da21bc2a1062d088633c83b1044219cc0c48f4d125a1f942c4892f187a304c62a8c0118ba31645eb8483129e224c44c8801107617642ee852b0392308c0cd84cb0116161c2028436929f1a1437f8732925f0ec41108189125a1f942c48f4d0cf219cc497894f0a72254c4ab895b0df21c8c43d8885222e20ec4ae85d90906300a4adcbc51cb62f624abc95329122f5462d86f90e4621ec88b9187097a4f7c18f8681189a0c6c18c844d0dce190a4a9ccbd18a62ff4241914e929f16246078c1517e2304437986850906454a497c221031224b43f285890ce630fc61c8c3b11f31bcc4ae88f9112924b6198944e923f11c420f491b822e066240dc37b22991f960c48f7d0b091f5644188510c69180e2c485d88b1f181453443838d021d0a110c67917f608841c144d986623ef21c1c38318610e3e158824a87070ec46098c3d12a22554600838f18ba0cc4a4d8bd7070614a42958c2303c21c449468351289a4b6c153818108f248e4067915f0d7201d41e1840087070b4462a8c01080e12d42bc8825106a209c408833112a625544a789512406137c1c18377023207841a884d91846154c388928d289a4b6c153818108f248e4210915f21d1136640d84070b161c14282891b0bb6210c0d184850396180c931438f98aa19cc48f42df828a4fa2110c3b10cf22fec1108c27180e2fd44958c2d125e14e416f8bcb05a21be4391887d110a20ec1c7833109b212cc60b8711251a4b6c2c484790b8217642ed84830392458461744d9901e1ecc26f84dd0be6045c1b881e10c4e50ec0cf438f8a721c8c43d911710fa08bc40788010f9224a44968bf51866163c36d84b709720e3c53682e50706136434287bb8ce6)) (q (ReplayFast.packedGroup 6 0x30dc2cc8695097e1cca8c1c5f7282a460a944c439251147b638a86ef0b3f18342cf5169887230e42fb82df087245a43799183a46e2cfa8b4c219087230fa8b3c52f1b9143a6797929e9eff062418c4ea98b3202a260fd1ed0a0910e687484390a6614e47548c1f22fa303a754d0e9087214e475485f728a21bcc91b842322fa2ce2211c58d0e5e14f4299856d265e170c5ef9441024e52641b89183071a2fcc211817b080e45a41718f7e88733aa4874916708721634379872301521b6c91b8b428873459c75490e9087251fc261932118ad51fe62b92b7183d459e75490e90bee5144379923728fe45f459c84b525b22ccc195871922cd51fe2fb86f3246e078459d84bb25b24f74599547581521c8aa28c43922fa10e475490e9024e07840cc819f02f651448f28c24a8a30784198945106a20c5c33a82a12692006413a546d896a02a643e887b104a445c0548574a56f1bdc95b5451866251b295bd2b7228550c6130822f29794ade0bd92b69247223c18f831902f6248a447c6f3111d4dfe0bd91e49d533aa48be937e9d473a8c30b537f9d523cbc61690e91d5210e43798f2f26fd4f7e149938b81ca1f0226bc72310fa203c1c084d709c53aa68748ea9253e4e2c9dbcc2d0de64dfa9c5d0e91d524a7c9c58e091b7a17dc37b923717494e2e8748ea9253e526c93a8c2d26ff17dc91b8b3c9d5343a421c938b276e476c22691fd0e2e30b49bf8edf1d5230aa9dbcc2d26fe17dc9cdcc071796305c25992d8a71743a421c818906324cbc10c94b9063e12c49c58c1f1ea73d4c8f4538b83123d3437985f725b250da9bfc5330a7235ca997c5330a723012959d39b10f543a616f917d256615b410f90e92936476c7a6844d02f647f438b8c5d0b1a4cbc415945ca65f226462a93df189d43a6959821f265e43a42c68319063e51fc44a8c5517ae308c2fb93518976447a997d2b3043e4cbc874c17b184615b425d90e8a65f450c62e52b3843e4acc7978c30a6430cc4388807f25193cbea418189228a0aac18e844d1e5d4ace16f821f18624a7e0c48319098a3a4ca5c873f26a1479629991e4a4eb1bdc37c8c86a2d34cbc203883f104615da8abc54525e141861b8944088730b7c10c843918ae14e49538f6e9f0730cc25a899da5b22f6221cc21918290b7e16f821f187a087c830821918ba31542fb899d0dda1b9c37582d317ae10e461884b5223e209c42b8895253e4b942038c590cea300221cc21f18aa17dc4aa8c5d031252e497085870b124d2c2da8405270a313c21c916306360ab4130844d10aa192c62c8675210d10e64aa8951063e0cb48c380cf1126455c0f288011802066c1c0808b0871267610f8c5518ba267461884b50b1a3e0c0bd9493104e20a4415885911324c04627911f28622f5a88fc2d10dfe210a7c1cf4d06322f5c18f82d10dfe4d6c8c3499d843e25540c48319063a4514155831f089a2674797c189063a08440168319065e4cc426585b50b0e51c48ab841e933b31749598c23022e3e0c4ce4ed7863e461a495c58d292647c48c348558d0a253c25fc8550cad08661108219186a12fc10c8221125a05ec0c4892b293614e46148bcf0df24adc7978ed718353cbe29c8923185124ae1108219181512fe10c82df843e08846234219a23e1c44a488219097e24ac49692db02f6162416f8c39184e2f342fb84b50df20b448b4492b8432302225fd2890433447ca488711097e49d429c8331125a4b6c16f928d010a05ec0c085890b7e0864354d3371e5e209a10cc681185a24ac5e585f70d521be461792370e4621f44418feb045e1d6c10c94bd0d8a1b1c07287b8a5d712d496c5275a23e12fc10f9274a56b101c427527598aa17dca488c310e2224b496d817b0b124cdc41388211cd22d1a900c7e30ed93a8e4228ea292474ad499b44bfa23e52443889061125a0cc496d808502f606043a285890b7e0b7c5e38c0f124a248c4908c070df217dc3548c1123421c84999912110fa011410c920124ea101c25f524b8bee4dfa7fbcff729793dbe7b787248f7f0a3c3df511fa23e3064a4d911f24964a2429784b3179a4b642fb8c38a513087c61e524b9812447ea4d892d0312447c92585392512307c2fb8c17096a2f2496cc6f9276d4a2629c892d031205ec37b92b7185a12cc37b85f7276e2f2a93ac825045e1ecc2ba82cf0b120c5c3a482610d02195a925d11f293624b40c4817b043e308c25990e9a1d217dc62a50e9a8ba43a45eb511fa93624b40c4817b223d459e1848354a23f301460785f7180e2f1c25d920721d332444135061843e304a7f5c71f1edf447c9bc4f47a8ea4cba354c6a922be3afea1c80ce9cdf0e041bf8cce92af12ec75f8574843f088410f89571869218e9c5886292af087c4ab8c3897cf12ec2cc857492af45dc4ab435585a60d54737495792ae087ca288be7187e309c60c92c70bee166425d8bf7179a101c648927497cf255ca2892c7043e19d461f85f7184e30645e68be718753b7637e84bb0b324ca439b4e29880e402a5f3c6fd097616645f34d75935a52b42e2409b8136067a4abd17712ad104e0c48413296d255e0c485f7043e0884963892d1aea52e433f84b10dd21bb48ab948306320c74155831f065e0cb4130844d0042033c20889f30b1211e423a906112ae5314a5e8cab1b92324442b49579dba) (q (ReplayFast.packedGroup 6 0x43a248dc05f03d217dc8b4891b1d6a30c248dcd4f1a8210e42cc86fd12364f7463a51699c1e3ad46b8515b8fca17c2498c05f12b207a40c489309afb193c4ac8bcb1afa36a469985f721d205ec0c48d870872101c88e882710522164955826123b6324464150e980be07a4498c2ab063a51bc0cd801926924bd449883529797017c33f81e9179606040c483ad0ace173424a85f09797017c0f4948306320aac9da832f004202ec187928892b3193c4ac867517953fc60c0934a979731547388ff11796308a48dcc9105a2209c3708575102a05ec48d84de97971bf45e5868518b13fc64a38c30983f1bf460f87329ce3017c0f48de71b6212cc98d84431a4d310e37e86ff192530e62c48e9492b3017c4ac856d03d230e40c083ad0ace30ee2e684910be130e602f81e90336112c60bc5670be12f2e2cc89f30e6605ec4499431063928fe13094bc93e71bf42cc84bb26521cca4acc675128e4b1c4ac8c2c933b159c39349598bee2f2c6038c33182e30bc37f86850966324442b8895244a52f24a3c18906320cb4197948300be0624155915b0042033c20885a513e525161a081810631250e1bf8cd08c9f017ca41864f03d224b4198835103020c5c1508275004219fc366915f126f16c43a4493182ca17c23b0c4b32711193e02f948303d224b4198834f06a2060418b82a104ea008410c8e950be216c4067844f812e05940cf4443892e48aa21cc4b5097635f2110c33f28960c5a10fc219089e064c04b85ed0b62033a10cc49d0922033a03ec07d22fa36fa03ec5352932340202fc07d00be088461a405f844201f4621843922fa08843b082cf043e01f410c8c4900be135c6148c0b0b1a12d4498405f8442087c03e84d7044201f410f82190ec2312421c93310b124d8437987230dda06242c3887b110a445c41d87370bb60c7c0e4831b22c6066c062805e887308843b086e7059e1bb410f807d088610e47f884231852312460d86f31fca1c8c25d887d10f6209411787b3222e193c885443980fa08843b086ed0886087c3738ff118923f9421c8c29059e302c60d84b312631bcc3918e7110fa21ec11787b3222e193e329864f260d248e95e85da8ec31d848be82210ec243a410f807d124614cc60d49239852306c37b92b70b1612eca3a8c488ec31d847978219043e01f41108c4909ae30a42c686f31246302a3b0c07d04421d8410f8219087231247f28c290de61c8c6058c1b096602a23b0c22100fa087c21c821903120c6418f8c490de61d8460d44d78a72302a21cd1af082714cc6bb42df8116067a10fc22100fa087c623407d80fa30e421c86ed05be108c4a1841305be17dc03e843905a61bb426b893112662f346138c3f126e1be496c8723097621f460c8841045e166c61d867517ee101c9e091a70caa2f8c61b86810a8a460c276459b8bee4b6451f856f0b35135e4a184d70825250e96282df12b210e2209c21f00fa30f216fc2df043201f421c82d3059e104c2fb8c09179a309c61f86f9096a1ecc8b6441388721bb40c48587080a0864a5c93610dce250c29492e1280e162416f85f700fa0b4c3758bcd187e1be49df938508261a0461b90870c81250e16f807d08720b4c4a185f718122f349758c2692870b7c10c84d780fa10e416986ed03124b842c38589080a2f3461f86f924a501f621c86ed09ae01f4211c52922f501f621c842309ae251403e82d3133a32f46168c57128e250c5e9858d0e4621ec4429117107612f48ca85db0bb20c8419180e308b246ca4cec43909ae01f44acc6e722fa3fc203ec6ed0312161c970847100f92516211821f18a9135e21182df09ae14e460744d788720b4c16f8423043232f44a28c2d18ae251c4a18c0f17a612d42c692d90e4617e42fd887d10f6203c41291172406137ca499195070e046426b49458872108c16f82190dda52e49b086ed25c216240c4858705a632f462b89450e4621ec4429117107646542ed831f03920c6c0cd805f8826017a26bc1ab2955108e211917d22d217dc10c84d70a7230543798929a46e2ce226bc21912b245a42fb843905a60b3c7c1899d0bee1bcc91b92d912522ce425a8c07185e135c33a8bf492531bcc391887d045e4b2443d911711061d6c4128685147e4b94518942f0d8a16542cb892906424e2a4acc42322fa062421c86ed0b0e108c99885b50b124d84a4891690dce2564294853d0a72501c0f084130332066c20f9087024a0d8429192f502960fec5ee5289a2be0d4a4acc2d312b226762fb8bd90de650da4acc1890dda161c20282cf0df21c8c4ce8c1512b2135c2098c02a4a71c8c4cec87d10f608bc88b92ab24a64652211d16908720b4c37382cf0dda110c7f89289084617dc4ce86f30b1a28fc91b929f17aa2f2433a84bb178a210c203882722154a7e96c84bb1675267661284bb13394a269db8c329f073e0c60a51fb896a3bea211c5330846309203ec12700f945a68b4917d05bd460e16d82d90dd61b9c095802f078a19028b4c2df0bee10e416982cf0dda087c2218bd7184630c438284bb1086209c25f945c9fe30cc449692db1fe21d1225fc17b024e47ea221c189125a52e203ec4f1033a110c03e4439887230e494485f722d210e425f84c326422f444fd8c3e897f4a242fb843922d243a48c191db2936098422691fd0de21c5c60c8c27187e) (ReplayFast.packedGroup 6 0x3c427d3cfa70a024212897c0ad11d943a6158824ca1731b5c26e503388fe17826ddc5931b75406681d901904ae3bc2760c25b04aa3b027fcca371442162c5024ff193c614ac5024f839dea41dc12c903e9db7443c017812309d93ad676d8eb5291d3d1e38c91989e53051417e4edb9a4e36c429b8e2a9d6b14ec29c8d089ce3078c2f74db9a066403476d410d821604343774c438de6310a0efc1bb0b9507560ef81d49b0b2eac11c8e1c812b02540cd4d7d89a6160a663c62f0ea1298624389b1198d287650e84bc92b3162484046e1865a499a24dc0130046019c03683ab07f5087e009802300ce01b41d583fe832343a402f82110a5207a42f8849703221b8410f849b17d214ec607449b80be14a40f485eb0b5a16242f8849b08f60644530853b12b1298602f852903d217ac2d685890be2125c24d847b14c1087e02f81e90bd63fc42f88491093a126c0c88d7d00be07a4198821f06a21b9c3a282a705991b8610886e11b0a45dc62a4d8580be084429481e90bd61b842d68f2f0be2126c2c48497032245dc6099169089612d40cd819f17da05ec08b837f1e5215d2530cbc317de2984a398bea8dc3017c29481e90bd63fc42f884910dc235f62e681890896066a370c05f03d217ac7f885f1092e126c0c8935d06620d44a06821f1f9a1b9c93886e097972f2c1644cbda46e2e12602c47508012f165e2853b0a5e2f7a5e2cc050a6a2f72494c9290a7614bc676492999ba14d46bc459b8e2a190a1bcc3bd0801084602f821106f219fc2cd81e9178a17c425193b5031245f44944379978a064602f81e90be217ac223844b1fe213ac0cd86ed098a130c0c8833106f130ee2fb93c0978b156c02f4a498b3225724ffc0ad1229251e0c485869253017c2f585f11fe212542e64191987606423aecf4722390de602f9483128a0c5c1bc826f055a1d1437284eb1ff20e44a2f4379978a1b820c8c379032217aa370c2190d5317a42f885b103b1193e1af83ca88bf17dc32a437989e6111c2f44211a1d21aa42cd86e10d82084402f864f197a303c616875d1d2a162449482cf18ae12d438f813910fa21ec41292e90f66445c2b9838106f217d48ca829f08bd1d7624d849f28061d72494ccbd185a12d4a3a8c568dc3017c4a386ed0cea39c2354d0e90422017c0f4864f181e1aa465e871f10fa203c41289290dda19fc5248c2d096a137c08b86e0925332f438f887d181e251c616892925d20e045fe4929896a32f402f871f10fa315c97480a906fe162474a849717d11aa63278211181e24b40bd8189043e1b9c96d85890d5230b210fc05f03d20cc41a8892d0312060418b82a104ea0064010802d0cfe4d740f482191d2a44bc10f844307511b860f490b88b37017c0f491730dce246a108c5f700be07a432782110dda0b3c37382d30b3619d448d8e710dc23e0c37991fb1af91b8616985f7178e1be4494459b80be084416986e7059e1bb42fb81e90c9e19fc52489ff0b363e0c37086f323f527fe2fb93c306620d443a282b50d021c9443e88830eb61b1c4ff87b31b72361425d8d7a9b7312d42598db8842317dc02f81e90c9e251c108917321d23e0c3798eb51afa50dc25a85f725b135f62fb939b22da1c8c5f08d7d10f93ad637985f712512f1601082748423251c2fb805f03d2193c10890e90b361b8475a84b525b22f1498d84431785166e2fb8c07182224845e3859b1f0543a602f844f83d24f72108c05f26ba07a4327894506620c5c1a8834f04c2113415082750e4a0084108820310fa08bca5e86810e9216c491494710be2113c33f49478312251c874517380be4d740f4894506620c5c1a882c30da209d474a802122e51b866178c3314621b8418f899697974c34a5e4a3f947e0c5a370c685265a4632327c05f0c9e1bb416786e705a62f2c370867503d2246c6098e7118aa07a42fb8c31096a460c8b68943270e317437f8bd692870e044a15183896a17dc8c19387188631728c1c38106fe33448adc56525e539c60c48587286a39c216fc11705bd39c69ae81e903124b842d485a5276a4a24251915a92370cc41a886cd0e891b863278bcb0cfe0b4c3708c1318aa017c79781e912364f0c91291689237152c9c646e185a61b9c16786ed00be07a4609891b1492315402f81e90bee39c46218c3108721d44370880d1056137c08b90b9833e0664225817b26da3a52524c189296a161a48dc05f26ba07a4524892d06624b6c2d985b106a21d141a785890d020a9c48d8a670432033c22785f0923705ec2fb8c3108724aa42ba8405104e2044901844312352f2e02f8567217129262d392e092631a0c524464f8c9e2f2c4988c54a2db152c979493180be193c4988bcb1e5e45b46188eb5180145b632789311796017c7978da91a66361c203916d08f6460c670837d238610c28c1c49f0cfd3cbe2d193309263193c5e58c551e5e24c402f8c132306126c24b91a7244b12d498d8beca34f383c8b48cfd1c16476c1bf868504c23fda8c1c05f22db07a491651699c1e382c64f868522d211ec24b8cfd27923c5e4208f16a2d307a474a85f10b12152c4a78cfd112635f642093c897973c0402f4a6197d61a145f7495994c23042498d3c300bd246e1b8837f134e087a327c64f12b22f2c6be89311236377c6b58e4b1c0e12cc1c0859909ba2034411857502f6)))) (q (q (ReplayFast.packedGroup 6 0x8c009867b074d0e761b880ad073a08ec4ca450d8e22031c061854524c24c942e4930506e20e5c11d86e70dca031c011893b1192138e0c48947063a09b420f4499818e1c44061850d264a17242c487150de21b9c2a8806900ce007c009849909c6297c4ea85390ebe223c0e4831f02e23dfc09644e3815a1f4c99285890e221c6427a86f10dce01b40348067003e004c0b88117025a226c29c92cd0e46288c2ec887d08f6203c271837107f6507a44dc9e3249a0c7c7bf47d3a64a07242c486f10ebe078445f475f8a7247ba24cc50d0aa21264385806900ce05c435ec1e111b11266385871912f20b4438a8a590e2229d4992858909ea1bc400f8013022e04b40f080ad1f9a241c11c8a230932284417887d30ebe1f2444d82e51e1208745378673148d126603580671d22175c76486bd093219cc10f46bd94b229d406380c500d6019c53786bd0d163b42508c0ad142201ac7f14a2380d601a40338f9f1d963f7c508c0db0346072c3d187670f1e01c400181368a1b1c2c28685531f9927ae2c6946c8a1b1c64056850d0aa62582286c6f10a521c8c43e80ad0e2a0b4450889eb1446143451385531342260c33984b529922652513c0ad0aa62632286c50d2661288e0568553117528460568553133527ae37885290aa21c8c43d911710fa08bc056850d0aa61c4437389ab117624547849331260219c42c68a10932305dc0ba81e1025925b6388806d00d2132c2db852692671b1c47dd32b0e41230e036806b206e140481e455191f6154451980ad17f62642453c4f71f391676259919a8aa315442ce8673144516762ce8a270f8f17d437a92368b3b154436088a7018a01b4035806900ce0174010864527f21a043508a37145647cc50e911910fa0c7c0d9822f118625b419089330dce1c5418b89eb04ea167484282c71f4e03743e3493380d601b432286810c8e48fc3758a3f1445230e036806b00d21c5c95e86eb060d154665c8a2f1466230c2a88681018e0314373870f0d7628dc88c831f25ae24ca65cca2f1466230c036806b0c8e48fc2f9860b144628ac10e8cb91d4528be461806d00d601a40098021284a1c24a0c85890c8e288c1158e77043a3e6c7a790249187154406380c50d7a230c51994250b1227b619889ac9187154406380c5144e1bd451786bd0e42220c42886810f26503c31a887b0fa225b436e82ed063e1d6c36382b506a207844614551945e27b451994250b12483c51b80ad132249b4513868b00da01a42a88fc71e9e439a77fc5f51126225444b8841107a1d6c77f49ed945e49b451389ed146e43a45178683145619c449950e9905e503c035905e93db1bd4390887b222e220c3ad885110fa08bc7848a13036624cc02e81f90ce228aa0fcc68b0dea0e6c2fe865713da50bc22e863503f243a2936c06d00d61912874c0e50f7d32e605689910dd2031c05a806d00d2019c2948a63046627ac3eb86f709564ccc1b883fa993b0e5c9824c8f86e211ec1fe4c8189ea08cc4f0852b146531ce31e90e8852f1bec14b401d802a0072439c0d510e51cae386830d0e551d4e03087528fe301843f842f58e120bd24dac1a3207500e61f0803900e1267603780050485265e16282bf019d25ce420861c892307bc4ce89730b6211b424984910fba1d0c9078c6b18e6323c3788cbb0e4221f4407881b0bd6156c64049758e1e1acc3a2497392e64f0c6474973866232741878cbb12e631ac29a899d08f607bc1a882b517a60b1c4da8cb892e732741878cbb133a11ec0f7897512e6127c2508cb926da49b464786f70e42220c3ad89970d954ede94a8748993b07bca2b499d83de26743ee8c8f276e17c42ad85670aca320465d8c6b0dee3272395c5670e554ede0f785290be126769db8cbb0e0e26729dbc1ef0be24edc9368c8f0dee14a42ad8565190231ac64ed2e703de203c2f685a7193a480c1bd837f18e619e465753c98b6617b29dbc1ef0e8217b29cdc745055a088418d8113031d4e362ad84ec83cf1a9c0f3538b869a4e261539342a6db0ce419b80cea6c30cdc3a282a723d54d2e0f88350a693156c48b4f739ee6337429e8d8ea65b09dc18d53298b1a461a990c0b901761aea98dc0c901961aea983c0850112161a97dc69d1e414bce29191830a4145a616a916881cf039c05152eb82d2067a972cde71a4e14b46d852c983d2067a963c4b509c14b162c085872522070406752bd8e2e191a6ddc3f91b7637c232ec7190cb94ade2c680a8a553277c056853913214a8e03b81709d871c54761529f810a021c18e405b824a016a83ac08920e935f60e38318830f061c6be528989964f42933c59b2909494e9238584a45b0c7c88c48cb807e232a912c029254547ee12c9088a0eb0d84017400996fe08e46c64007853e1cc42ed85d9034a038c0e587a30f3e1e943c7800700c204dc0048776800f3ee40038e7ca07703fc09b4ef19de241d412c903aa387501c99251a7828a3d1c97d82af0499466666a85868d7f0acc35f518388ea0f22489c4d3030e244c8b9c91f0b0d244e2c08583083e061c89a44398872244c6c3500d8306160a801c71705aa1bba6dccdb91d5e403480151698e323b0a1b2cbe30a722f7216ac2d522d1014e0298364a2db2fb461e853718253b0661f94bb186536e67608db8a2d30b5c01744a788d6129a842ce7f0a02) (ReplayFast.packedGroup 6 0x1fac3c58777077208fc8e2471b818e030c2e585510e3a1bc4035806900ce3f3c05687230272223c4c6887d10f6221414f831f097647944128817107618e47d8910b0a0a140c2ec871b12c218a417587571d99282e5028a0b0abe289e0568988941701b4035905521be17fc4fa871712d227244474923873a0ed42a885330dca14a4119917b1181221e2a883b5073a248c2948533110d248e283892314163f3c2af92ad141b049c46f4a0b873a141c11d83b50e3a25ac38d813900d601b43408644939301ac034905505d63f0a4d3c31f111d248e063839d0186141c2e5823b0aa20ed4515892312d70cac31c49238dca248c97088be92471b944bb881d8e3a1c6c31486f10e461e46259887d10f622144079117102e20ec40e914b232a12f428185d90bb60d5c0d2846301c6072c3c883b88c7301ac0348a0a8a0f141c39f85510de20ed41ce86390e46221441d823b0bb607241a889230ce219ac1d749238aa21b9c0628021062e09d413d8922927f01b40338f0f0c623c92466c06b00ce24fc76646398e1e15442998a3313e9141e38780c3003e438c19890810e9223340c780c7018a198435c84fd8cee017a11dc551076a0e7427e8a0d04761c3c2c585890a0e1bc438985330e4621f4280858b0362162431c80ad0dca030c00f90e3119a063c4c689c911ef049c9d54639901e14cc4fb86390dca269c4b54639815a1b94036806b0c7223dc11c8a27208d23de45792e111ed18e608b806900ce230c0b7823903c222ba11dc7130e1e1bc44fa896905a228cc391887d110621ec40788510fa208ec4e380ad12d227d40d8858928120bb418f87490d0218e431a84610db60d7426f83b7227640ea11dc0ad131208eca2088c0946702b44c4806d00ce14a411983ff047702b44c48371072e08ec4f84a0d873a28342a8839d0b26229c2c48a2b8dca28ca27ec5890aa20e7437284fd114e28ac2c98a33a5c2237a517c55100d2019c4f189f7022e05bc0f088de94570e7427e8a0d914e16243728977a5c22302443c233255a18be09388c089fb0ed41ce86f10e1e1c4c27e896905a2502444382f089fb1c3c2c485510b1613f4283c8cd141913f62a8858b076a14cc2c486f109fa1c8c43d87d1102e141c4bb82d105e218bc96c49778e2628ac4b5496592ee120c4b24a2b8e261b944d3d2e1116d13f62a8858b0b1213f4466806d00d201ac7ce871312d608e447b48cd8dca1604a1a89b8913712cc28148378d0204e22ffc6310271177e44782eb2566270224cc06905d63eb21dac39d0aa2126444d8a011902233451583b50b121cec39f85ff0e1e29641d989a70e2625e416889e109661bc4036806b00d2019c5178a3320b218ac6488751270e20dc406837113ee0fec08b847b0bbe05c2519c0c5016a004c0b2816b11b20d440cf92cf050e4a1a517c9e1096601ac00f80130d7a4d7c4fb812d101a3da4315875094570e7424c889b119a1c4c4bc870f14b2280464089e100da01ac0348ed5208e3e742b5813307a2289c81b46bd80d2019c08b86bd02dd289e036806700d63b140b2816b1ec63f74511c11b1423036c49fc1cb0e7b478403843b591360e7450083b5119a01ac03485011f4617fe3878a590e263b544bc43b58932226c466871312f21c3c52c839d140227842598c810de2154403583b51032141428185ff20aa0bac31890bd0e7a440a2ffc39d0932226c5008c810aa223342b583d10e2625e44f084b30de21c3c52c83b5103214140998503106a0b442ec85db01c607242ff880d127e331c378806b1eca05943a8834f0c561cf482e493f80d6019c08d81cb0f46241c3b3823900e23b322ffc0e3096601ac03384dd03961e8c4838767047200e476643b585a212cc456806d00d601a4033805d101e27dc08d811911b20784483823920923b347d08fe1076a04cc3d980db039617fc93148cd873a126444d8a0113c212cc2a88c81018e030c2e58a7509c62334259806d00d601a403390551f86437c49f88931132203c41d881d09ba17644d389fd86e211ec1fd493f8de21cdc39982eb0c6225e438b8a58919b23342b5493b853e17642ed845901c606948d948cd80da019c46488931132203c41d84dd191e1762464c6f100da01ac03487370e660c7c340864514161c6a44dc39d0aa2226ca1248a78aa23fe42c9858d13cd226e3838bfb0a1b02b43e94499873a1b942a8806d00d601a4056850d284a1c1c3868709280a12643e993cd0aba23242c9889b14be243411c88a71f3d232637280c7004628144fa88f5281216344f38581260a107c1cb94350ce227c44fe93f3052d226e036806b0b26140427c8a5f121a08e482347d39312164c4d5450d8a1a02b44d3806900ce157c45581748a1b0e7405689a7120e143450087d30abe01b40358067002600841ff8397148e08ac10e900509f6401a3e9c907015a269c1ce8551018e030c0368067002600842af830907fe25e41cb8239148e08ac52c821d0e1e172c271902e8a1b157c036806900ce004c01083ff072e291c115821d1f35138e53a8593140112664b4859312f90e7624c839d0e161c4437386e5018e030c0118fcd0a8a498499285c912a2138c46c439d89321c4438a86e70dca031c0618023015a0e744cd854524c24c942e4893f09c623321cec4990dca0e742a484ea873b02b4286839d122a)) (q (ReplayFast.packedGroup 6 0xc0e0349467021e00ba179c63121410a0e420880f0c3a093e17184e0848b1bfc3ac9186847b0c6c043866f0cfa458a11dc2f3079e514c01682f7049d08de0d884f9207508d623093ec83fb03cc03381c723a907ee23384411116028400d8671083d05f67769297091d04d61fb80f30bc6129a099c667126904c60d28a10800f05f40408007026204cc09a855103fa08d429489c1015a164c09c868103f507f60be8081000e04c409981350a52031c06185cb0aa205940b582370b2620dc0fe4237826a08d6184897c83fb02b4035806900ce164c09c82351f423f8476681fd1ec908d603680690c6224fc7fa8fb91ef607f606d848f006a227a0bec081000e04c409985290aa2270443d9117015a1bdc06380c30b9601b403482d102fa164c8f481390d0207ec0fe82eb0c623ee20fec06d00d601a48248fa10c5613fc3a841fb8b261bdc294806d00d61e440fd88ed1336192c30285f3246e26520fdc06d00d6157c47989d50c9618142f9923713a505f60408007026204cc09a8529015a26ac0b2855f02d6237c05686f727f6031c06185cb0aa2229c0fe41358a5215444e0887b222e21f440780ad018e030c2e5817d026a26ac2af8a2e82fb14a42a880c70186172c035817d23fa25f20bec9c110f6445c036806b00d2164c8f48139213e40f418f86810bfe0bf43228970826b01ac2c983b923d104ce04080070262229450285510a520174099918d0272223c442883b127504ce06380c30b96229c294897700da01ac03484b10dd21bb4323813306120c0a099c9f512d24b642fa85fd13e219b44fc4131826205f45004131800e031c06185cb010215440358069026205940999425026a09144bc413582ca045c294823d14ea07ec21f823705d6230a099c0070aa204d42714131800e031c06185cb0aa20a0c0568131284a15a43e9413182d614a4036806b00d2019c02e8a7509c622b47e6855f13c208ec11b88ad015a01b4035806700ba0c244bc8907026604c41758ecd14463d92098c13105a212cc21f811b046908de25986fd00da01ac03480670a0a307c73e8fa11f722064231863101b6203c83e914a846b04cc5088f0f1d9a04cc37e82eb046e08d48f494011126038c22a87b306ba470211dcea51ebe3f847fa8f91006a046411d4283800e14a42a8806900ce05bc0e4817d09c607ec11ec23d13c10916169830283f7176c41a880f0d7a27da0bec0070aa2509409ac5690a19001e00380c70186172c2a8806d00d601a40be82830de60fec8c6887b222e0d6c2c991e921be41547e18f5d13920a6c27f85ff01fe06bc09a81fb04890d6e003806900ce0d6a1fdc2830aa2001c03480670a660d6e0b881e111810a0e2a8817d015a001c06380c30b9601a4033828306b6164c2959425281627847e68171255a072450d841d063e0fec2ee8835104a481c0bd8499210613ba24cc5dd106a20041b88395138621ac21d43fb8a562784036806900ce004c010847b07f60e5c52389070456087481184fb1f311076036806723d2226441d912708f610021adc08106b50a0e0be8007018e030c2e5808105060d6e3938a0085071544036806b00d2019c02e85930dfa5094a0590df20aa3f0c7ae88ad006a13fc07f8171039208ec4f092ad1436176c41a8833104a445c0fd910b240e47a41ad920b241108ee27f86fd0b26176c41a8833101e445c0fd914b23d20d5c905928282fb001c040806900ce05c40e4817d015a26ac502855100da019c29989c110fa2214407883b0bb6229c956823b13c5001e0038a0d000e281408b80810aa23fc44f189f7102a221450289c102fb1c9c53a40d3a5c200360c49082800f045c06380c30b9615440358069002600840be80070b26502ca128c8120aa3f0c856815d015a3ff406d80d313920a6c00687ad211240ac113828310d63d52069c593111e10fc4f04007803e004c0be812d0aa2045c06380c30b9602044e3800701a6107439384e2883b14e4379872310fa25dc407915881a7154406380c30b9601a403394251406280406981e112d20c240bb40078aa2031c06185cb00da01a403388a713ce509425a8a031402437c26f86f31e622034407845b222e20d439b8007097905f60be862e8773126481e417d8772229c06380c30b9605f4a1288aa82fb1bf42a8853300d641540348fc300da437c27f85df0186007c093818f1faa06a408191c50f1a1e640be43b9818e030c2e583b9083a509426280810aa2140c8bd88d88a071bf4036806b00d214cc86f90551f8613fc2ef806b098a01a48bd88b705a6269c183441d898a25da1dcc4c5018e030c2e585510b2625da1dac6e70dca062495c92e0873b06243f2423d8abe3f3211dd14b13fa1782040c923110e031c1ce80c30a0e172c11d8551076a1c743788081083a15ac1e8896b07721c8c43d9117119207f63918885107621ec40b887d104a203c02e8a0513c6288448689f709661d7c88592070bb2046c96c85050a06038c0d1835b08b623340fe8237047910760348067003e004c06983b9061226421dcc97d12ce20744b440d380ce3c7c0359055139242b444790bd068647ec4864081818e030c2e586e5016a01b4035806900ce0174011801f0026282c38d83d10abe1f5c82a8fc31e3e437c8bd841d0142063c8778f551faa02041ad845b0066034c0d480710ec6) (q (ReplayFast.packedGroup 6 0xab615684730cce218420f802d0cee09d23e0d08b00ed10f621e87c09d0f15f48a04e858cea4ed2741c5110a2a0832740c5f50c6d39fe02b812c945f00645174e7da3921fc400783b69cf7407481f82571de907760ee85ee9cef07742f54e619e7e4c7c7304e5f9f364024175901e9afb172451980ce998f22ac2e544dd89ba1e5e40988450c29040e081879699730f6c1e98f06991f013403b4c1f898650aa5e8c1e322b5297e24185e094b312cc29784de94ab020c042819a947f0e5c30f4a378cee28d6335805e8ae7101c9f085729467030405e8089010a494a517c24b0c8528ae044808727cd288e37386eb0c81273637389cc9443022404286e50b0d286e043808524d1284625886db298613c2506c4bb080e324442b86549417048409f854902e9281e0f081271e752816502826b29012816017818d28cd104620885a50b0121e62db887894070e049e34a0188e616024fecb21043a2a4a4fccbd1186927d610e8a9093e310ec9d8861c903f1fac40f49e383123d324f0c9971d7d110622080ed08ce12a24eac1e90bd5274e13691da939346d430a42438522090a01cc0df007108ce1198a009387366c5038e16932314ec4c849a79a02281c66c49918a7a362a4bec1ed0be125de38b830692e35334164496b8e0652ba4b3d03f1f5e0bac847493f837606d48714935866252b44d6893522e924ee18a809f00fd24d69c5945692471d5c325410d821a00ba486c331069923ee97492e685f31bbc325820d05f123b6135831c91c7006489f42f9855e0be412548df8d5620ba17ad17505ea483a466c4810d9523268b4802e918711e49c448b7a9661872456c7110b821d1a455c1c11af9229e4538a551d75229e453825904ae4042453d00904b640d2452c2551d9d227e100929c913b00dc12d876a9117130c443c719028a148a25ec58d097921ae37b858b229d20de2ad84f281cf011c07347f980a24bd23f4c14d25e11e9e26192e28f3f4dec2a1879180ae13aa3bbd14b096645923aac4bb26e9195e34286568e7b11e40e846618f5e1f1415d461f8986397a2e3c68b0df6454a2a0c2e90d7211e43a344e988d20f32273d04d21ae18c487943eb87aa136c564436391f61b2a17bc21d179d0af6025900e84cf0354776925b03a500de01b888683a30acc35d407184a2093417b820c803b0d8c00e807107d6173c06a81d30f421dbc30f81c9057a13a42f885eb08d61e44223886b06a60d44198832b065a171c330844708d6015c0e3854109521e6427384e901aa099c18981d126463e5c73983dd1f29171e02b86252479099e3b7808b0516099c1d3866d262a02345538aa9155a00cc3428ebc84cf022c14583930cfe19343b791d9011a001401982671d55150677084470ce64abc244c027074d0d8e15e84e909ce45ea00ec01d01aa173c0e987a10ede00cc046401d83920af427485f107d612249b284f506be173c06a81d30f461fe43c7861f0bd616243c884d50b8e02149ae88e306c61504756801c8b8f072415e84e90bd617c41f585cf01aa074c3d0876f0f461e3c30f84e70f22048424480d50e7a068c2e3473d86be01b402b802f08d644f489986611ce5171e27a8137000602321b1ce7b1d12068c07ec103026d01c61f585cf01aa074c3d187f90f1e1d9c30f81c9057a13a42f885eb08d6139c02b879109aa01c43aa806d06be44f42e3848909ea14fc73d81a3026e03f4081873d010a0d8a3aac0d50b9e074c3d1876700e21fe430f82bd0f2213a42e784d50ea90fae2e780d503a61e8c3fc87670c3e072415e84e90be21e4426a83d107d601c43aace7f1e421fa4788461f83920af406a87910b9e074c3d18767029a187a330c03d0119187e27485f10bd611ac1a98447106e0f440388ef4857b1e440e487d2851f068c50842658ada063a0e8c14d07a23b8422381c708d6015c06a85cf1f1e01840d181d10f461e843d3879f0ece47643aa826511160d7c89e85c7074e1ff430f866d0ce61aec3214265888e11ac74182651d02021c95782bd0cc6198414742bd8f821aec147ce87113a3a32132c07b051e09943bb82bd0c9a1a1c36086bb1d191dae3b582ba9117227c019806f1fa2222c12c920d1f95227e7eb83dd1d15222e7428fc91fa200cc443c25b00dd21ae22388378da2207607c84a890330a6c3bb47e989f614fa038c03300e11cf606a8e891f1a00cc0d1873d03a11f5e05b80cb09511f4e9bd855b02f217ac0b884ed06120714088c111028d1f062338c408f5b005c3d647b183ee1ee23d6c02b074d1e460e4855b07ea17c23bac7e90ee91d8e33d82268eb3038c3d8475784120aa4125446588ca11642ec472780c2018c17846918d221654399471b8562094235ec14502ed19162998f528c6712cc2978a3509bd18be37485830b0e0dbc48f462ba6b61cda2ffc6ed0dce14822efc685097a253c654450d8d0a3c5c9bc45078d16283c1fd8841063e21949d445038d8a4e9430a44e38366130622b91ce8933443c275448f88ae06cc9ef446383b60ccc1a5443f8836160220ec1b306420fda1fdca1323ba283a131c30903c20d2a0fcc6850de617f48f99119143a21f444181b3045e21443ad863300ca07e20ffc1ff0982098a1fbc0e508ae1f021e7c685245a0d4415a942e87733c6432a435d8a56213ca23914a86b72d945b3868316d1) (ReplayFast.packedGroup 6 0x214430c83e904ae18da0f6c30d0e1a4e8207dc1ed01f544ae6e28e271bc614ac6d64d5b9c2a373c2c98e3c9a5b44ac2cd48b9810e22e2665cccb1a5a0dfc6ad44ad816e032c2565169a87e3862885c58d0b1633ca880c4290ca9430e1988316a0cb465c96194769cdf434c83286512185397e72f8e6e9ff7442c8954f938a7614e45f14f59834e06c47c945d19eb217447fd500180c2018c7d145d18ba2521a767cecf00ed3e2610e902c821b019c024810c9eb3174ca4342679f12440486890011eb243ec2eb842f04cd4596265852085e742d4179903ea2c716942c248c38e8a230c3a34feb81f212b27f0cfeb1fc145662fa93c0a2a30da43254f258abe3c924a0c55f12814416882887ca273120c365410b8aa605140b991390052133c08582d7234d45262618f4f0a9213dc845835f09d5450629c917889130054244409181b2024289fc08305151af61fa86bc82eb004c00f806702e944e60a281730d7a0124096510ba306298a0bac12d02e939fe8a48e7e812310ac2298090a20b203c8bc5103a22e4d1a877c589111d1eb63d684f0a1d30204a0850df8dce148a85ec081280d325637c86f3192942de2fb89c8a15b310c3828cc0a14f162c23f8f52a13f1bdc3798dbca13736ec707508b824204a40174ed1a8c6458a530c0f71da10b5e38a8a60821f0b5c08750838dfa4a3a452c25b11491f4e0f787d283f703b40fd49138052244a0c8c613032108463098210a04703248414f998abe408a752c0f91d49222e13c946a8f8303c43e0473d8e821cf227bc549111504ce2398132846b13dc11a44638612118a0cac1951f311e7e261879ea1130cfc9cd508589964b12219c55b0865244e00b8912a1070cdc853507d8b7a49ca82ecce519fe164c67a48a3898645f44514f638afa3d8a0d4c055231503f60d480fc935f1b944d75059a866426a82ac12b0246167a826c2af04a141261af91b691f70e0429c88fa9f9f157c97b4ea19d421c923fbc7f72209151e2a38fcf233d411e2c99400a0771c141d985f5047218da81bc6ed0dca4b6c2bd9142a06b26e42c0502f8d023e42352c6a5105d12be25789c0a0571634a004889880622242005027898a23da811c129073213ba60bc1e3182d3bfe3458eff1e110446088925f09d9294e5298414a0230e34275500f8ab645ea64ec5571939403623c86baa00f12d48bc85751843045c61050058d16446239ac73522a21b2228ec3c30e2a130c28e4ffd8a9e245a7fcd305087a4a927fac32b069d0c1629d83049fe317d44b54ed188da3b42733ce6709d51e5e1c08797216d3f467e8910d062d3fae7f58e430d2a391a7f5c6850d1639027f0ce451c9a1a0c7254ea588da3a92330c25501ae19827efc5b920193c5e3428f17278d218e43186c49fbb1a2c28147f3a44a1fca7ebc60528553f56187901c9fa30abc1294fcf89864bc42758057074e0d7c0a685229f970cac7e4c2d325a53f1e1988b6f96de4b6a7e1c5b725b520f6433883d12d51dd62418bda871300fc1c48775011d3ee62998fea9f6f1b947db4ee19dc2190a7d8c53313813cd633b82289cdf3d847ed8f351f36409c814842b02f934c67378cdf06fa34c27d6c1890b9907360d181cc9f4f1c3c2d886b10e852dbe1a7834d11861d125b1cfa716c62dca1b4c369078d0ea6016949d0cf20ea25b1cb6f1f4e0dec5b14fa78e9a2dba7d0c94f23ba4f1a40fc685297914fe184935e88c311842e984f7076e207c29f4f9f8e1e1d1a027c19b009e06620cec05500a206727a3c5ab0bde11a428f4a0ba4621afc18b43bd877a1c64261839907de0b545058f47041a00ba084c109031d3e7602791389f3303a402780a094c3154c91946a38d464a324d8ca61136235327cbcdbb1c553e560c493fb219a066a742c6771d093e4624186c49f1f21043e493cb0c2d3ba682f903104ae3c9a183c6a30e89043e7a691db0656043c9aa83069b6f05041698ee88b3b1c14297859c8c2b0e0430a49e78df236dc64b8f8f13ce20ba6dbcf8f13ce1bdc37c86f10fba36dc3a24f8f8df21bcc6f98ca1089e2c3a64dc21d1749279e37989e71be6326c37c86f3194230cc587832b03d24b7a64dc6f30d0238345d286f30daa326c43286f90de6328436382b5161e36ce1958262993721047348dfd141319ec61949e9878646424f3cc9b13ce27a437c833d192d27a664d86b313ce1ac437b8db3115a309c504855113c22c124f3d3c30d621acc37b86f9190e279c4f493c50b66033c0f8830928ad3e3622689769b6f0cf46434c9b8dee1bd437c8c9b1bd636dc2d693c49ef7316461e848318013da6044847126813d966db85931bd50aa618082a904121c5c1264f63838252527afc6e50dda0c027aec2c706993d5633b8ec48aef101c98485768a0717d42814f53880e4b543aa4f4f8a924bc279fc6830d893cc61698cd49e4b0e542794ea989763aa2177c2ef09f2461a78fc52f216d335697089471156335278cc1c70b953c3e337867d00bd3b8637586e305fd3b5604091c29da30acc9a24ecf8172092a766c35f078d3b1633e84a89d1b0a847464eab81f23aaa75fc63b0c7e1bba75ec717048e190a756c459053e1dea755c2a723cd1fc63f883b69d4b1b3c256403781ba00da748c1c103593a3613b82cc9d1703d491a4e8985f60d3a430c06701e2033a333c0bb00ed)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x95e2a490e884670084119422d804208b4119c0670fa6049c34d422d8aa200847d880ad0a6613d40408007122a1a6c50389810cee2684442883b11061d6c3e18f910b120e0a0e7c17b228504162c483470e8d0106299886a806b031c061806900ce05c4956834527e9008601a81050abe031c05a806d00d6019c1ff8401072a12ac01086d1114d00d60e78041068a0c2401a40418042073c03580690b220d1c17e8035820a148c24d8041046615441e88081000e1d1c2c48034839f04142a8849b00821f042918081000e00840e7830904660f4401ac8d9117e230437b8725096618ec43e887b101e205c4fb8505006a0a3a0e7c06b00ce16240e78746818b3f6480d85d5202d0106010863f0a4604141948551018a02d401180130fb60c240b28081000e095c11693f706861d143668041059a19ec022c67d0755010606280b500d6019c1a182cd0cfa0a1c4b280410346011473287891ca5010603480671cc639cc73a8e4f008206943b2404580ce068c1758ef91d62396402287648fb718fc3e047699d2e3bcc2ea8eee8c7f0ca40b5806b00ce008473d4329820a148c119849b00d2019c31f802102ea3ae41a4876884673204119422d8a46126c08280c7018608b42e5801f002604b40e480c7018a02d4035806900ce05bc040802106523b2445386d10fb50ca639780c7018a02d403580670652229c1a187450d9e1f6e166867d09550ca603480671cda39e475b81a301fe095477283431dfa0a6c17592830fb60ca2116c1c90a460414035806900ce08b40b78081000e1d1c01081ce845b126c116463f80d2019c00f80130c7d229603680691cb9148e08286470936030c00f896d031e1c44036806922861bb42a985228937078408286470f82020406380c5016a4fdc19892db0e8a229478786cd09560b3433d849a914b031c061855302ca509a0e7c343114d00860098021039e089a3b4c7691dcd1f0608294570c8d074e39882ec820b18f43e08104839f004c010941a820b073c452896f12f2074c10e8104914b19ec48847c1861225220e9c56527b5073e0358067002600844a487c10686073c33d8227114d073e3e08949068601ac0338013004208ac45340ab83a602ac0e747c1914a15943e081ef0886031405a8351075e09ec18b831b0dda23f4807867b043d22962b288a50b121f064ea93490f8122960f788a510fa224c7d58a6f14ea461c4a7831f14ce0d4433883ae914b15949ed81170f92229416882e5043a254433d8a46914b1f240f793db0be2045c45282d105ca08744a5867b148525a615a8362914b3eac441875b0f9211ec035806705a20b9445286ca92931594470492f8ace2386034806703de05da3eacc8122951f0600f8013025a4f6a12bc06b00ce3f6c75382571fc51da6035806704b6095476546c38dea1a0c49946678a6612ba32ec06d00ce157c9ce4647810201b403480070aa6501c68d463f825a05c231ec565093e01b403384008c770bec3af46198c3214ec29a89c68c33262429789828ba31be4499459180d6019c6dc44f98bea1f52246c4b31df502560f2809484e709cc18e405780ae24ba1f4c4c522290ea68fe931286bf0cc4a318fc685f71bdc37c89688417082c78d876921b5099e37a86f916a1092637586e70dda191ca248a22848f306429a8be28417164465c8f10841317d41f4413ba2021b12086c8e11d8d035e9978c190a5e3022041c675094d01ee5828af90b322c5a026c083041201340788077009201ec0b48ff480f7020c31f807b1d1205ca03dc151068e0d7a026c20904920b9c21a80830c7a019c02682fb021a03bc0ad8169037201dc00a80cf08a211a423a90b520ee3d247b890af1f5e035c858829500f603fc0d884f90275043610482470c7618fc0868209009a10d404182fb05ce3d247b88faf25323fb206bc0d71e8a039479e40d781ae0364839404d841212341e380bb00ee0124018847508a20fcc0268435075218f431f8083041605641af420b84ce174484c90b520ee3d2485480e50d86082a246c0831f920822086c049021a02cc03b43a9810608240a8863f06bf0b4c180420981061f041a680830f820abc125801900ee03bc1a9408382ce020c00c91c70612082216acf9322d9082e217848c84131f041a8408380ce01dc05980bb078e020c01484cf1d9e0b5475f408382da01dc05d80f301e202dc059843502ce1864033802f04163afc104828b04160f1c31d863d0996144499385ef00be445418e404d809a0fbc1af808300ee02ec0b0816d1cfa0f1a041c3ef009a0d7c32e8083221a193c8c183c92396033406582530052082c1d4820d91460c72041c3ef0cba1f04026861900ce199c1af93110c7e18f41e384c30a9239f4090820d005e41d4043808314560a2c3f689489cfb4bc4988465d809a0fbc03b835f07de013403380b301760b541e483c7048e18ec32e47f1a19e43841e990f6891b466c246400b9cfa002c3f851b59c6a373c6fc87551abd469e71a8df91b32528c6af4c958dee3252245c4530856122c8cdd1ff011d46462ab84f29193443c278465d8cba23228c5ce171c7e38ec71b88d51bf53ee684584ee971b1bdc7dc4a618dde134e26984d1005d1c3629c8b848c3308040258619044d18de297853917191866100804b283517a63a385eb14c217a21f4c8450fea) (ReplayFast.packedGroup 6 0x28dc082c33128c607a420a835105960b0c26f87e50302038e26e81e7126d027e1989463020a027c4cf871127fe22b42df85b705aa422406781eb01c50b56082809f133e4ffc2df8331115a518c0f080e386a2197416a409f820a038c787809e8e470cc497792da893b40dc81a40e381c61c8c56840e3820a12941d1833128c607849af853f06a20ad4071856b02ca4ffc94688ad292216242df86810cba017c034819702f6127447589431cb633f2475c8eb04ae2f6a475cd050ba2319a24ec49d1a21038e85f90cf21ee3ffc07181a503961e8c3d087670ede00e44658f21086a3d5a24ecd0f1a02332467b8483096a29b48a784070dea34340ba8d0a820b0cc4a3193c3020a14a40f7835111d617ac2f885b10b6612743e086150e8a23ce37390c291d714a44758ad90a5e2b2a475c9d509be17c42d880b90951041608288eb067e027e33e8a9680ff027c0c782db00fd23ae08283a30e460cc40f4841527ee23241088069259205940b090cf217e3ffc7908387026101a644580eb21860b343738068919307a49fb8331082a518c15f84df02ca1f949648181111619742d8908089bf275426f83828e472b640e98ac689bf16cc26f410580ba4f0c1988d1119d233dc259852f0dee07bc1a8872310fa04144078825022e2b44964888b12b2401a02ec5a700b9001e00388c89173001c45c48e7800e2982269c00709a50d7e003835e8bd3001c2f448e1800e3ee2086c0070219236600391488353001c0d448c3800e230a460c007211522fe00389349177001c82a48af800e294a452c00716dd0ef600383bc9143001c7b4486b800e34fa2cfc0070b3d217e00391ec8fb7001c8b047d5800e47323e0c0071d551e4e00389e08f13001c502475f800e400a370c00725751aa60038d7c8933001c24c469b800e520232ec007132d191e003936c83cf001c0f341d5800e075231fc007210918f600386e08c77001c76d4219800e086231cc00728b5186600394668c2b001c910459d800e4d0a219c00708650b0600382c083b3001c0ec4591800e4aba2a8c0072535149e003912c8a47001c9324505800e48e226fc00724511376003915e819f001c06744b9800e446a017c007005d12de003910e895f001c889449b843a2d6224bc22f1099116633b866b042110fe0c48f80875f162c25743ab82f64b2a1c1c0070d510cfe33e83298cde064217dc00701961f5c69f42ada74a3e42147c6db0c29095e1c088fb0daa1b5c26e4233a7664b9a10fc21d2825074e9d98f2c82eb1c3c42f410599d24bb4688400d801a251a063c6ed128d030e67089431a2102d600384d3087e00ba040c549255901b62d3874280d30cfc357874480cf001c198946306be2434a2b86e7268609c4861405da5b61b941988f9f0e9242042c089b90cea0ab2022c33526bd00d6003899325c209ac26940238d564f52010c39109d5004e88f8894800f004c1878013125e45dca12858913da001a00fc5fd1261004e01089070026007c15a802100da01a4033802311c205dc04081d3068e1e4c3a288eb0d0244bc2e884010d9e2402011c0230042004c00f806900ce0d240b880c700ce01b4897840108f60c2410f80b5092e1542011c013003e0084036806700460c2489784010cba11ec05a85510c7a19ec1d7402380d2019c0bb81e102ea1974897401380ba004c010806d00ce0ff42b2855f0aa6191c1b8879305f6030c43e880f11e61f5447a40138a52007c010806900ce11ec01a801300ba15942a986470aa202043c982fb0046453c082816e806b01740f0847b0a5215942a986470aa202043c982fb28ae008e00f83430e8e16248a7401f8042011423d8907004614a400f8309225e23ac2b286470df2154404092dd229d007e91388ae8027007c009812d0abe44ba011c47b00da019c01a93db225e0ffc24b80c70046004c1d5867b11cd00d62a881d30f2600d405ac06d00ce44bc47588f307fe1be429c83710e46453c43e8589101e4c948a588f4806b074c0408257016a00d4063c127115d02d648681d2808b02d402e802100da019c011801311ce10041fe855f11e6011429480c7102a221439191970de248fc47f422d8eb60fdc36241d39daa001a063c52906e2452c2a988f4818701b403392850e4502d60108906815b1bb486f405da25e0086010805d1f9901ae2c489d480bb017401080c7016a07bc035854f0be23d544ff406b80ba08b4010861903de02b44ef8989138221f4407806b1ed6045c52c406b938221f440780ad03de0c244b0869b122a19ec4ca8f1f0b3a3ecc4c0405d845a008403480670aa2017427a8c810ad602b47d889df10fa12cc40784df022e08cc0b8405d8042289c116802100da01ac03480ad255201744b083090c721e4c4d792fd063e43bc4d5405d8aa2277c95480ad00da01a4888805d0102030c45285270962132c4c693ff256e26aa061c69b03c2444443e8825101e02b42c480c312da401c4c640c383c2031c06190bd0b9205949fd405da22221ec3e8888310a221f440786f913be02b4450806d00d20174147914109be263425886db0dbe12e425b896d1356074c2c4914f0ebe223c09c845901c60c841918ead23921fbc1db8fa883a71be4056806d00d601a42938715133608e44b581d320790a3e05681171ed608ce0f088ba845b00841168233144e)) (q (ReplayFast.packedGroup 6 0x18f41a848cf92ba233c2c489428f3f017c54b45438c0a1c5426185430f3e49e41c9810c93ff1c3c198892d00ba4b6c3a2807f838201fa4f6d1e51bf927864608f4e93bf162423d8e70938f059496449c1a2d6014c96449af8a6a14ec6bb49ab83d2017a4d1c34d069e076c26e49a182be05941a74623819243d2272c62309c9266e32e934a932f014402a819e932b19ec615499380be2a924c6c6270dd213aa386c70d175126261cb86270dd2157c2754983819202dc166463781720334255439f8c6e0e7a4c0c4b711824e324bfc1c70b910cce1cb944082830c24199814105f925f66ca85331afd25e683d8ae889cb139437746078c0e3fea488c55f255a2444982463b871a18ea4b7c1ef22b525b68b48de892d3052417e418383ae060c9da496589963f7a4b1c55b23f1258605b931692bf0b4c1958f4d23b606f47c64959a28a017c1f44951898a1bba209c4131b150e7e5be853316fd0e461cf84ed09d60e44460439f898e12dc460839f09e522ee37488bb09d9252e674852f19b1190637485110c811e463c884ec92931bcc2c6914e92871014952436988d20da249ac30903de3fd245ed3c508f220ba2f4c2d306563d447a64045861201122d6c5ad0bd11f1e2b288bd09721f1a488c38d1181230e38b82a5054e3b8242fc3090aca22ba1c1c3830bd616cc25c44198aca0e0c45e84b8882316942c084111d2a105c20c90d88f5b16349988df88eeb11e43c946b38d661ac40674123824600ba266c335118507de1e184f683b3133442f41d383ee24d44888beb03a62a5c02f82110a5223120e9c06912221eb4442883b03ee24d40e98a970cde250c5f18775129217648be81d8929316242c68e9317c1250e2ad88c483a72a5c4a1836503a5250e462852903a719bc0e9492f97c23aa45ef41d397ba074c5ed47758eea2f8a462c1e90de601ac2f887bf863e11ec4b491ea8e9b0ad446241f78e9a2b5c33e8671122224d403487ad11061d6c497874d10f6445c43e822f10822b54379868511f24ccc9bc881f0592117c36386c508ae07dc19180e5085225fc3df474d922224d4379874d0ce224ee68e85f7246e2da23a6c74d122201a4338893b140e0784093917d094a4fec2e1890721f623e46818483199924ee3a68911126a1bcc0f483cf16ce087499a919306e2045c41b474d80d224443d6887d126a1d344d28cdf127614a47b6852f13aa01ac67785af0b560c7c32e91ea9277337c974867d1a611d3603489110f5a21f449a893b0e9a078433883cf1ee51d3649a80690f5a21f44208671128619f43a6494396b63c1466e474d90824ba43a68f05280524ee37981e9079e24ec8f582b506c611ec2f885290ce23374974867d280524ee0f483cf26ba0c7c197832d249a01ac2c485291d2a08643388cdd03a63332497cc6d12be258c49784e38d8e446450e82938d8a0a4c07284e2926f18f434d4935922201a43d68c691a1e21ec88b88830eb61bcc5688be50ce2343434282c9129e1b1c18f8589056a47ac68084bd210633dc9988ce8922301a468987ad10fa21044888bef26f219c469049318fa2522a497c6850ce231aa48ac4c31229245e2a19278922b4dec2a18e66922308745b64907a0ba16342cc8ce6813b02740cd49018cde332247fc5a3122d22be0f4935d115e2752035c06b24991eb639091f30df231c203cc4bb24ed01a6034807911fe1eb451b8a968f5b19d4198946300ba19ac496890101c647ac88a818f02121eb2480c3310b6624fc3a486cd06a123fe33b806891eb209c88e48bd8b6639da1d7c533075d21ae38885b70e8d01a603c947d10d601a445e8ad891871c4c18488a4917b22f41988a9711862b4c3878671114a2b5418485f714fa2abc37c923691d715043a248c9907e214ca5e48c38bea1bd491b8a7c915b1c3c1af486b80d22b423e3c97d019d1d0e261885e8bd317a43a146a3817249f22e8d3f70662518c0c9819b03021972034c0690cfa0cfc5f2406980f2174433f806926b119662df80ce80d3078403493f68ba301e49ac819386620a1c14093f703260c6a24dc347118510ae24d85d1085610a47a045d1a12610bc7a1449b9e8a428c2169094860f16cc35c874885b71d1c32c874485ab16cc32e424785a60cf44a28f7f1ae9077638385e9241d0766123853317bd043e37486ed22a1027e43581d9019e03b40cf4079866201e4a318083861e22fa03cc33100f233646708083234a336c3e38b5a810701e4670833119be020c388928d06be1a041848c610ba20ad41a881e11591020e03c809f133e15ac0418f0f1591027e5ee88c91591020e66b8cdf1986129424190f680f30cc404f82d500f21c4435193ff251a22b42db83310cee24b449d818f05b6430a03cc09f05aa0cc403c808303b64b7c1a8810f1156070437383071259043e19880a58d9a1d22041c33128c6020c16582c709ba079c3a287490dce16ec18b9143031e00a499e408386a207ac0f3874901061b4a03cc331013e4694a3180790a5207bc1a880e30b66490c3a4929503b901e604f8331234a0b54087805d28c607bc96f835104520b2c1618d1501c616cc96d925124861d24871908100f21bc40528275252a4c4c00c89a315a2126c4a18fa52196347a24dce5f0466126a071c2cb01c5043e02e87131e9a4f1408785b3031d1b3e367874885ab) (q (ReplayFast.packedGroup 6 0x150e33d85428d9f038c9e485b30d9d150e3398aa90ab6150c1cb898c8a8719ec36089630fae4d2423584a9016602e407980f90fa604a409086e10b1207bc2ad866d1e2a27fc806854306a2173464a831f260a1c84926839310f6499c3e8823129162f6278ac6c112c64d2423584a9017203cc07c82511e23229c53c4eff86621c449ff928d0b6e01fa77eca970a7a2a8277dc7111f85282e2d980ce8da7070406742c194160b04369426f84de24da77cc54b22d53bbe7638bd89dd703b414543fd84160ff40344ee79ba237ec71b87551ac1184601280270c213b961d187f100d13b862a492f89db711b4235874893733d8c4dc4ed99ac237ec2038e369daf2e845c991e51751232646493789dab2a8454f804115390dae899836a8d5b1abc35680ce9d9f363c2418d2e92eb0cdc4ba4eb995122a1c540825714fd2b9e203849695cb3ae457284bb15cd3b2e9c18f909d93304c611852b1879320637b8c80892f0e6c24b94b09d8f3eac92c94b09d870afc1a48ebf897217c2756cead19053af686a8d9a9d5b3ab46494eb9896a12cc57b4eb79d6e324c3808cb69d6f1c0c3828dd89d6741b46c74eb19bbe388c2958da89d5b14ac6544eab8a56320a1cfc39f17562e542958b86860f03240658339060d3a9e6c983811aad368e7d284e0980b30144444d3f890234fa061cea7018535d66ec8da30a563872267c4cf1ae91d761c0875c832b06547ce85f0816b1b9498386e30b4e160405a8663042535ee1bd837f15b9290e6bd852f0a7633ba2cac6f50df2290a232c4650b2a04e26ddc0c927dd36be68f8cd1080e33f26d0c0cd04a52076234881c9b3f111c33f4a658312134420d8586938729946d08d9e934f039c9754991934e26444e14a659b5e29946d54a5994b236ea3f8c7f11d5643241ec90c09d570f7c1ea90da9d4f3a9c6cd837b06fe3582753c37d06fe34ca73ed1071cf93a4671185931bbd3a262c48f769d0b3f848594e77a40a37f24b4c96906952d463418b509c3f46642c149659b3245e46fc463f92ca39dc31f4a5994b2380c2c58dda9b77296470f4bf19b763e5c84d858b1bcd14960248524878b0df41bf8bf084930f14124469d8be217ac07c86d108d612a2151c2a30ff916ae2d785ab09b9182e34e92fa87cb182c0eccec303b200ba1f1ce8507ca0f8c1ef8f1a87cb3c1c1f290c89cf339e45b04e85a19e43dc1f08f209cfb348c66884831a0d39e62c98b6c9cef105c06747ab854a0b323d4c7ab0f5139d68549099085e3d2268bd1f7263a0d42494c9291bbe36a42968d1e90d321a48d8834c933b037414882bb0f8a1d9c3d7899c881309dc2044d0988d23faa483c90720ba442c68449b7a75a4de23d5c7ab1a2d194678a8ed90ca23c9a34ec69d136d398623585ea803b3f9c00e8e609ce703e493f4e71a1ce435c32890669cdb42a477a83e12131398e6e88dfb0b3238fa431c68510c51a7e82c8e630d3e3bba1edcef521520f6c8504e6796f2101c5d14d179a2e3492732c47f1add398e84883d31dd5397e88b8ed69cbb03dc2554e5b854e1ae26bfc15b26cd35f61bf944d14711ea63d48d20907b20f47c8475f824e35fa1b0c4c51afa0d842c3459fa632167c3af48bb9176510a4efc68513be25721d0d17d074118be36d84e0851f06243174283851e0a0a72cc4831f22297c3e186cb08ca0a540d391bc890b12148d94931926221ea4b5c5fd0d2a25aa4efc9df0d89394e6ce852f1ba535ee6bd853519bd26be25d8ed2929726bc4a54e4f84c24192719c127253e36944604db98d0a4e5a6d2c2d904d60c749de81089aff078c0cf80991e76403c2ad93cf09e50e860f181270ab63f3c0cc84f326260e8487592a29afb13148b986b49aef0dc408b84f2891f123c3624d75a2ba418a6a9c4871e7d34fe2438d528cb3170432c4d1b87ae3bd2652c55b1949181e302860691870a8c461433b86763a42320c7150c8116b638885ac806b4e5401a42578a72095a689c6f72159342e37d8efe92234dbc488460f8c1e3af2489c02b122519860348d1285df1bf41774547852219820d5c70b0a8d040e0d58102913b0324844429981ba22720ffc29903fd0c0ea31830286cb0d948b64789a8c61e2234dd4630d35007e380801e99cf426485083d321510d961b28f930a7a30224bcc9790a7214cc5724ce186f6206c9018db4821f1b940874cdd99ba33cc2978ce299bb14d429d8d7e86830d044558f9e99af0cc44754cc38c7a47aa65cc557194a510225bc4b711ed32b68bc92d12492524a2c7c6852105060e05b8182871f27a41c7858e99570a94a344ca5824e45ac646c3f50fa532262b281e308864b240cc931302e219ec073451d8a8a1472640c6f9169931fe2b291f898d707bc2214c6786623e7a533cc6714ce31ea633c5390a6631e2630c1ef02f12f869db83508aa7154c90a4b7d9b3214bc6e74b6f8dee1be46454b518d0a38ca582c54525f12b4e25b8a758abe13b42af9011118125b67f2896c94df1be437a8cac94db14e42998d7894cf14bc644497d92fa14e48b34a61816e0ce40eb8e8506a207040524413a35e104a502c6f5140929667b2858d1d65294e25a937486f3154c1bc4a479b4a14e470f4a43994a14e463f4a2b995614e46424a27838e070c28f4a238abe4c124f4c71513d1281637b86f9191924562d189149287) (ReplayFast.packedGroup 6 0x135e0968aa2881f5294551401180221adc2078b4914f22cfc59b917d146e23ec59d8b45167a14cc2418948881f04b435b801109ae103c10e8c3f17b2300c37c8721155a21f44428a371f1e25cc41d8c5b022e0dc41be84f325fe2fbc29485451d821f0a207c12d0d6e004426b91f310fa1bcc29f8bf7043a3e3c4b99237022e0dc436d92ff09e22fd437692b687cf14f4a22847f06fa30ec2c685930862103c1f3453f825a1adc00884d723e615d4442883b0a7e28dc3ce48fb898a060c0c48e1e8f3b45f4093935903c2039c0cc93fb26263b7c0b888a70abe074a29fc57523e621f429f85290a6608747c78973022e0dc497c8a9c8a7f47cc43e88410a7e2a5c2af8f888a7f0df429f4575a3e621f43e4884113f22f3430e8fbb06e20df408b84f325fe13c45f18545184e1bb47548c1889af30d4551917d024e078460d93fb03324dfc614404397122eb412b8b7a802304b461c86b7025a00446248c3f1806095c60a4011825a1adc26b812d06e607841b991f310fa221441d8825101e2104379804311f62fdc48e8919043a48dc29c8f8f0bf217ec08b811b02324fec0088bf50f3a32b2021d1f310f6445c43e882510821bcc6048bc7124a248410e92371f1e187436d85f90bf6045c02193fb180e1634994857506464f5a47dc8fb070227e430e4373a3e621f4420837289af2a8c8f988851076220c3ad84d7186a24f45fc89391cb228d462246b78d6e04b461c8943169130e65a48b39a3e621f45a088e190822cdc59c828387020a0a35bc6b71872156c4708aac98731adc0968c49043a2f646018c150df22f561c093348d6f250c35b49898ab6238235bc12d0d6d1efe25c8c388d6f1adc3df83c5a3e621f41e288410de625bc2b28c7f00d611ec18f91eb056a0d8c608898917fd2f4e1c0861c878b21041e2898917b614ec9dc43c597ba08741e2861c93130e0410e861c8f7f1adc6058bf923e621f440786f313122f944b7856518fe31143df806a931314ec1bd881b2406306c7978c288d6f47cc43e884115460dce1b986b70c39229e29e944487d3258c2ad897707d20d0c453497787ea058427949438ab64d242c4924d063e0fa6470934912c611ac0f7946306a21a7407c86d11306185418d831707d20b6453a48e1824e22bc47087d2855f0944157834c91c3039c0b092c8914f413445340fb894201d407d42b385660d42461c20b02da339a3c0c4dd1285135e26b8c348a7f0dcc30e405b8132016a245c0d909150fb673085f08753130c2a488e086ab155c75f41fda6ba12e477c412d83fa0cac0fe853f03fa0cac1d48989025905e68ed8f4d26aa360a096c1fd061204b4339867b069a4d5c266412d83fa0c241d4866d025a05e433994a90cf60fb41a687811186516435d4179825a07f418491db26aa0bf40aa834e825b07f4184866d025a1c5c33d8354825b07f4339866d12ee0c2450d91db26aa050417e813d0cf60a84a2c945510c23a2c00c812d02f125de87281fc82170c240f7810a8c4f0c2409381e126b2039c0bc43a983fa529433d86270c0a19b41d481fc8a4b07bc0a28bd50a9e14940bb46278cf62f4c33681fd12ee07f43368bd30c4e24d4339830905a60cac8ed8f4d25a651542268029005a05040c794590b96107c9524d83837a0bf2313c67b0c4d25de19a8713105e0a9c339854092bf1c4c475462797a619b40fe91db28aa5274304862687531c5c169832b23b63d344af844d25120ea44bb4bd397a607f46c0c32b0699315e184938e984307bc184834a97ab07bc2a7814502e52f4e18481fc8a8739aca5041fd8cf619b42a1805f0cf6150c33987c70cda19cc2a181e903fa2f545e983cf17b107f633d81fd0a8627fe336805e83fb19ec33985430f8e19b433981fd168a2d0c78a8b4883fb07f42a1866d134f19ec02f41fd8a860e8433d81fc931b36046c494a11b0523ce32e93f690db065c13c835083fb19b42a1805f11e614a48b5847b13fe275421085890ce61f1c9ae86f90e4221f443d88250fa226346108363056a47ac18f832d291601ac0fe886d1806101c62b498d98a62ffc6088a53185d23ce2a186730cda017c3e389ff03d21be438f887d101e20944798371131a308477e84b525b217cc313498d98a62ffc608898d185d23ce78d88f28f8f07a44d393f728b21f1a78dcc2124063bf660a8f15181d30866168f15186527fe02f81e90312066c02792cf25ea475c1ce916a91e730449018c2e91db18e447647c7a6ba07a49fb87c726c20a8447949a783d20cc49fb869d13424b2444580eb21860b344cac6e726c12636a518c2122f123fe0b189a68a8719cc2a148b58a9e23fa2a1c5430cf62aa22a1c5430cf62a522a1cefd116a19b42a1867b154d150e37c872110fa26344418851104a150ca588f1513fe2c9c9e1805d15ca51e44ca49ff931a3c54336867b13fe2ab278ac1ef079d26364c68543116526364c68efd8cf62a624c6c6f90e420b4443d87d10e4e221441d88830eb619ec00086e1154122ce33d8a9a8dc314e472c45438cf622cc2a186e1072e263455c85330c3e2f224c6c8b50dc20e5ca54866d0ce6150c33d8aa715523b1c4c948b58cf629e2459c67b0a861b841cb866d152a52a42af84eb09624b644c985fd154d1b8633d86730a863bf45548725110a20ec441875b154222cc45a8e591531)))) (q (q (ReplayFast.packedGroup 6 0x8741b985f726f23a8c8908847109214a436c86f7100e1f3c172811709e64ab49788371213e379495a8dc886e728dc10e8e251c92120c8c9811722fa07846f093fb00823822021ce19024e45f40f0918127f6374c0bd89ec8023022c31380070022010c10e83731ab234d46b685391edd0dce10e813b0bee3a8c890897d0df228ac119c32b05a6449209dce2504ae36aa008c007011600440968d63149a293c70c8d9d0a721c9444188850eb620ec33b8e591c7904c60458627000e2a4c09681311642087492b8b17165a2c9c5c685f716063a8c890853d0df22b6c0fb8ac482632b8c0988b2081170dcc045812d11a60042045c37326ba04ec31380070022022c5bd8b891776280c42388151e3e08cc5cb85290a7622bc4ea8b6d0b5e152a045c37303d204ec3138007043a022c6b685f722421be49ee8c76811707a40458dab0bee4de48c99121107e045c36b882327f606648918d8881170e041418ea10c3a21f429488490e4245ac3e786d908f60b944f8811701164b221b9c13b0c4e001c1b98a93043a2cb42fb91932242045c37b937b16050dce09d8007152608745718af507024cd437c81ef27ba2b1209dc007002204b409d88d3000e04b46b18d9d0022189c09d8e390cee38f41b982b5070a476c65a86f906c611ec2408c7f0cc10e166b18d9d0aea0dce52891eb23ae36cc65a8fab10fa20941b9817b0312528c6fe4373812a1f9431e916b08d6275209dc12d164104c657a8257162d001e1b98919081e0044096867102620e148f9887d104a21040f0812723024d6452a93fb02f6022c04c8007091e234410e937914224d8c6aa4007a2fa47cc441875b10fa08bc37980070bee4ccc91b813b1dad001e8be812723e6221441d88830eb61fd443e8825100221041c383e7078a3e44241868108760dc4a20800703a6183c3d443e79b862f9c6f643879c4237748f28e04870b47cc442883b10fa20940f0812722fa4fec4b68a1d236a1a14709825f9aba373429987c282632464008840f0ce20dcc1f38119a3e6221441d887d104a203c42086f303c204c4247821d246e4de430e8f8f0bf217ec6aa8d2f137e26f41c3811709b604649fd874f11a21e6c6564131a3e6220c3ad887d10821bcc14186b7026217dca508cbc826347cc43e884105061adc442883b1002220c3fa83c50eb61ed43798b831b4e276c4ec8ecf043a48dc7c88e590c3a3e3c2f98681138614cc1c281171af24fec2cd898d04621634893825f026249321f3c12d0ce207841f381e1025a19c48f988851076220c3ad887d1002121437083cf08c912166c58d992942365a232d1f3110a20ec3798e15148a29043d68539249a28742ed914f08ca0a7c0d284848dc338d447086e08f5b162470a87ad1ab51b8671a8e13147a1b821b9c40f002204b41b988d399721d7a1b9c37312320044207867123e621f442088d3091e08749bc861d1ad234bca0185651189234e008840f03d24f741b9812d123219c48f9887d0506234c14392c9022e3e3c10e8b831e2a2e12469c87d108247ac8eb831f00d615940b281d307460df47ba82e30c390dce09689190022103c33881e907ce04b448c8011081e19c446981e927ba47cc441875b10fa20944078373056a0a1c0cd817b234e23141e786cb0aca1204686437383d247ac8eb831f00d614a42b287e50a9e074c0bd8ce106e6469a469d35d03d24fec0c4819b024a0254143803523d6169431e48d19a963c145b846b79b1e3c145bf440f92321adc8f9887d10820044207892f0d6e004448c840f23e623bc441875b0ce224744688a8729422a32468d1f3110a20ec441875b10fa210410e8f050c3a3e3c46888d316260dc408b8e591dc214cc57f48efa3e621f4420812d1d7208749bc861d11de0e0449248ef8ce22bba207d1f311061d6c0968add0ce2103a247d1f310f6445c441875b0de62ddc5ba88f111de0b241d888f90d0a123a49cc37106fa045c8c88ad4923b1bcc5478e9916510a0e42082828d6f07bc00886b72692258c2c4924d063e0d4415f827b0a0a0c6a35bc91d23e621f442080110d6e24be53f821d26f224963388ade8d6f247448c91f310fa210400886710d6e3c54490caef151a0e0410e8972923b2464008812d0ce22c6c78a8b1c923319dc00848fb8df232122a5c54b03fa3b0c19691ea91c328b495f89be8f3b38846b482571b4d1ade5948a0315e1189e33880108aeb0afc0f482792592066c189841502ca47e428289d482771a1409d453f84c2233a207cb11163a528458d43e79aba0f3c6af4373879e365a008c373002252945564233870242e41194373881e004437983730a7e15d41f38b3717ee48dc2f98f4d13c6510c0bd862687cf15d429f91f3110a20ec44187f510fa200442086b7167e0f141f38b348d6f15d48f9887d108208747c7861d022e0dc41be92ff09e21bb426183e7125d15d62ba8a788c4f2fd48f28bf28aeb08748f9887d10821bcc8908f8f0c3a17cc1699443022e0dc454e92ff1d522a7a29fc989153229e48f9887d108208747c7861d022e0dc41be9191152d0f9e2af8626878b45641f34373802247cc43e840f025a0dcc1e288e123e621f441288410de6087491b861d0db614fc1c08bf705a6278c4f58bf48a7f30247a689e302f64d8c60343c5881e04b41b983c51671103e008812d081d) (ReplayFast.packedGroup 6 0x8a40034041808219f41fe864d081e2ab44968eff01c61bdc37c8bc881c70ff4071840f155a19344968eff0bee1c84999912110fa0dc416e87b308462a7425d8a9e88470cc420cd2ff13424c12071c0410cfa108c20c83fd153617dc54a86f905a2038c5508a9d0a724ffc96c85b7096a2a7a20cc0410cfa108c198946300824f0c02e83fd0bee10643928f6f152a2b9443e82dd0df21eca211c3fd081e2b142fb86f90c2627f489043fd808219f41fe44198a5216b46358bc4882309a4067440f808219f420791f311061d6c43e822f10820ff42fb937915521a141d886570d8a039478287b087fb0ff4553440f8cea01021fec66f0083184c02043878b262bda156d1211d461be4515402b8056063a141ca0f220620fa020c041050601043388a9885072ac437c8007042a44842fb8ade84af3cd400340418082095c003821505060ab437c9257070e1c8489088830bee1d6c5968b2316261c3c19891a50e8a40bc5944387800e0854020825705060ab437c872110fa3e3c4b9811706e20df497f83fd160a3cd41c342ad800e08545628ab924ae2af454a870f066219c48d28745157e2b0434082ad26f10a0e003821505061be41f48721224221f42fb8f8f127225ca141c215158a4e4455a86f705064ce455f42838ce22a5212bc007042a0a0c208840f04ad104637c8721224221f42fb89208507001c10a8411000e085414182579566095c55c4411881e0a0e37c925708221c8443e828302ea2bb2208cbd515e9103e5628ab30702187442393c3102a3c7c55a40418de6001c10a83e923e6448443e86db0bee21043e48825157e18747dd828306e20df408b8aef15aa4bfc582919116162bfc589804108524eba1f4c3e9000d0e1e338838687fb19c454b43e98ce208a2177d1170fa20bba1f3d10523190f161c084e0877b01a4669438795423b542418aa8870b1f0c6ae437386fa336a19bc55b0d7a245a085c10b0a4a4e3a0bac33102e90bee06e876a85ef03cc25442d5804e18fa133c4f51a2500862638020834b217c64441838dda2562092c3bd09ed0416059899a816b108c4cf409f80be2aa2021d35d09bd008e37e9046802310fc7984007800e004402280070662001c09680110086008c7de82c5057e02d40828125013e1a0415a946303061c3c7cf86b1093619642e2894503020b3c18d918110da098408b81a50dee1be45b78a6718f24eec64041a592661c846e2887d101e08bc4b294bd0f39060e00380110086008c7de82bf016a041435c8479026309ec8404125a06e0624970907d11720c6a04fcfbd057e4d7426f85650ab6027c03483a30f261f0423b88c2820b001c00880231f7a1d14373827b062d02d63388022813f10642d982fa8047010c00380110046027c1988fbd26ae0a9c4c187c1059a03ac036805e813f001c1988023000e1aac021868100223ef415a809f04ce24cc5a2409f825a001c008804300461abc7de82cd01d64d649ab89830f8201b415a86ab0d02027c36a86f914de165417b8ea2813f24cc6228c4d0bea48da036d16b13424b22011c0070022010c011806d0662001a036cfbd251a1d244c194590f8e1712011c043025a19fc0038331000e04b4008804300463ef4a2c934f0e8a1c3c371874910f207849af806d02c2049c0b28c0526063b92036c19f0332222c7b186688047060c9ae85a700da008c3a481870dca1b9c8268337082202d4092809e808719dc0218a350021010e00381050023001c03381a5000e010c008833114f61be41688721110621ec543875b0fa21c9c5478a7f11620e147c885330d024a345414011834a001c00883310ce2010c098821d24ae0e1c1b98ab9157e2af45588f050e1e210416a43738df23eac91b88830bee1d6c5898b2306e62b7a1c3cb2924962b02098c12d0ce20cc45888b1b15ba2aec58e8fab1d8e220c0988b1886e71c3c76542d590ca3b2a021c1a50022001c09682d506e60cc40219463278601743388387056a3204340893317422d4c5bb8b93176e17dc506432792ee258a16ac3c5034a0044003812d0662010c33882bf064e087416a85410d724a5480e873b08ee0d249a4928b0bde01a41d188c285ab0cc4a3182d4878b04b40038011034a0dca1c3c7490b6216cc32e921c86e70cc402194632786017415a83270d0219c45b789331abe32c46e78df91c6a28342fe8e2f05ab3e9c16a8c66864f0cc4a3186711f7e1d2418385b10cb9069633b8011800e0044033ca1b0999004626b80070022019c53c8331043a495c54a8aa91f562a8454c8aa5110604c6387875b1d95019e00884d7000e29e4198866b234a087492b8992802329e40038043066204b4045813102ea3454a2c898328c6173c26b872f00220a9c356886103e208748048ebb203e3f6c14d81a5064e4c3c786401181160cc4098817500865164008874907d2019a098c33100ba24b40218983031e00a400b802b28aa1a6a071c52f0919022e19894630086038c49f86ce80870cc490e401180ba4f0c19887490e8a16cc3738317228609c40c781ef11fa00ac91d835101e249bc07c83fc800f04b40038627011604c4008804306e62dec4e28d591ada08742fb8b8d24ae48dc7518d431ace1be429488bb18ed0dce51b8373121e242c5d68bbf070a14cc8be8b96870b1c9444188850eb620ec72c4373946e)) (q (ReplayFast.packedGroup 6 0x313c8f581e9050e066a3ebc6fd0d0a4112245d0a9267642942458f488f7b164c3de90828f8f48040474573897615ca27cc6f509f246e23daccbf008232c2384c59900bd1a5e3e084790bd9166633582f48a8f19cc17a4227932e089a17ad1db04e2274c184832b05e9130634c8c4685eb0d3416681eb27b90926195830902f107664c18a72804f009c12481d885070bd469184c10505138e2cc820e85eb395469282f51a0a138c2608d0f15ae45dc10791e91126203c34b8ccf22de151a34bcad709820cfc68742f595ae1304687833f283a31b417a86968d4307a48b589d50d3a11ac3eb921b06a218f40c480ed03351a5e2608d0f1a3a17dc72a8d250dfe0b445f58f010982343c72a89a5041e1a5c294855919be34c4a1d469783d245ac4ea869d08d61f5c90d83510c7a062404a44e397d6138c3388d1c89c73954692941d18da2b5c18f84e30636062467d817b0982343c19f8ccf05a21bfc2fb84070c0a083c34b84b50356337a34bd11f11e9181625d859924ed138e2608d0f1caa3494a0e8c6d15ae0cfc667831f16d2087416886ff04c209b468e84e30a8f20e466f44e38bee1f8441f88530ea24aac25a8405001a33ea260c67b17d510a633888ea85070a0c17ac67117d50a0e0348d250de624ec6874231842a001a107cbdf041e19ec674420f841e184c0348cf319d617d41188ced16ba087430b883f109625ac63182d3050508c65ae821d046219ac67742318c2601a4679820f19d6138c14b8239283a318a107cbdf041e19c4676420f8f6a33a40348cf305ea33bc5ae8acb067e331410e82310d02083c4db850d18c6101420384290dfe0b4467290b70962251a17ac7b500d233cc67482310d021a84676929319e21bcc02091190e420c7c43e822f297a098434b42318a8e2d74118867717bd08c66778ced04620ae415b8bdf05ea318c168867b19d201a42fb821d1e0a33cc41f88450d0a1bfc565911710de1ccc4db84b10ade16249708ce485eb262c4c382e7105e33cc342941d19e247cc88c8a1d110606cc3ad84c10d89083e10e820f119108c66768cef046220bc67983b1283a33c2118cced19de08c47288cf30d0a0ec43638cf110ca1c244208f0519d21814321423198c633bc11887c719e601a438782f50e8a33c418f89311f551f1e67686850d8e21944208f0519d21ed633d8bde89c701a46798cf10d82074c17391f311061d6c271868519da151e3388bde89c7262c4c384e284470894111802e86830d0498d424383ea151c12a82428a4b286c29247b1843a2cd23d6ce01193e08e45d1476b8ed625b46e9460b87c649ec305479d8bee44748c488268f370df49cb93a50c391df61c08f168a2b049c41b45138a26146489945118a2a1444899477799ba4b92229c453085221d23bac51726251dae4b68e768e4f06e40dd89ac86d30f8c1b4860a855736ec0c782aa8df7413438d91748dc70f2c84e46e185d2170c5f88e848db311e43be46d78c9e39b236aced923150e1e2c683868d7b16248a946b79a7e120c66445738b1615ca085c1ef0a9e22bc08546b180be2ab2357c67902591aae8d683ca8d2b164c32fc5d90cbe3c22334c6610b1a33da320c2e91fc2423219bd1f505f9042e085833712c505e60bc87170bd118fe117881e8a6f14ac29b8b5c841328e410488128c7708745a14627843a2d12141c69505064c3446443fb941e1a2c1fd8297107e210414d911710ca3c2436286c70b2e0fda24cc399093104ae095805709e10e66095839909e1183e2ac918e8bf70df43fb91588bf316948aa91628b5f14b42d745c5890222da2d9c4870045165625283a30ad6165200fc01f1aa516be2598701270d16b629b86fb0766164c3bb401f92b6007a1d2c47f0749167e6b883811b611656061899f0aea43121b9c61319960e041b945759cfa389c7328d22867b0b4c19e92d68a973a447254541828a20bc19a91a31e523d7c63988868a4b0b4c2cf44f787664092270c67d050a001a26fc14507860b5c7da84cb1ebe202c32044d784d65232043c087227d126631d8498891f078c915448d807a035492e443f94da3aca08fc185023e0662211c3c7243e11d474a43e98662251411092db0eea1d12194c47508ee1d2216ec5bb0d624f52156c66f00bd06a623281a8823317544fc4041823219f4194804082330104309800701c6046415683311f7a518c16282bf04ee430c840831b0dce070432c81890e450ab608c8613000e01040f489970456081410190c28277108c15f80428233001c10a813b0a5204641568041224245f464a42ad8daa1c8443e8f8f1aee25ca08cc2dd087e0fa4003821500820ab42fb8118855b27ec156443f8276184c0038465042a038c16e804103d2265c11582030ce2184c020852913aa45ac235935d087e14ec0e98485894224da21fc041087e44842fb8dab118a369a21fc6f311f50fa630983e88277184c003821501c60b74392887d10824de47c781170c3a0dc409d92ff09e21bb42618671087e35b44688ea91a7910fe1b880410c260df4a2081d282770b7421f8007042a184c071872510fa21049bc80410ce2046608c813a88cb00b4747443f8c26001c020821501c61c9443e8f8f022e0a24964442383d24fda207c8851076220c3ad887d10024afc72c43fd892a18f209dc13b1ad90b7633b861301c7) (q (ReplayFast.packedGroup 6 0x7a45a2867b175e4f74020435b8ce22d12123d41d177907763078a7d061607741238c17075a078c23584210302062490d424783ba2db4307820f14fa0c2c5b08e79048e47a444c883b166a0c3c41c81e10cfa50845ad8b59050614dc3e1424794fa0c2c18f8a1683bb183c53e830b03ba2d2c395824683bb14fc5b3830b14fa19845ac80690c1e083c9498b650bfa19a40ee867316be0d6c506466980d214fc4d38a7c8cc30cfc33c80a88c1f45dc18545599e560e9a29fc67116690c2e29f830b015114fe5b5853f000e0854309804100d22db437991210b3217dc5b3453f8cfa2cd2185c67b166902a65f28677015106ae4eb818e815306ac63480a9283a3442054c30b19b206ac634866100d21bcc390853f19ee12d418482d3118a02a47e589068a7f06ac63489e315a10c2e0d58c690cc20a0c307855906163444379872110fa21ec11791170b32476c29f8d0c8ab306ac63486610506083c37e85591a221c8443d8885222e20ec33488c51a0119a633085930a66163c3e189011a19183e0d58c6900d233dc35b86690d42170c3078d108cd31adc2c481ab18d20c2c3348d1086170c2c8cf4669835631a43308283143a1a1433446b7835631a42ac8d110f4e1a8633086f3050606ac634872110f6445c1078a490cd3166468645598356507463441ab8356162417381d31a222b442ac83ad1a011566334866083572b4417381d31a2201a435b8d010d4215644ea916b08d607a421081890302486c0d5844727e11a8635b8d0105ce1a8418f81d31a220c3c20a46a199b21adc68082e703a63444330899900d2461c449882517ca19c433e8d0d1992294c67b8f2f0ace1a8235bc5cf05ce074c68882831e1e1adc41988d110723362419c661050617644198be5222e253c3388d0c91a314ac8bb820e8cd3164c1078589266219a2462c6610506166468683cf03d22b4245ecd85195122ee3368228849b50a412646b3a8720d440dd86b291734f8c3aa48b7856a0c7c7de48b185e21f4441f441da8462104432883f222e1a2c5098fdd1e1210743634887843a21045074879847240fc157cd15055d169e62a868318b107762d393770ace077243ac4b3182521c634287bc90df08745d14861884e001a429c4f31382017a35ed16b13aa11ec35e4847a30a45ba411cd1f0766377a40ac2391975138e67e84e31a4d16be16885ae90170cbc1a847f78c7a0c5a3fac4c12039031e063831c8fd716d499844218336013c07684208f7f071c7d6457f8afe44523d5c269065a0c6a085c30902151e5633d866d013d191e49a80408a0f46b4908893689f3166402041ad863e06b21a0c6851d390aa64a58c6b08250a4ea2c864684ab0d2c4b48149055108b621f8eb084433bdc12c907880130954604867716fe31ec1498d8d045a362c2fa8221001239a4383883f10960cc49c18ff085274a4c1104255a83a088611682211b1508b633d8c08844308840208d928443364c60489d3044213f457442219b1e0b9c4e589cf1b2208846ca91f307621a144418a1d22321d6c1494221981227444178335117a1c4c57482d30442335c1a08792801336346ca89cb139e364434580091b26495c88c8f7723e650bc27c81b311060a4412a822c80132dfc10e8d8d0a0e0a5c185800918f5191e166864724e11e1e128870f0ff91d7e72d8fbc8cb7017c555425ba11a3c9c12d90308c930d4c3d5834e837f06fc8a34631a0a243fc31890da8afb434c7ad842d21e5148623c87410d7d129e2f284a68843112c7aa92f487cb15f421041158cee039a089c36708de44c489e8113015e45940c7411386ce11bc89e91cb226202240148017022a044c29083e51d0d0dce11b913b0469003e46587710f0e036426d8891001e0dca2f7c5172261140607f85010f2a1922229c0ff0c9100e601c887108a512e683485ee895b11e406743b78fd61e2c1db800f026d0e2621391ba83534dac0d44373885e0e22175d26b1369093617490b4838b131401087910f1105e66278677164a07841268c4f02f20afc1a84179849a390c627865b0ce20ba40e280b7019606040eb87f51c3a02746b284ab090605e20e2cc4f0ce239040e28a5d05d612e463f42eb85d61bb432d8e451c8638743af840510150bae627867d1aca09347bf8e01063205ec32d8e45038a390c52e84070aee1efc3af41c5849a390c6278d1906e6032c0c083190fea0c6c3738e1d095a09b424386b90e8a05e6627824d03020c6c1368179221a1fd470e83190dda32dc7228fe120a642ec1758fc1038a4b8487e858d1c010dce62783730ce239021b9c65b1c8a1fdc627875f0cfa0dca3afce45049a390c6278a5d1c3a23547008f7f03121bb404a8e1f25c216d406743739c8634646b28481189e19ec718875f06e63c5a32dc7f7049a05e465b82d1189e19c472088eb0dce1bc41da8711218638046ec82610976196c2fb88148fef093462784050ce200347208e01080e1fda126cc4f049a205633d8e309017313c4a38e0111b61fde33e8d64849b313c3388e43066239140bc8cb70dfe0c7c72082c911262104126462f8976324217fc61b102a18ba126cf05176905e618491db06564d5419b93dd0b32476c9aa8d8108120cac9cc82fd176a093438c81e102aa05440bc9019255a35d2126d1db189e09ac13482d306560c2412682fe8feb) (ReplayFast.packedGroup 6 0x498409288c10c7209ac6d28743027e1fa40a4814b065a0d4c0d482c525221f549f241a98cba0d4a09fca63209a084a03ac545010e289c1c6839709863e648be80750e2a0b5c28e9133027e244489a85c926f636941154075872e01d404084c31f3245f411589d7037d01d62a281b9010e289c1c683970986498409081a90dce4dac0e1815b00ea052c28f891f038e0a941a941c7819e4a4471941c3872e130c2a2808702424dac0d486e70372498420081c30a3e05dc2a885e50cee18da0e1c39709863e641158545071a144c7fc8e328373021c2a284c322ae053486f838d072e130c1b5870b241a1514043831f1f3245f4930812502c2053420093690a3e11ac0e185890a42148c0f982031e6a38cc48a84ab01a206e47f086411e4e417c83782590f7106e6020924d1641021e1c6854524c2421c1f781b9010e0e5c93084c31f32421c9b481c30052081428882030419070e2618a74810f0fbc1e19261024a001c0e18025017e021c1299373068639ec48441c3877e070c1e186bf09863e6456983bf07860e5c93084c31f3241241c686390582001c1f7908706e20494014826b063a228c9b98e8302f23f840008ee9120a01645e08bb1083a2d520e1d26107de421c1c68545037306e40e381c3254a17fc7198170828b303411541258ce20f34261814507960b5c38c82d305fe0e0c1848124879b152493c43cb8cfa0bfc471848911b10e0e30886ee8667434487d83e11e450bfe16993d3147e05142a4860685e30ba487f42ef89ae017a176c1d706a106ee0dd84ac84cf310c1338de6837f081410181be85cb13d403d85930b89094631e831884770944066823a857308745fc42ab80c62062154c35127ee25fa14fc21d07020b943e587cd108a0bfa12ac21d18350826039864f07c5002e11c82d10e0617d410e8e69107e21243e8884b0f6e0bb417886351d0209740d7829f0d1a0ae400541c587960f340168da081e303c41a941a58a6216ca0c1c807109d01f61bf820880ab0154022934903de01f4064880b03820cbc2708ed080fb14a4022805512c614dc9a4846b00fa1a843e98129030607bc90d810927ee13844964183a6de4c1422380070c4a08a423283a704fe121203ec055008a4d244b181ef28ae10cc05e936f24350156022807d0a5e01540f781831b2e4f7429782a9034a394c0f78c7d23e60b44003887b05de08a418f83cf25be2df20d2c2a90a52001c114813b15d5060e323804480fb011403e81e300aa14a445783090082252c1548dcd17a2001c5be8229079e04ec729407d80aa01140f793dd00822bea02ac0550556015429788b280ab01f4022852923f231ac9ae81a50926128400380550cf6141a03ec07d008a14a4339871d12521ddc3868a4281af1a1435e407d8cf62f14022935d008a078c221812d0a520e0c0f185f1094217ac2d8867b034a46b402a826f10b9011603e8045082619ec06b404580fa25e4020807d087e17dc38e804512fa1bcc91b839e80fb14a40e28041066614cc0c18255024e01f49ac8853066f0a240034255838a010419985331622060e1998533038a0cdc16885350dee14a435782150e4221f43e482e5022e4ab412a8acf072e060a12ac05f22f64e7c12a4333838a010429483331b7e27bc60c8af904aa45ea199c53d041e113419982ab8cf62a720c1d3eb09de1bb4264929f04460aac0c182032779113629e820f038a01042948dcd16de1c8443e8c1b101220948bd8127204e078450384b11b6a06648918d38866f13c488442558992131c11186ae849302a429e8708838b14a40e291db0656092402f935904f2098a124d2ad0491071618491db065607142268336838b0714003830923b60b4c13b8254838b14a4010832b05a60714719470da3e6220c43d875b222e277a384d43d015117162c58b0e89e313c45fd8ca889e301046518333157113965e7804117ad091e2988246818f0624063436d86fa17121adc84b1d01091e243869480b32a3c12388c500b1091e02c890311a62d4c169871307d22d1202cc247177e23441ad8bbd175e016408b91f310fa08c47c7435b80b20d6c0938b8486b72efc02c811706b62ea48bb830f14522e4a123c35b1e1d01663868a8f00b220e45de405986b601640208795175d0166386835b1752230c5bb870906da2e4c02c92ff1742162c3388bb70eaa209c43f8fb1048d0166384867b09ca0164115820323b513964618007048d0db64618b7705a61c34261836d25e21c64a21915709e22ef429485f305061c9443e884127822ebc272812c8e130d6c3848a8e91870d6c7878a8e8e1b230c5de835b170a2a3c38688e116a61c9443e882506b6278c7a6870905ea2e840bd8bb70cfa528c5bb4429857e10a2470c8c311a72ef41738041175e234633d8b4491872fec46148c5951e0cc450b48c3951e2e148bb8b9305060d6c5d48e55177e0e947878b7690671be4a3247f7a53e1fda1d2c37b0749129e2cc8ee281ef03dc25347f1940a3ada3d3c8c30fe109be05f826e8d6f05846bf46a182da25da334c2591339041605b81048c1f17d41c089c886b72a3c1ad8b850a6f329428a43ad861242ba1adc3ad177a0d6c8bb8b9286b70eb45de835b0a6e2eda29fc30f0ace22ba29bc4b3168a507433e867b16a62ddc5d782d10e0a0e042fb9387084314a443b43ad951e))))) (q (q (q (ReplayFast.packedGroup 6 0x40c9a6908f263a40fa07ec52909b60f54396883110c22b6207bc16901ee42bc1c883ea81bf11d423590a1001e42a206cc07700923dc46479099086a03647e98197020205a40a881e3215e13cc7d788910f061e2c07e84f50e5a267a06cc0cd00ee01247b88c8f2132005421a8f4900de428400790a90302119c85890a5085a01943b88eed03c23fb2032c7ef0f1e08d4857815908a63eba007c001191e42641ab806500ee01247b8922f203a00c421a8f49085e232c1e9877103ba003c3f390af071605647d7821701fe1d3a037c00108a242647a4846f08ee11d423490a5216a42c48548e7506b20364465876d0fb21f8c20687ed0626423c0d9921705560b9c3ab903e800b1ca4373870b283a21dc9c9800502aa053c989815906a63fb47b88fd31dea34540d08e7b0ce211f2002cbfb14ae28ec39486e70dca1c2c43b9393285219dc7d780051fda068c06e816f00de19c40dc824d0cfa33543d484a51cfe39b206ec43502c63d2499d876480df00141a99393283a34545fd8a3b0e521c2c33b867128520ba412682f30f52342436b400580023ebc0308a3b17f6507443b93930cee076c0af81691ee23bd407f82af207e01bc0028347211e518c14d9283035e19743c784510ef6037c8548d091d4a0bca037c87702d23ebc0af8f7101fe3bd40ed8a3b17f61ca43859393285219dc0dc867d1442129403780df215101be0008faf283a4e4c157806f207e0d1c32e908f12ce114414d81af0ea501be77a9393283a0abc81f866920ed00167c1867700b24e3c002903f01ba21dca0e8bfb06a607740af806f1ee241dc77a823f05f6477a06ec0051f06489c548406f96aa2d3ca14855516ae091c5a640058dea3e0c81f90771dea1c8406e829105760a6443e87c50f921d9c3d791df00de00147dd824082231c4c387904d0425042638880a5031d0246387870702f21b0411c81090e760242084c6e7062e09a4389871106324c4c96b80450426029438787490d72032c2288edb06520424088835102ce05ac039905708023e8c82584fb041d0446397834920b63e8c7f1904b1ece41440d885d50a01024610987130e0e1c44052870f28c605e411c81110dce1d2411d8259058a0b044f28279063222ac98988fd1372060432e832920823e8c80484e720be40048288f39035e086c347809085833a3418b42598e22029438380450e92084c387817906a2059c0b581ef03b63e147f783290ce2417c82584010d06208a11dc2bf243a188a109c7130e220114052870f0dca34543c3871b04760d44066874902a605ac0f7913682231c1c59740a5822219c40f981110cfa029402e8707008a1c3ca3186e50cf60834109835102ba059c0b58e5d255a094e444859484270afc16286b9019e16f43a4420d8b7628043a441f3822219f400386e704fe0c5a088c0a502221b9c7bf8aa8822304440f9805503e6017438786e713260ed418b8e4f154d07ce33788bb000d06de62c8c550bfa30f46118bd7107a007c11c82d118022fb4911894110e9044638383b515550296088835128c602942dd85bd09b9044638381e101eb19cc33a86770452001c5554045a8c60d3c1a68045041a04441a7834d01ea1b9c33d8437059904460f9804500ba1c3c38982af069e1c1c4b3815502a206dc0a390af0222275c73d839e841b0b0c36687490b7616720f9c0450dce3dfc389870715861c4c0f94045869e07bc02241f380822aea022c70f0e260abc81f834d056a1c1c37881f30b121d24340820d04263d7402282531266329a129c2531266386a129d3a31266016211ece11174e08e4651404584261c4c3878707055e40fc0f9820d008216243a4834f069a03d40e4946303b61ab4022867b047a0554857423d92ce32641d78c8a842707cc1a685890e920a9c1a780f528c60b3435389a2841b05e43d688bd0b1608320f9c70f0e260abc1a7870703e6094c5a3870f0e261c1c157903f04a60d3c0e481f3042608f411c8bd684a70d3c0e4870f0e260abc0f982130cce0d3c0e4870f0e260abc0f98213047a094c81f82391799094e1a7870f0e260abc0f981c90426199c59f423d8e1e1c1c0bc8c37075e30aa109c2af183a40fc59d82391791083664993a3172907ce389870f041a0104109823d03e6372a11ec1c90e1e1bc40f98dc123de19b402a42138e2608340e4870f0426199c64b8b99274637aa109c713041a01040e4870f075e19ec0f98e10841b1c1c387817903e707cc8588329225107ce858873b05e5071e4ba82dd019d070e50782391161060623586d2819303241978181101606640cd823d219a0c6a0dfc3310e921f049fb402b831e005c01541bd965e2cac3428b308373170c52c90b083530c242a0414984523d8209fc0950f560b52090c6ff10c503068be80bf8e224ffc19885b70b8216fca31889d0cba19640f593f680571a6c015831a80eb187c338854510ee45f493080bf000e01d41c6839706e2130c7cc812528c6186434d86390f1206f4130826b26fa3f444c0802f02f2133c33b86d505d23f847fb905f102a2ee205fc075071a0e5c2618f99129a1a6a03ac33100e9021e476802e80eb1514043807522ae4984003839707a2049427a8121004a02fc0608677253e1aec3758877263a2424827817912f6292c0058a70824304842a28a27071a0e5c2618f9922fa) (ReplayFast.packedGroup 6 0x10b41f18403158d056635783310c4a106203dc2e500f60e1c58140fd9722307433880fd1caa376c6ea81591b82264c33d8dcb043a4de44208afd10ca0cfc69d94a10cee375a0acca5b01fb03f46e5867b183903f60bc8041021621f44208b91043a4de42cc8dd481cb039422b80fc80170b4438182390016087478189bb038620fc27f835a829f3aac64941378f4a02c209ac7170cf60c24253410b826a1c94085805511be04d4392810b00aa1c8437a86f7067a307209ac10b23e61c8437b8c250e4a19c402a410b821604d49c8812523e645f45564135821604948f98135187e04dc09a810b024a1c948f9853d03ee2fba09bc1350216049439086f523e6314209ac7250a5206a208ec53d0011042e184810b0e4a14a439086f523e61c740d48eb509be291a015c71127fe24b41988efb00be22742e0818f254200aa000c00107f5044e00083f6820700041dd40b1800202c2080c0010ef103f6000877e81bf426468d90a081bb0e0410e829f0dba1b7c30d8f79078903660f78354809b395400f4031803e00c402680d91caa382a06cc01f00620134339806927d2034633b8c30811f24fc9fb404d809a023c51b8677153d023e339806917a219cc1989463099a0362037c3310cf6018a026c04d008237e433d8c2e809b2864266403f993237d49d18b9a8063007c01f80310662518c02684cd00de0194020867b160d0136026806f8cf601a2026c6c1066219c4037808f1db60ca4026890d27ee05ac0b38400809b1c4c020870f056a19ec0268df519323b1c6fb408f8dce430c811870f06621ae43a488ab1fdd01be037808f27ee24fc068867b01b206ac7a640d980822c1a068c67d000d023e1989463113a4b6c3a284790d020ad4162865d0cb20cec93a893280df0cc4a3186c100de4b6c3a284790cfa023c4ba86b30f2607049968006811f4b6c198874508f219c43af406f8662518c03e80410ce21b9c388870f21860154130867b1bee41946fa4031807e007c0188a1f19fa19c4703833100de2c34177807d193e0b4404786e50dce1bc4388870f218605e413085fd28ee215c42184390137157c24c408f86622c3450f92db0e8a11e426c849b0ba1020e41a88650bba072436482b527ed01f638982d307d101be58680658aca04ea026cb9f0d862e7201fc01f0062007c01f8c310662013433c8007153e018e33691eb03d21024a468226809b27fc54f403f803e30c4114800718523c4c020925718562a7c46f819080634fa44c78082803f00c470788770062383c00f856919fd00c661980310cf637f2018cc9b008200c443e87250e42279c84f8539024a3622018c84126f21664704401f80622e9400f8e0f0e4a21f44208a091bfa08749bc84f91c11007e949803107a2380c00f8dfd007e3284395830d1be615546de85fb07663544026856100421b8a026c3b30e022e94018807d1b1100fe5d2801f1bfa380c443884d207600fa00fc01f0ce6383200fc01f14b637ca00fc01f1c0500fe8bb8dbc803f45dc6de801f0cda3822018c4211c1e14ec29a8d891b7a45f45874015a0d6107a007c36706de192a001c435001e02ec06880f301de42a4018801502c6052c7f68faf215e175c7a481a3124e0734001803f0f4642643c78ecd09ea04da00ac00f006203bc7f680f3086a01347d7801502e501367a48f7110e61dcc3d290a902b242bc2eb8759034e42c494085ef21320f7c2454031a142003c07990a908aa03bc7f680d1086a00c485785d707b201340a58faf09f6068c1db91be809b3fb42eb8f491ee221cc3b987a5015500c600780ef1fda05647d7801583460372007c4351e9201dc647804921323dc400790b1002a428403287a3006242bc0ac81691eb23fb406a81ca80630d5c26d83d506e611847d781511fd9005600790b100ee01240188017191e10d4026801521323dc485784db1e92018c0a88faf046e1e343fd878511d23f4c0da818f022615b4852842d06b211742054063a15e026c7a4404d801e42c403b80491ee2323c84c801b086a3d240ac81691f5e3d647f6804d078e44c41f9806f214a42a40bf8fd2809b035427a854f136a0bac3c685d50ede42a41c48eec802b000400790b100ee01247b88c8f213248bc80e80310036005421a8f4901b20f241e3804d09ea40fc03181f5011e42bc0ac81691f5e3d647f680ff136a48643c6876f0f0a3bb41bb811c811f40747a48629207e090c83b90b10a52023c04dcfed034e174c493408f83aa05441538d2c801f01dc0248f71191e4264917901d0036005400c80df011e003c85092550a2e142c8c1855507523ebc0b990af0c5252a402680ff03aa078c81f8891051a26440fa8783043a2772007d22f191e01dc024808f1ee2426480e800f215203f48578169013604d207ec52909b60f5427981dd043a2f7407bc67b0151023e000807700923dc46479099245e4074018801b002a006406f808f21420f1c28b850b23060ea47d790af2952013403080ff09b62244575903f15921e0c0fa83750e95023e03b80491ee2323c84c8031002e005400c84351e920d5c00790a901ee3fb406a808f1fa607040c780af0ada429422d842d0f8e102a047c001086a3d2403b8019002a323c84c80491ee2003c85480f71fda03541ab922f203a00c408080fd215e056409a8faf084e05f404782e70eda)) (q (ReplayFast.packedGroup 6 0x1624693828302b205ce3388bec82b333f46d790c71a3d053e039835e823b0b64139410994ca18e447341038a76047207fc16d000501ce00b804380e619b408187070e1e05e407f87130e22010c03483b30212030c1d1914d2182204c99f81c5108a434c82194230c5a0562084c66f00e5010e005805d0e0e1c4421c870f02f201cc07f86f10aca31ac0f7804305a2042410f860f16f104263388c4680871c1c00580730e261b9c56190c327ee09c402141038e0e1c44005805d08721c3c0bc87131926374410f8b9480e701cc005870f02120c1c37381ef0206128424990c30c2a4fda081c00b18fe01ce38380170e1e05e4081800b0e2203fc03480730cfa053c2748331184605cc2f385e317c105ce29691aa829f002c039867d0e1e005c081870700d205e43888a152606130411484f7184504260a7867500e71c4c00b810300d21c1c387817900e6002c02e8711087203fc37880c302b204244e482d105c235f46494159996616bc6e8414f8e0e1c4c00b870f02f2040c039800b00ba1c4421c872f07a231ac018814f1966374476c8c91104e15e20a7c00b0e0e1c4c00b805d0206127c388843901fe05644bd814f1585056633b870f18d61c1c00b817900e63b4c10f883f09822ee43f08b78829f3a5453081e90e7e16c43ed410980ba005c1bf8da32912203476984908207042438386730205042633c8707021219ec62a41098e0e002c02e871108721c3c0bc87130de217f402e81590cf62f5a07fc70701fe005c60940ff8cf6002c02e87070e261c3c388801702f210e46418d9b043e2e1a005c0170015029e02293f680e717d42fe8e3680171c1c039800b0cf630f2005c0a70e0e002c08480ff15561c1c1da8c310d821c1c3888c230dce450c0bd8f7b28f503fe05387070e2603fc08480a70e0e1c3c0bc800b0e261c4437886e70ce20ed421c814f1bbe35ac7038483039e51ea0a7c6830bfa053c0acc2d110861ecc42b884d073652c4733414f9926327c2b98c74821319e403940ff958603fc54840a780e61c1c05381038cf63162053c67300e71c1c03980a7020619d471d41038e0e1c4c6598bb1188e3c3c07fc3310121029e383800b00e62ec43888dd11c2e1c4c659870f02f21b9c3978d6101fe38ec2ca83d1188e040c05380308207120c573947b075638da07fc707146e2c7a039c10301fe1c1c5c38711172a0b4400580730e0e1c3c0bc85f50de21d8207fc7070e1e05e438880fe82071c1c38781790bea002c38987111906324c3cb8c751e1e2b0a039cb790e0e0cfc548400b8e261c3c3888707133e0f44039912b002e05e475681031d7a002c1cf41038e0e1c4400b867b1d9101ce00b80730ce61c44383839f0e26053c38781791d7a03fe10f8439014f0cc405240738e0e01cc3398e1680e7002438387111b8e12cc3898ca90e1e05e410f8baa808b395403f8017066224fca3181ef03c207ac266804510d6071c0bc87f100e60d7c3a2809702d6059c0ae868103ce12ac9568a9104a619ec0db40738662011443580a4808b0cc4a3184cd03d607840f7893f1caa01fc00b80a70dce1c4438790c3228605e4811818f019e00a41948edb04ea19dc022816b02ce01cc2008d1f050607746d7849718dd029e198946325b61d1444e81ba80ff05d4336807f014e005c33880ef84521fd2053c3450cda029c3a2928d0e9202940b3816b1f0a30141048068814f0d140ed81eb28c61ab203fc66d0e0e1c9ca0e833128c61bec3a2849b0d5a19c407781e504523c42032c1790aea1294318401780ca19ec0328679002d01be07f8102802f0194096806f13fe019400b83310e8a4b6c053807e80df005c198874525b60194053806f00ff01fc336892c802f0194373867302e604b40ac8331228605f40ec8017021105660328173025a01bc0ac417da422430a0b9c67900c90566032866d00ca1abc05386e72186408c960406582b2019409dc1d70191019609d806502b2017c33780e3027705640f083310ce2056452a83510cba025c33e80070812279204bd19d0e8d01960ac935d03d2025c032813b1d2a16c4479413b82b2025c032813b03d24d742f181be80cb07a49ae80b701960ce417693c90d9e0194762409786620564071817d02e607a49ae87450e9247ac36786e70b62025c05c82a10fed025e8f5935d0432025c166417d83d24d7419c82ed0d9e260a0b9c1e902fe4d7410c8e950b621d040678097812e01b20acc1730cfa029c0ac817302fa19c40c086e72286430c0038409011e06aa0c0c89d19ad05fe15382b282fb19dc0b9c06702df0104551416380060f6a0acc16302de0564352833502e64d5c6104173899a05be0208aa302c705640afcfa712ea0cc46339463020a282a0acc3310e1e019c0208aa31f3e029c3a28479017e0b6c27082a8828f4ab42af855925fd029e053833128c61334020814700ba038c1568aa2828f3bec053833128c613340208b6f03e64b6c2de85bb0b121d140a3805d0cba0d4433881c903d605ac0dd8055038e0ac482b91ef0479029e33d805d014e3bec19894630ce614a433681f3028e1c943a2816b11061a049fb875b056a1b1c04f414783e62292053cefb0cf619e409692250cda01541d68625219e19cc0ac805d066240dc83e849d00be24b410681f3057a051c7b180a70fe605c48788f571cba) (q (ReplayFast.packedGroup 6 0x1f2433b8069022e03941e7804d0f69039608b86710082013465740698cfa07a419b819e809b08c47dd403f8062010400b80430cee38f401f80498cfa358a01fc017008232d437c86710e4221f440788011c7207a49ae848106c60ad48f5803f003e062404a85f90c7900fe24090ed060a0dc428a8d9c8063010400b8b210ce2010c02091f311061d6c33e8b1b15ba36e433b8b1c8047008c018403b8cea095a011c0ff007e00ec21a800302ae059c011403b807600fe0b0804902b603c403b403b8086000c020803b25e20c9c124403b8a7601043388c0a806310d402180410006055c0b0816702da00c4011853b02064b245754031800605b40b3816102ae10d4978805500473d5c7e28f871ffe00ec0d18764803f063c00f803110ee14a40b98109008600fc52b9177142e00246b9831f08fe008c026403f80d200fc01891771716063c00f8173008603941d28b9881cb01340184069831e007c01880e502e6010c64b9177190e0e94026403f807e00c40729177061e4e4c03480fc807f007c0b9804306f6135421380310212039440d881303c20c3c3ad8353056a065c1d181a1058e4e4c11482af007e3c4c80941a1831e007c21381730086129484a847f090237ba0cbc01f006203940b980430ce64e4c157903f047223346ff418f806214fc084401f8062042429f801e83031a7c021401f830200c40b9804302123c3c6a28d29031e19cc6a38e5506fe007c0cb8d37061e16b49c98d48832f45dc018418f821200c47878d4d22ee04240188f0f1a8a26cc0b980431a6e0c3c50b88bf063e069400f4181806220e4084417397f600c2072d41d0061034619287df01c900c601880d1008205cc0c0810b10fa210478993791859060601884f901a105ce01880d1008204248ed832b0cfa001c13b826280df1bcc390887b222e1a44442883b0fa2220c3ad887d0f92121c29e8fbb1e160d8c8d085e10d261cc42c9806f106503460b9866d02e619ec3dd867b01a105ce0188017003e04240b981e9185219c46fb83cf0cee37e20bec67501c505ce6148de90062005c00f86f30cee37e439088830eb619c46fb94a10cfa351a089d1f310f6445c441875b0de60b241d8949f129e0c8c190811281a300c400b801f021226ac1e78c2c806305f46fd886f02e6353c0be8dfb006230c40688e0b06da1e6c15a86711c0e1a14053801e806304240c08df10062010c618817d1bf605cc6a786711c0e14dc4b78c7f1b0e382c23d877c830300c40b98d4f02fa37ec0c08e0701a2382c241850c830319c4618417f83d227548b580c9243505f633d8c3082e7042419f86791bf505a6240804282b30dfc021410982122c34187815902122c340b49393161105a655b8a85061e01a20acd41d161a04260848b07002e13e400f8b0b0de617dc91b8a84821319ec54f40bd810a022405e924681ef104c75e40a99cc63b9a034c62910f1010e02188770ace010c0848677050619ec05480690ce219f407b81dd043a33342528d0309060c3c43b9017050a21a4839835302d240e2084c1dd00d20424054866d17d1042603481090cde2fa2084c61304520874034804310ee2fa45ed866b021212945f18953205104262b3804280d3010c03482830ce602a433b87b104523f52034c043021201a472a867b17dd01a608481dd01ee010c43b852900d202a4638821d1e0a21243e78adb1f76198408b83bd02b200c4a278a5719c505660f093fa82130424054867b0c9a010c43b85670f3d042634280f703ba042410e88c9136e09842028bc30cfa317c2038c65018e2aba084c1dd0dfe0564084831f043a25c20acc67d0cc22a5a084c1dd05a21bfc2fb86850d820874782850d136e533c41f8841080a16243a88865096215bc3638581056a2b344d891eb19e903dea0e8043808603dc335866d0b32074a07bc15902122b54021815902122a5c07b804123b60984085887d045e207c33b828282b3010c07b8041021621f4420861300d234840be9378821303dc02181090bee1bcc91b830a8213010c07b80410216278c1698cf91d5208cc10740f7821203dc3cf4109815219cc14181090cf6010c54b801703d20f3c5f741098cf62fa205ac68510ae22545e5404395b2010c0b9805f0cfa010c0b9805f1a3e05640348d271a0e04241418cd111b633f405a8e93266216520acc15902e6347a0acc0430c9a269a021c44f18de010c1988d270dfe0c7c084828317da19ec0ee80a9043a25c40bf4043821226a48f5853702b201a433d867900860a4c73980eb00d9056620a81dd23d6113c63781e90192042414189a91a4e1bfc5f6867b0cba19c405483ed1a3e08742a7839d09c6533a084c67717d904161b08448816b02d42d185b50b6e16e456c81890f56025435440b58cee083c08282d318de1c1416c86eb0dce1bb44d48589050605646838ad90312251c05a87ab012a11c445080cf013a013c83e85750212349c4388d1e82b30a0c02e867b0ce2349c0548d1f0d0a17dc9df8405128e2b62082c20f13521624455815900ba169433d8d27020a02a437e831f0e6e224c42081dd1e0a05fa0acc67711562b640c491432596056470f4105862e0414208415982b219ec6938d1f05061a142c4820f0dfa1ccc44980a902fa2fb4420937902ff19c468f417d843a0c2a0acc4cb02b219f45f641598962) (ReplayFast.packedGroup 6 0x1ed44b58e2f03120254006831f0c7a46543f58d5a801b06243d58f7f001a0bbc18d86ed0dce1bac099824b25c21b642cd800f03be027448f406f8cfa01ba024c6f300821c7470a85df0592162418f80d2800f00448f9887b222e1bcc020803b000e38541d888b70591001e0208023002247cc43d9117007612f474d8685063e0bbc33e80071abe02c411594970dda0e646cc40118076005c0208e391c7a03540198e190192004465a8fab10fa209433e80411c32358c03d807680230104019801f1c7a38e4085887d104a3d34008817b1b3a528c02440d58082005c62440c993c6010400b8c490cfa00ec00b80411c7a32d47d58e39149a358c03d8055081d01de03b8dd280df010403d806e816321fc020858d1d521094a3680b122fa34e42038dcc8163365c2038d2a814b02c433d80b1014a173c4ff8a78816f062405540b1816e01040588017176502c606480a5008202c48c688851076035400f818901ae223c2ed831f03920c6c0cd9213000d035e2c4859326622e3a06ac0c9231a221441d804101622dcc05285cf0b1a1f0c51b80588193029402085390a662e048be8b8e816302942e780411e1e2a22052c0c90ce603240528547002e01640588a93150e3c5454640c9816202de0208a888163529405240ab833a2232052c041014a2e9c54480331681029600b867b166623945a486730cda01640898b428083010405580a5000e09fc8ed40ab8cfa0296052861302f90296020810b10f6445c43e822f10820b9c00b80a5015617dc9bc92a70de61a1447c881f0592117c2c481b303fe10143a884b10ade023a055c0410612010405582f50c7502ae30980a984524072052c041021621f4420862726f20bd4629408f8b02007a046c6b5003d020e1bd804280fb32fc65d88db18e900f67258edd1bbd00de2b18876806714fc29b807d0cf619f401980c30046001c1428c56806719ec03e85370cfa0e8c0f485cf1fe602ac3d187a10ece1dbc01b92c91e960354046803d0066408435b8f06806f10d414482871e0e408401b907e80fb31fc250849326ba07a4064863d01bd009e62380270ce219f403e80830cee1b52041c0a9163d01f66238a4b066201f477d867d20fa011405293f680fb02c470b808f149619c471b83311c76007c58f8f0f00fa35840228cb309064fdc16282bf17622b9c0bc870f18ce1d142c486590d02020c4128ee6811f19dc6234081805a02e41374027963e311c01380a9016e385a013c6770152385c52581e101ae062497089470ce21eac04a918108e2247c31e80cf027e020404780f7004d035e05484c5099603dc70b8677206e009a054c1e90ce219f406486771c7638dc0588e3f0d0a292c22780df19660c7c37f82c9112e1d6c9d391d71126209406b839d0a9e02a206fc1e923d6105432e8287138e0fb2013ce3b1ac2120c71f81890ce238dc489828f10e237442659331248a162448f865f005a006c0bc8525004d02de2e78f0e81630cc4525805d099a057c33e801f196605e46b0804525be38ec3388e3715ce2ec2052c65d014a025a040c1891f2a0c6a03dc4f5002e008c03d8cb5149a358c37c80810e3e21f44418885101e20943ad883b1f2244e43e18a5f16a21a1c3448589034e038428e8101016236743cc882d0b4245e492494a2810314a429c8d9d00ea130c8bd8aac80f7008c2a1807b0d0a04e42c4858d003e4cc456e407b8a5214e46958075098645ec55140118cfa004203bc01f0ed61d52008d41d024a0b4c0088e171c32042c02a8685143a21f443d8a310ed608bc88b831f2616233a008c0111c7e374c6b1810b00aa1bdc2418883229e1d6c3b586c51e9a13145a8818d000e3034292401180de1b542628011163d01be342924100aa34e4241834080d30a5414e825c809b158c021801b24aa082a025c05d003d0086010855d10ed0086a4c80210cf219f40b7867d1555008633780210abe19e493081ed061203bc02a83ac8043157c1ca802114463c9427586ed1c6500c603480310046010c33c86251cda037c252881d271d00a6014807b00d2008c025876280530204034807b009601bc0118043005200b43048203040a01dc05b80bb01e6013400b907112a219e489e841f254a25842a492f102c2058a040c06900f6012c03b80f312c501ee011867900d2008c312804300f6156c48b84eb0dca1bb41b4407b80621294021807b0a920f8a03dc031002e1294037807b00864c1497f81651cd901ee01884a50086170c03d833280df008c33680230cf6008c1d0805e80d31abc011404d8cda008a018c673004701040118aa30062013429b8023055901360188675004608a40188041002e1c740218c4909ca2d046058c450a760134171863307ce095400f88b5055901368f9887d104a4074037902d186a153c3f2839d183605ec5f3801e8063038c011c041008600c4011867d009a14f4588404d802e01045908041231a221441d887d10021f24003821515762c4456e8fbb08fe229c81981171292165c2c9801f15f602045758d7b0236180201fc189003d008e018867d000e010400b802303c21194021917d024e4d6433b8147132e170c3b58435094a0e9c1994023806219f433b83a303c2001c38e8043094a008c1f18e6d0f4e15ac0b2850f0a1244cc1158051033d00c6018867d03d21c7401f91f310fa)))) (q (q (ReplayFast.packedGroup 6 0x7a0d0c5a9003d067e2de801e833b15ec00f41978b6a007a0c9c5b9003d06360c6801e8323134400f418f8996007a0c4c6fd0c0900ae9e1802a802b119c00a4187806627020c2d29f07d105fe64e801e82fb0fb4251878082f3039404f858f02b719c4005408b8cee05e404587070cd6056a0bcc675008a246a0b9c5b7003d05be25a875c80ab26bc02a41678bee09849b841058016010c1be90a7003e13140c48104800f001c4fa407d800e01f2013c007004d058e0038ec881df001c077415b800e196a032c00700c90246003809082af001c2d34155800e06f20a3c00704cd04fe00381788273001c2604135800e167a099c0070b2904be0038698825b001c7534125800e15d2061c0070185046e0038fe08227001c7bd4111800e0fe2085c00711ad042600388dc8207001c53b4101800e378a07fc0071b8d03f60038d3281ef001c63a40f3800e3002078c0071a8103960038d6e81c7001c6ab40e1800e2a4206fc00715c1035e0038b1481ab001c59740d3800e2aaa068c0071755032e0038c128193001c62c40c7800e30f205bc00718b902c600389548157001c71340a5800e393204fc0071ae102760038de68133001c7154081800e330203dc0071b6101de0038bd680d7001c65f4063800e2cc202ec0071845016e0038b9480af001c5a34055800e2d5201ec007160100d60038ac28033001c579400d800e36b2005c007001a007c02a800b1c9601740198e231d3e015c6b58019008611fc7be8da922fa377c29884bf28f5006602a8677000e015402e80331c46015c6b58e470906078400c91811b522ee40058e4b001a3a7c01a82d1003e00f4031831f00b5018e37f902b048a14ac440405b800e0c6c436867b022e03740134019800e015c6b5800b1c96003402a805d00663a7c01a801f02f6061400c8da909fa00f200cc00700aa017453593590132006425b403d800e388c72384830016392c37f84d5096a4cdc413882b104a447c44c88350be61ccc2ec86811fc229a41164019800e003400f805500ba00cc71180350016392c5358019005a0bbc043831f02f600f4495917d1b51015e33e8054806b001c65d80071e9a05ec19591db05a6003400f80550016392c33b830904664e646ef854b0dc21bf438b85e90602098c097888b12ae4d64116400d800e2cac003805514d60624031800d23a6015c02d400d800e0154535800d018e251c13584d2801b001c02a81890f5619dc00580350b12025472380331c46278c7258a6b08e2228431e809d1ad6120c2e3800d02f1018e0c480950f5606748a3803509a6251c23888a10c7a066c13e831a80bb001c5954055800e3152024c007032219e4013400b800e002c595403b81264b3a005c007001600cc62a400b8076017c51b867b001500ee02e805f03123c3c02281930335002e003802700160cfc019867e8017001c024803b00be19f405d8a6b019a196423c847501961c8c08886e50e1e002c47b80648093017c78780450ba100ee02f8f0f008a0cc409893f68063001c65d8cbf0d0a3302014c00718b231543428c5c80474c6c34b86ba802f061c00f4011898a007a003c007002e0042003c66f000d005e33880068023038c3368007800e19ec011801100be2a9a008c02300be00c400b91f311061d6c0088043013e1a147858aa08023005c011803100be001c01d80290d5e0124008809e80930e3c10089e8802f005c01186b08077001c33d80290046005c052805f0062264c5538aa903f23bba018c673000d00a6003813523b64d541958007014a0c2411982fd00aa1abc204834b02aa054477840238046001c33d8029002e2ab401880070cf60122018c03b00d65294035803101ce4b2447f8161115d00c60358007025a005c310862500c615940218031235a05942a792c908461fe4105406383d2265c339916b13aa0fb497a819b259207048f1885d00c605fc8d680810e7a07f42cd806f8c16010a035c029002e2ab2020c685080e447436d8654805307bc01d8029000e19cc55383cf155100ee33d80068053001c33d8029004600ec003812d23e621ec88b804100de0ad48eb91eb063e48340359195223240142c4868118960fc474a406fa3e6220c3ad86cb08f631fa020c023007647cc43d91170de60102014c023007647cc43d91170de600a4020c3b10e9a0b22014c007025a010c8f9887d101e2ff405b94a5003e00a41828c0e8077001c339806f00760104a52802880df001c024c0b7025901060038673002e00ec51f855702fd00ee00f8007025a47cc43e882518222ffc62994a302f602aa011c679000d00468f9887b222e2a74550858f154d001e008800700822a8a008c011002e001c0208b208023001c00880411635004600380410cee2c7478a867723e621ec88b88830eb61bcc0038041014a004401d82e7004625741d8949f0592165c15b88c701a1008e0038022807701bc011c0411639004600380411621001ea528023000e07a4019844301c5001e02f8041004600448f98885107600ec0038e351c26012400f858d00ee365c010917d04bd01de02085390cfa0e12024c041000e005c01d80111c2638d4024831f1efe00343768e2d1d124b82024d1f310f6445c02091950c8a16249988dcc800f010400891f310f6445c4418851002e00ec052871d000e007c519804900de) (ReplayFast.packedGroup 6 0x1c3c039809b00c9003607b862f01e100260198f0f0cee19ec0138671001617dc004803f00a61eac7a6809500aa310c006831f002e01440d7858909621bb4315831d04c228941688030802f003418f8009007e1eac04a8f4d0ce2002c02984050112421c79b93fd0c7a04fc0d48471005a005c37286e9010e15c4325400d8ce2002c004803f00a60c6437681af003e00b42028589270a04fa004c6710cee002c7878009008e014c055800d1e9a01aa006c0e5080e163433d80270bee1bfc00686df059e4ebc18c882b063e226499440099e1e014c023867b004e19c4005868500b6038c20391d108be03fc42b917d1042204409680090fc20b8c963405b80161a1433d80270bee163446d805b01e245f407e84b500c2098442a94c5035a03da030c58d0d820c6c18e831f059e0b4c31586ff00f9016e46d86c109761bf40bc8893045e1ecc4c28656808f011c0688f0f0cf6014c0bd8677008e070c055802701c6016c8be81110aee056a02dc0e3001205bc0ad40478cee05ec029867b004e011c338800b0bee3c3c005858d00fa1bfc168800d11b61a144a789f3112603c4412917d266e03f2006c0e5080e49dc0c484b5020245f400640478cf6009c030805b105221648ed8599008d016e030817b00a6016c2cc800a80c3014c2c6867702f601848be8f0f01e205e48f8917e80c319dc0bd80530cf6009c78782d30b1a03f499b88291056216444c815b01ca071c40f930d0e71016e20388a92016528c07f917d0011014e33b805300c23c3c02d81030cf61eac7a6809500aa00b43768011063a0944099826b078212ba016c7ab012a01543388f4d035e007c8438f37123e11c4016860d282e331a02ac18f00aa007a029c0611e1e027c029867b004e19c400585f7080e3d3404082d100d245f403d8135096a43b440188211022093c3f04069822202740a3807880c319c401f817b1e1e027c02980990cf6009c005806122fa044404e810520c23d4a030c09f00f604d40de405b80d2018401f813f0cf6009c2138677014a014c338800b0236016c2818405037e04d2030c15b00c201a6787809e80c319ec203867700b71934013813f0bea0294029811b077101560c981970d51014e05284830131014601f81b08097012c33e813f004e000c0978a0f10921f3c7dd80548097014401980df004e0144029813f00b619c4005804b080e08744db86830389012e338800b004e000c025811b05d242d47c581c3136e40c420282850512227c0f78161003a15f202dc02700a2014c019800301ba0062029c03301c1014609f800300a2032402d868300a6002a02dc027027e04e45078057107e212c7f8805580ee52940694053804e04e4507883f045217d42e7868100a6012c3ee882f00fe3f6c030805500b501860138139141e21243db822900d203bc064814d0d1a3e6c0b0806103463aec78680db026d014e064868b016d014609c8148809b18f4069846b12c6123c8b5945923ae1f940b280512591011e0b3800a808707144a78062806f00cc01a40038392000c01b804700860062023c003006e010c0698003006e19dc02180d501c207bc02682b518ae0d4401a831f008e018c37f867b0ce2009c0e189710015011e0e481ef0cee011a026c04d10ce000c01b8677008603540218003006e07240f78677008e1b1c3388154809b000c01b80430cfa037c41082e30cf62f4c01340038006153c29481c90086296c00c803d009a037c041914b01a6204c171867b108a1874013404d8086296c33e80d2808f01cc0af93f7066210a2001c04314b6045c02380d500060c2401a81ef01a617ac2c48043039219f433d867101861a74013800b1f424fdc031400380063182023c04314b603d2021c53f03d2011c08b92c913aa01347fe8199039215940f485ed01da00cc22580a300361fe44ea81cb02da014c2208e730952487c8f5846d062604540214047822e4b240c380eb287202ec02381e90332153c9fb87be830f045c0f48199009a011c0e492c9039a073c2b28051806601442a78313022a061c22283e4830f00cc028843526ba149c08a81d3030e19e405193530036108c0214115806619b4337813926a604520e9c63d0b6200a20e7c0470bc6305a028c22900a219e405141cd809a07a408b81992592011c049c03303d20d4416694591116153c0494187827240c208ac0c32041010e0058e710ca2010c7374093838200fc3fb89950365011e0f481992592061c8b5809306a2199422580470d3a4f6442f877507fd024e964916b01da07a41f6935d0c79013608b935d039a01348f5809309460ff2049c117259207a40e6804d06a647ac9ae916b022a024c2939170822b045c964803303d206640e68675014602ec29481c10ce6022c22c803f004e15340d9404d858607a40cc850522d614a49ae85ab059619cc01992c90cea04549a980a308b2013401341cd83d217b436881e90bda1254251935d1985072e1a980eb050e19220e4c117106e32344b141c781ca1a1404f41c5806603520e1c21d004d06fe00881ae836b06d43de4111822202642c5809c837b12d43ce4173831e05cc00f404387ae010a0ddc3dd008506e62438042836f0ecc02141b58a62010a0d9c56d0b99007e2c1801e8363161400f41af8b0e007a0c5c18b003d06ae20d801e8353105c00f41a58b4a)) (q (ReplayFast.packedGroup 6 0x19ec000401391aa163425a8653002500060058009002a006401a8063004e17dc000858d096a004e009894e8003009c00580090cee055401a8063021604240038215003a04fc14b82390001007610a818f004e17dc00480350dfe185c286883f0372445c39985890aa5006e8ed82611e9a05ec16989f32106001c0c68893044608bc0c8931928ee04fa003c007065e062c18d867704da098400480e10cf6002c01381c3001f055446440078cee002400380b9019a0afc19682690fee19c433e828b0dda19ec1a683510142009c0a9801b083e023c2c4921d0b960094070816b01aa087468580ad00620f0c09f4007800e003c00e8c57000e003c00e8671001619ec33e8677243a008c00f81af011e0c4c39e81a50516033c076896318fe030c1d18e6e803f0024202801f063a0a2c0c680af03f6285200fc67b0ce2002c01386770012098418992ab003e21642c48037112e010a011c007001e19dc33d804b0ce219f400486e50dd2008c79b857f210e248c18e4023800e003c00e921d0ce219dc011932103a2149c2368a148047063c90e86770cf6012c33e8023019e07c4020819d063a0a043ab80fb021d01060d885ed06263baa011c6e90dca002405d81a503620c4c1458a2f0141007633b867b009619c432e827b034a0c5c1a385ed004611a42338fb7011d003e33b867b009619c433e86ed0dce1bac169800f0cba0a8c0d2808f1e6e421c325400f85a61b9c37686770cf6012c338867d0ffa48741888047035e3cdc0074007801219dc02086e70dd619f433882d3004a19ec37687fd0092001c00e8045019d001e00586e70dda19dc32e82a301aa1a1400386eb0dce190c23b89cc800f009c1748006808b009c047900d0db20112024c0271e6e421c3258044808f06bc48f801e803b19c433b932100161bac37386ed0cf6009c00e828b01d20d4418881af003e10148438589270a0be409f401d8dda19dc0048261062a06bc00f840512c24aac00a885b01aa035c06f801d0305011608d8007800e40c2020c6770012035401286710016002433d80270d0a03840038f051192208413080b523b61bfc01a403f81ae00f40dc81b4807719ec01340258012018a00ec0190702037a00ac549098613b400e8015007e11949b5803b0a9223041038205183e1adc037867d2859007600e847b12c64dcc8be8025003a00fc06a81b901ad007600e867d007500969b9802a803b00949b9803f003a1294015c677005d007648b8371003900969b9917d002a009c0039028803b45f49b98015004e00bc06086770ce2002c06a8f1700c500567a786730cf2005401f937309861524303802b28c2007425281251fae19b408d82f0803b005401f93730a9200ac012816102ba0f348be84c323f23d1c0ca86a3095203e433d80571fae01c400e402b879a0e4c0948549007e00542ff80ad08ea00ac8fc84a9016618e2015c0150a9217fc0568475098600fc1e683930dce4bcc0948045018205d40154025879a0e4c0948549007e00542618041004a1b9c2ff80ad25e611d44568045817a18e2012c015007e15249b98041024a129401f85490c0e51849b984c31fae19b4012404183de47e47a382f702ed009608d90aa802b45f433680150c12010200ac3cd0726050c094814b0a9219e4083803f26e6130c01280850c720434a308fd70a32146c4518673083e0054239811b0972049486e8f1d037643e2012d373079a0e4c09481070082009404380d280830f341c993730212278201fc07500774dcc0174031894a0494814402f802e034a016c011011a06bc27581a51881005e017813f002e00b4025866d0016002433c80f302ae529403b80c905a2015c2fe8703092e08e45738405244600fc25881ae805f002400b8003005e19b4337802701e6015c29b80dd019500be004802d002e0124017803103d20d441a7916b1d2a01b43f2803b012500c600b916b1d2a002402480f3005a529403b80c9063e0cc405b80290dfe00c48eb82b50e6a31fc0b4403180120cc4058802d002e01342a787e501761efa017c00b001200b4a528077019211ec017831f0662048405b402f88f6002400b804901e6002c01680c9027607a40588351056a1f0407c8fbf276a02dc014817b007e1b244328825045e0102016c017027607a400480b10ce619ac01382110a5205f48b54017805a005c00480c700be3c3c335866d01e6044c0138031005e16242c693ff016d00be0048017005a3c3c079805f0cd6044c33680270062032c1c084b5018e02c4799836503c200bc0bd9337104e20a44088805078a0b7c21d402f823e04740cd804f01ce4bd41bc802e8063032c063805d02c6162c423402d802e002406580c700be19ac787866d019203cc0898027070200b402e816322de0d744078405106a180c028402d8012017c3368027002e032c78780f3070219ac089803f0b3201dc0c78173003e06bc05b8589080a198c218831b1cbe1ffa00bc00900be02c40168f0f002d00b6004805f0cde00240638a3700be1664089935903c2049c8be80e703320174989817102f614a4a3d4017807e0044095803f002e047409194a6802f06440d581ae8013002400b871305a6061200bc0090662056c3268009006619f417780a7008a345c09880090cfa01140ad864d00660bbca3185d10116025c23c84750dca) (q (ReplayFast.packedGroup 5 0x29ea006c00110ee14a4008400580020014000801514b62fec8bb800f001621dc294801700362a74556800d1541006e339800b1551005e003800b15490056000800b002a00145514015843a000400280a88027002c52d8a868007000c02c81b9150d00468a581591511003ea1480008017078400980110016003c25280010022002c00480150746001400d4015800245dc1a980150016493c0c08001272600143554015800200141a78353054a004c8d48009029e000400580090022006c1d18353002639cca2c834f195645dc52d8f19030200548988b6308560ae400b80c5202e00e480a401b8002296c4ff4019a83a000200bcef31d5e3a5c3b48e57034e1232008c0110001005611490131fd2425408c90968027000433b8a5b1469004652d8f0e801f296c000400d83721a52005cbfb0001002652b8000800f4e4c000c001001219f40174001800219c40174001802e002c0088001001a19f433d800f000e156c2754007802e004424488e3028a001a007c00b002e0004006867d0022155c9c0838d0f2200b4042818b000e2b4c31c8203062e0cb406c400d8002005c00580110ab6258c9a481ef07da13ac0d08447001a1a7436880191b3d003600b80010016258c008855b09d610f40d7808507ea4d240d081ef07da0d4419685910d76367c02b86250052096a005c001003e19c400580330cee007433e800f0cf6009c2fb8063001a039400d88270025003600b80150fae47440068894803f034c00b85370001007600e8017002a017200ec017002a0004019803c8037005c00a80a502024d440354001800200ba00cc0150b9606cc0bf4017805e007401780170003006c3388000802f007c0178003002e006401a80e10cfa0b4406f829f0075007e007802e803b19f4004401b8056005c06a40139c52056a004c02f0ce2002c004800f017e029c15f82c50662518c04580d501be00d401e80e101224b6c95880970b121a0406781c1033e0c6c13088b8801f286ca0e85990026006c266800e8037004c38b941d002e286c033800706563d3416983091b6e0c0409e826480270c24a0e86770656476c134859912be046c17480171e9a286c9aa814105fa40fc09e8265000e10241a5815104420382007c71723b6102410a800904d609841958f4d05a6002c33b846306120c0409e826500260894007802680270c0c0c885248003002c33b80090212018c0aa80d70002004c119803c8027476c13090830036224c31f80268003002406b867702aa018c0058035000200fc01e908311262104117867b004e207c00e88db0026037c0108018803b00240848007042a4de2000c00901ae) (ReplayFast.packedGroup 2 0x41878001001645dc0028a83000a00240058a810002004c0028bfb000e003c00588770a52004400689f70ce6000c5498a8b0d2a0162008c00100260044382800517f6001c007800b10ee14a4406881715262a2c2c981b71135004e000800500250046002800b0032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35263 : (runProg 6 (evenMask 217) (s35263,get4 s35263 0) p35263).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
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
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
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
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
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
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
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
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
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
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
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
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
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
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h52 h64 h76 h84 h90 h93 h96 h116 h118 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u54 := (R u118 Z2772 118)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have good : Claims4 f s35263 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3672,(R (R Z7486 u52 52) u116 116),(R u1 Z4 1)⟩,⟨(R u65 Z840 65),Z4614,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1869 u116 116),(R Z5266 u22 22),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u57 Z2524 57),Z5830,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3861,Z7713,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u118 Z1112 118),(R (R Z4911 u14 14) u84 84),(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨Z2042,Z5469,Z2042,Z2042⟩,⟨Z2825,Z6767,Z2825,Z2825⟩⟩,⟨⟨(R u1 Z392 1),(R Z4178 u84 84),(R (R Z7849 u52 52) u116 116),(R u1 Z392 1)⟩,⟨Z1390,(R Z5027 u14 14),Z1390,Z1390⟩,⟨Z2207,Z5687,Z2207,Z2207⟩,⟨(R u57 Z3032 57),(R (R Z6854 u52 52) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u93 Z628 93),Z4470,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1729,(R Z5151 u84 84),Z1729,Z1729⟩,⟨(R (R Z2342 u110 110) u125 125),Z5761,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3390,Z7163,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3727,(R (R Z7544 u52 52) u116 116),(R u65 Z26 65)⟩,⟨(R Z887 u22 22),Z4646,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1921,(R Z5282 u22 22),Z1921,Z1921⟩,⟨(R u118 Z2593 118),Z5847,(R u118 Z2593 118),(R u118 Z2593 118)⟩⟩,⟨⟨Z295,Z3927,(R (R (R Z7752 u28 28) u52 52) u116 116),Z295⟩,⟨(R u71 Z1158 71),(R (R Z4930 u14 14) u22 22),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2074,Z5487,Z2074,Z2074⟩,⟨Z2852,Z6788,Z2852,Z2852⟩⟩,⟨⟨(R u76 Z470 76),(R Z4213 u22 22),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1571,(R Z5046 u14 14),Z1571,Z1571⟩,⟨Z2238,Z5704,Z2238,Z2238⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z6879 u52 52) u116 116),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),Z4502,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1758,(R Z5169 u84 84),Z1758,Z1758⟩,⟨Z2427,Z5780,Z2427,Z2427⟩,⟨Z3470,Z7224,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3776,(R (R Z7603 u52 52) u116 116),(R u1 Z43 1)⟩,⟨Z938,Z4681,Z938,Z938⟩,⟨Z1954,(R Z5298 u22 22),Z1954,Z1954⟩,⟨(R Z2660 u116 116),Z5864,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4086 u14 14),(R (R Z7801 u52 52) u116 116),(R u71 Z326 71)⟩,⟨Z1212,(R Z4963 u14 14),Z1212,Z1212⟩,⟨(R u57 Z2102 57),Z5508,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2878,(R Z6808 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u76 Z525 76),(R Z4235 u22 22),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u93 Z1595 93),(R (R Z5067 u22 22) u84 84),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2265 u12 12),Z5723,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3257,(R Z6993 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u71 Z746 71),Z4542,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1797,(R Z5192 u84 84),Z1797,Z1797⟩,⟨Z2446,Z5797,Z2446,Z2446⟩,⟨Z3545,Z7286,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3825,(R (R (R Z7650 u28 28) u52 52) u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1023,Z4707,Z1023,Z1023⟩,⟨(R u7 Z1995 7),Z5444,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u118 Z2749 118),(R (R Z6729 u52 52) u116 116),(R u118 Z2749 118),(R u118 Z2749 118)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4119 u14 14),(R (R Z7828 u52 52) u116 116),(R u7 Z342 7)⟩,⟨(R u26 Z1296 26),(R Z5010 u14 14),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5670,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6832,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u76 Z586 76),Z4322,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u65 Z1692 65),(R Z5131 u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u76 Z2284 76),Z5741,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3341,(R (R Z7093 u52 52) u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u96 (R u76 Z796 76) 96),Z4582,(R u96 (R u76 Z796 76) 96),(R u96 (R u76 Z796 76) 96)⟩,⟨Z1831,(R Z5250 u22 22),Z1831,Z1831⟩,⟨(R (R Z2480 u46 46) u64 64),Z5813,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3613,Z7420,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3691,(R (R Z7499 u52 52) u116 116),(R u1 Z12 1)⟩,⟨(R u65 Z849 65),Z4624,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1888,(R Z5270 u22 22),Z1888,Z1888⟩,⟨(R u121 Z2542 121),Z5834,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3866,Z7727,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u118 Z1121 118),(R (R Z4915 u14 14) u84 84),(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨Z2048,Z5474,Z2048,Z2048⟩,⟨Z2829,Z6775,Z2829,Z2829⟩⟩,⟨⟨(R u65 Z418 65),(R Z4184 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 (R u76 Z1426 76) 96),(R Z5031 u14 14),(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨Z2217,Z5692,Z2217,Z2217⟩,⟨(R u121 Z3046 121),Z6863,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u93 Z635 93),Z4478,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1734,(R Z5156 u84 84),Z1734,Z1734⟩,⟨Z2401,Z5767,Z2401,Z2401⟩,⟨Z3418,(R (R Z7170 u52 52) u116 116),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3738,(R (R Z7559 u52 52) u116 116),(R u65 Z31 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z4655,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1925,(R Z5286 u22 22),Z1925,Z1925⟩,⟨Z2613,Z5851,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z302 7),Z3955,(R (R (R Z7761 u28 28) u52 52) u116 116),(R u7 Z302 7)⟩,⟨(R u71 Z1167 71),(R (R Z4934 u14 14) u22 22),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2079,Z5492,Z2079,Z2079⟩,⟨Z2860,Z6793,Z2860,Z2860⟩⟩,⟨⟨(R u76 Z481 76),(R Z4221 u22 22),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1578 u32 32),(R Z5051 u14 14),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2242,Z5709,Z2242,Z2242⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z6919,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z716 7),Z4508,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1762,(R Z5175 u84 84),Z1762,Z1762⟩,⟨Z2431,Z5784,Z2431,Z2431⟩,⟨Z3475,(R Z7250 u28 28),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3783,Z7615,(R u65 Z63 65)⟩,⟨Z961,Z4687,Z961,Z961⟩,⟨Z1963,(R Z5302 u22 22),Z1963,Z1963⟩,⟨(R Z2664 u116 116),Z5870,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4098 u14 14),(R (R Z7810 u52 52) u116 116),(R u71 Z330 71)⟩,⟨Z1224,(R Z4992 u14 14),Z1224,Z1224⟩,⟨(R u121 Z2119 121),Z5657,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6813,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4240 u22 22),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u96 Z1649 96),(R (R Z5072 u22 22) u84 84),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u76 Z2272 76),Z5727,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R (R Z6999 u28 28) u52 52) u116 116),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z758,Z4558,Z758,Z758⟩,⟨Z1814,(R Z5213 u22 22),Z1814,Z1814⟩,⟨Z2451,Z5801,Z2451,Z2451⟩,⟨Z3564,Z7313,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3829,Z7673,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u93 Z1051 93),Z4715,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u71 Z2010 71),Z5448,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2771 u125 125),Z6740,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4123 u22 22) u84 84),Z7833,(R u71 Z362 71)⟩,⟨Z1355,(R Z5014 u14 14),Z1355,Z1355⟩,⟨Z2177,Z5674,Z2177,Z2177⟩,⟨(R u121 Z2961 121),(R (R Z6837 u52 52) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z590 76),Z4334,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u65 Z1700 65),(R Z5135 u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u76 Z2288 76),Z5747,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3355,Z7106,Z3355,Z3355⟩⟩,⟨⟨(R u96 Z800 96),Z4592,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R Z1842 u52 52),(R Z5254 u22 22),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R (R Z2501 u110 110) u128 128),Z5817,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3641,(R Z7445 u28 28),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3710,(R (R Z7520 u52 52) u116 116),(R u1 Z18 1)⟩,⟨(R u65 Z856 65),Z4634,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1899,(R Z5274 u22 22),Z1899,Z1899⟩,⟨Z2556,Z5838,Z2556,Z2556⟩⟩,⟨⟨(R Z270 u22 22),Z3881,(R Z7741 u28 28),(R Z270 u22 22)⟩,⟨(R u7 Z1135 7),(R (R Z4919 u14 14) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2058,Z5478,Z2058,Z2058⟩,⟨Z2833,Z6780,Z2833,Z2833⟩⟩,⟨⟨(R u65 Z428 65),(R Z4194 u22 22),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u93 Z1485 93),(R Z5036 u14 14),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2226,Z5696,Z2226,Z2226⟩,⟨(R u121 Z3056 121),(R (R Z6867 u52 52) u116 116),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z679,Z4486,Z679,Z679⟩,⟨Z1743,(R Z5160 u84 84),Z1743,Z1743⟩,⟨Z2406,Z5771,Z2406,Z2406⟩,⟨Z3427,Z7199,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z35,Z3757,(R (R Z7566 u52 52) u116 116),Z35⟩,⟨Z917,Z4663,Z917,Z917⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5290 u22 22),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2632,Z5855,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4051 u14 14) u84 84),(R (R (R Z7766 u28 28) u52 52) u116 116),(R u7 Z317 7)⟩,⟨(R u71 Z1174 71),(R Z4955 u14 14),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2083,Z5496,Z2083,Z2083⟩,⟨Z2868,Z6797,Z2868,Z2868⟩⟩,⟨⟨Z509,(R Z4225 u22 22),Z509,Z509⟩,⟨(R u96 (R u93 Z1583 93) 96),(R Z5056 u14 14),(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨Z2247,Z5714,Z2247,Z2247⟩,⟨Z3231,Z6931,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z723 7),Z4522,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1770,(R Z5181 u84 84),Z1770,Z1770⟩,⟨Z2435,Z5788,Z2435,Z2435⟩,⟨Z3503,Z7262,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3789,(R (R Z7625 u52 52) u116 116),(R u65 Z67 65)⟩,⟨(R Z968 u84 84),Z4692,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1977,(R Z5306 u22 22),Z1977,Z1977⟩,⟨Z2735,Z6716,Z2735,Z2735⟩⟩,⟨⟨Z334,(R Z4105 u14 14),(R (R Z7815 u52 52) u116 116),Z334⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z4996 u14 14),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u121 Z2126 121),Z5661,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u118 Z2920 118),Z6817,(R u118 Z2920 118),(R u118 Z2920 118)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4246 u22 22),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z5097 u84 84),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2276,Z5731,Z2276,Z2276⟩,⟨Z3323,(R (R Z7025 u52 52) u116 116),Z3323,Z3323⟩⟩,⟨⟨(R (R Z783 u12 12) u32 32),Z4564,(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨Z1818,(R Z5217 u22 22),Z1818,Z1818⟩,⟨Z2459,Z5805,Z2459,Z2459⟩,⟨Z3572,Z7346,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3835,(R Z7690 u28 28),(R Z163 u12 12)⟩,⟨(R u93 Z1064 93),Z4724,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u71 Z2018 71),Z5453,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u118 Z2807 118) 126),(R (R Z6746 u52 52) u116 116),(R u126 (R u118 Z2807 118) 126),(R u126 (R u118 Z2807 118) 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4147 u84 84),(R (R Z7838 u52 52) u116 116),(R u71 Z366 71)⟩,⟨(R Z1365 u28 28),(R Z5018 u14 14),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2187 u110 110) u122 122),Z5678,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3018,(R Z6844 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z594 76),Z4350,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1712,(R Z5140 u84 84),Z1712,Z1712⟩,⟨Z2310,Z5752,Z2310,Z2310⟩,⟨Z3375,(R (R (R Z7135 u28 28) u52 52) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u96 Z804 96),Z4598,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1849,(R Z5258 u22 22),Z1849,Z1849⟩,⟨(R (R Z2506 u110 110) u128 128),Z5821,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3647,Z7465,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3718,(R Z7527 u28 28),(R u65 Z22 65)⟩,⟨(R u26 Z873 26),Z4640,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1911,(R Z5278 u22 22),Z1911,Z1911⟩,⟨(R (R Z2584 u52 52) u58 58),Z5842,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨Z290,Z3885,(R (R (R Z7746 u28 28) u52 52) u116 116),Z290⟩,⟨(R u7 Z1143 7),(R (R Z4926 u14 14) u22 22),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2068,Z5482,Z2068,Z2068⟩,⟨Z2840,Z6784,Z2840,Z2840⟩⟩,⟨⟨(R u26 Z450 26),(R Z4209 u22 22),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5042 u14 14),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2234,Z5700,Z2234,Z2234⟩,⟨(R u121 Z3060 121),Z6875,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4492,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1753,(R Z5165 u84 84),Z1753,Z1753⟩,⟨Z2413,Z5776,Z2413,Z2413⟩,⟨Z3443,Z7212,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3761,(R Z7592 u28 28),(R u1 Z39 1)⟩,⟨Z926,Z4671,Z926,Z926⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5294 u22 22),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2638 u52 52),Z5859,(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4063 u14 14),Z7787,(R u71 Z321 71)⟩,⟨Z1201,(R Z4959 u14 14),Z1201,Z1201⟩,⟨(R u57 Z2093 57),Z5503,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2874,Z6802,Z2874,Z2874⟩⟩,⟨⟨(R Z518 u12 12),(R Z4229 u22 22),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u96 Z1589 96),(R (R Z5063 u22 22) u84 84),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2254,Z5719,Z2254,Z2254⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z6969 u52 52) u116 116),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z739 71),Z4531,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1788,(R Z5188 u84 84),Z1788,Z1788⟩,⟨Z2440,Z5793,Z2440,Z2440⟩,⟨Z3519,Z7275,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3806,Z7629,(R u65 Z71 65)⟩,⟨Z976,Z4702,Z976,Z976⟩,⟨(R u7 Z1987 7),(R Z5310 u22 22),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6722,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4114 u14 14),Z7823,(R u7 Z338 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5000 u14 14),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2145,Z5666,Z2145,Z2145⟩,⟨(R u57 Z2941 57),(R (R Z6827 u52 52) u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4250 u22 22),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u1 Z1666 1),(R Z5127 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2280,Z5737,Z2280,Z2280⟩,⟨Z3333,(R (R Z7034 u52 52) u116 116),Z3333,Z3333⟩⟩,⟨⟨Z788,Z4573,Z788,Z788⟩,⟨Z1823,(R Z5221 u22 22),Z1823,Z1823⟩,⟨(R (R Z2475 u46 46) u64 64),Z5809,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3606,(R Z7401 u28 28),Z3606,Z3606⟩⟩⟩,⟨⟨⟨Z194,Z3854,(R Z7696 u28 28),Z194⟩,⟨Z1105,(R (R (R Z4904 u14 14) u22 22) u84 84),Z1105,Z1105⟩,⟨(R u71 Z2023 71),Z5464,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u118 Z2815 118) 126),Z6759,(R u126 (R u118 Z2815 118) 126),(R u126 (R u118 Z2815 118) 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4159 u84 84),Z7845,(R u71 Z370 71)⟩,⟨Z1378,(R Z5022 u14 14),Z1378,Z1378⟩,⟨Z2196,Z5683,Z2196,Z2196⟩,⟨(R u57 Z3022 57),Z6848,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z598 76),Z4362,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1720,(R Z5146 u84 84),Z1720,Z1720⟩,⟨(R (R Z2320 u46 46) u61 61),Z5757,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3384,Z7154,Z3384,Z3384⟩⟩,⟨⟨(R u1 Z823 1),Z4606,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1865 u116 116),(R Z5262 u22 22),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u57 Z2515 57),Z5825,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3661,Z7479,Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3674,(R Z7491 u28 28),(R u1 Z5 1)⟩,⟨(R u65 Z843 65),Z4615,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1870 u116 116),(R Z5267 u22 22),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u57 Z2525 57),Z5831,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3862,Z7714,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1114,(R (R Z4912 u14 14) u84 84),Z1114,Z1114⟩,⟨Z2044,Z5471,Z2044,Z2044⟩,⟨Z2826,Z6768,Z2826,Z2826⟩⟩,⟨⟨(R u1 Z398 1),(R Z4180 u84 84),Z7850,(R u1 Z398 1)⟩,⟨Z1391,(R Z5028 u14 14),Z1391,Z1391⟩,⟨Z2210,Z5689,Z2210,Z2210⟩,⟨(R u57 Z3033 57),Z6857,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z629,Z4474,Z629,Z629⟩,⟨Z1730,(R Z5153 u84 84),Z1730,Z1730⟩,⟨(R (R Z2344 u110 110) u125 125),Z5764,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3412,(R (R Z7165 u52 52) u116 116),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3733,Z7549,(R u65 Z27 65)⟩,⟨Z897,Z4650,Z897,Z897⟩,⟨Z1922,(R Z5283 u22 22),Z1922,Z1922⟩,⟨Z2596,Z5848,Z2596,Z2596⟩⟩,⟨⟨Z296,Z3931,(R Z7754 u28 28),Z296⟩,⟨(R u71 Z1161 71),(R (R Z4931 u14 14) u22 22),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2076,Z5488,Z2076,Z2076⟩,⟨Z2853,Z6789,Z2853,Z2853⟩⟩,⟨⟨Z473,(R Z4214 u22 22),Z473,Z473⟩,⟨Z1572,(R Z5047 u14 14),Z1572,Z1572⟩,⟨Z2239,Z5705,Z2239,Z2239⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z6881 u52 52) u116 116),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),Z4503,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1759,(R Z5170 u84 84),Z1759,Z1759⟩,⟨Z2428,Z5781,Z2428,Z2428⟩,⟨Z3471,(R (R Z7225 u52 52) u116 116),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3778,(R (R Z7610 u52 52) u116 116),(R u1 Z44 1)⟩,⟨Z940,Z4682,Z940,Z940⟩,⟨Z1957,(R Z5299 u22 22),Z1957,Z1957⟩,⟨(R Z2661 u116 116),Z5866,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4094 u14 14),(R (R Z7806 u52 52) u116 116),(R u71 Z327 71)⟩,⟨(R u96 Z1217 96),(R Z4964 u14 14),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u121 Z2112 121),Z5653,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2888,Z6810,Z2888,Z2888⟩⟩,⟨⟨(R u76 Z526 76),(R Z4237 u22 22),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u96 Z1637 96),(R (R Z5069 u22 22) u84 84),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2269,Z5724,Z2269,Z2269⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z6995 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z748 71),Z4546,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1799,(R Z5210 u22 22),Z1799,Z1799⟩,⟨Z2448,Z5798,Z2448,Z2448⟩,⟨Z3546,Z7287,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3826,Z7661,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1044 u22 22) u29 29),Z4710,(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨(R u7 Z1996 7),Z5445,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u118 Z2755 118),Z6731,(R u118 Z2755 118),(R u118 Z2755 118)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4120 u14 14),(R (R Z7830 u52 52) u116 116),(R u7 Z343 7)⟩,⟨(R u30 (R u26 Z1305 26) 30),(R Z5011 u14 14),(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5671,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2955 121),Z6833,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z587 76),Z4323,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u65 Z1694 65),(R Z5132 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2285,Z5742,Z2285,Z2285⟩,⟨Z3351,Z7100,Z3351,Z3351⟩⟩,⟨⟨(R u76 Z797 76),Z4586,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1833,(R Z5251 u22 22),Z1833,Z1833⟩,⟨Z2485,Z5814,Z2485,Z2485⟩,⟨Z3620,(R (R Z7421 u52 52) u116 116),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3696,Z7506,(R u1 Z14 1)⟩,⟨(R u65 Z851 65),Z4627,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1893,(R Z5271 u22 22),Z1893,Z1893⟩,⟨(R u121 Z2544 121),Z5835,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z247,Z3868,(R (R Z7728 u52 52) u116 116),Z247⟩,⟨(R Z1123 u94 94),(R (R Z4916 u14 14) u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2052,Z5475,Z2052,Z2052⟩,⟨Z2830,(R (R Z6777 u52 52) u116 116),Z2830,Z2830⟩⟩,⟨⟨(R u65 Z421 65),(R Z4185 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1427 96),(R Z5032 u14 14),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2220,Z5693,Z2220,Z2220⟩,⟨(R u121 Z3047 121),Z6864,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u93 Z641 93),Z4479,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1735,(R Z5157 u84 84),Z1735,Z1735⟩,⟨Z2402,Z5768,Z2402,Z2402⟩,⟨Z3422,(R (R Z7172 u52 52) u116 116),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3739,Z7561,(R u65 Z32 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4658,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1928,(R Z5287 u22 22),Z1928,Z1928⟩,⟨Z2625,Z5852,Z2625,Z2625⟩⟩,⟨⟨(R u7 Z304 7),Z3963,(R Z7762 u28 28),(R u7 Z304 7)⟩,⟨(R u71 Z1169 71),(R (R Z4935 u14 14) u22 22),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2080,Z5493,Z2080,Z2080⟩,⟨Z2862,Z6794,Z2862,Z2862⟩⟩,⟨⟨Z484,(R Z4222 u22 22),Z484,Z484⟩,⟨(R u96 (R u93 Z1580 93) 96),(R Z5052 u14 14),(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨Z2243,Z5711,Z2243,Z2243⟩,⟨(R (R Z3120 u122 122) u128 128),Z6920,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z719 7),Z4510,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1763,(R Z5176 u84 84),Z1763,Z1763⟩,⟨Z2432,Z5785,Z2432,Z2432⟩,⟨Z3495,(R Z7253 u28 28),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3784,(R (R Z7616 u52 52) u116 116),(R u65 Z64 65)⟩,⟨(R Z964 u84 84),Z4688,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u118 Z1966 118),(R Z5303 u22 22),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2665,Z5871,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z331 71),(R Z4099 u14 14),Z7811,(R u71 Z331 71)⟩,⟨(R u96 Z1228 96),(R Z4993 u14 14),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u121 Z2121 121),Z5658,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6814,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4242 u22 22),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z5090 u84 84),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2273,Z5728,Z2273,Z2273⟩,⟨Z3317,(R (R Z7014 u52 52) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z779 u12 12) u14 14) u32 32),Z4561,(R (R (R Z779 u12 12) u14 14) u32 32),(R (R (R Z779 u12 12) u14 14) u32 32)⟩,⟨Z1815,(R Z5214 u22 22),Z1815,Z1815⟩,⟨Z2452,Z5802,Z2452,Z2452⟩,⟨Z3568,Z7325,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3830,Z7675,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u93 Z1054 93),Z4716,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u71 Z2012 71),Z5450,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u118 Z2800 118) 126),Z6741,(R u126 (R u118 Z2800 118) 126),(R u126 (R u118 Z2800 118) 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4130 u84 84),Z7834,(R u71 Z363 71)⟩,⟨Z1358,(R Z5015 u14 14),Z1358,Z1358⟩,⟨(R (R Z2183 u110 110) u122 122),Z5675,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u121 Z2962 121),(R Z6840 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z591 76),Z4338,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u65 Z1701 65),(R Z5136 u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2289,Z5748,Z2289,Z2289⟩,⟨Z3357,(R Z7130 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u96 (R u76 Z801 76) 96),Z4594,(R u96 (R u76 Z801 76) 96),(R u96 (R u76 Z801 76) 96)⟩,⟨Z1845,(R Z5255 u22 22),Z1845,Z1845⟩,⟨(R (R Z2503 u110 110) u128 128),Z5818,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3642,(R Z7450 u28 28),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3712,(R Z7523 u28 28),(R u65 Z19 65)⟩,⟨Z859,Z4635,Z859,Z859⟩,⟨Z1902,(R Z5275 u22 22),Z1902,Z1902⟩,⟨Z2560,Z5839,Z2560,Z2560⟩⟩,⟨⟨Z284,Z3882,(R Z7742 u28 28),Z284⟩,⟨(R u7 Z1137 7),(R (R Z4920 u14 14) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2061,Z5479,Z2061,Z2061⟩,⟨Z2834,Z6781,Z2834,Z2834⟩⟩,⟨⟨(R u65 Z430 65),(R Z4195 u22 22),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u93 Z1487 93),(R Z5038 u14 14),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2228,Z5697,Z2228,Z2228⟩,⟨(R u121 Z3057 121),Z6868,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z680,Z4487,Z680,Z680⟩,⟨Z1746,(R Z5162 u84 84),Z1746,Z1746⟩,⟨Z2407,Z5772,Z2407,Z2407⟩,⟨Z3428,(R (R Z7200 u52 52) u116 116),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3758,(R Z7578 u28 28),(R u1 Z36 1)⟩,⟨Z918,Z4666,Z918,Z918⟩,⟨(R Z1946 u46 46),(R Z5291 u22 22),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R Z2634 u52 52),Z5856,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4053 u14 14) u22 22),(R Z7767 u28 28),(R u71 Z318 71)⟩,⟨(R u71 Z1175 71),(R Z4956 u14 14),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2086 57),Z5497,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2869,Z6799,Z2869,Z2869⟩⟩,⟨⟨Z512,(R Z4226 u22 22),Z512,Z512⟩,⟨(R u96 Z1585 96),(R (R Z5058 u22 22) u84 84),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2248,Z5715,Z2248,Z2248⟩,⟨(R (R Z3232 u61 61) u64 64),Z6947,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z725 7),Z4524,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1773,(R Z5182 u84 84),Z1773,Z1773⟩,⟨Z2437,Z5789,Z2437,Z2437⟩,⟨Z3505,(R (R Z7270 u52 52) u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3801,Z7626,(R u65 Z68 65)⟩,⟨Z969,Z4695,Z969,Z969⟩,⟨(R u7 Z1981 7),(R Z5307 u22 22),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2738,Z6718,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z335 7),(R Z4107 u14 14),(R (R Z7817 u52 52) u116 116),(R u7 Z335 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z4997 u14 14),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u121 Z2128 121),Z5662,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z2929 u116 116) u128 128),Z6818,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4247 u22 22),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R Z5099 u84 84),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R u76 Z2277 76),Z5732,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3324,(R (R Z7029 u52 52) u116 116),Z3324,Z3324⟩⟩,⟨⟨(R (R (R Z784 u12 12) u14 14) u32 32),Z4566,(R (R (R Z784 u12 12) u14 14) u32 32),(R (R (R Z784 u12 12) u14 14) u32 32)⟩,⟨Z1819,(R Z5218 u22 22),Z1819,Z1819⟩,⟨Z2461,Z5806,Z2461,Z2461⟩,⟨Z3574,(R (R (R Z7360 u28 28) u52 52) u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z164,Z3837,(R Z7692 u28 28),Z164⟩,⟨(R u93 Z1067 93),Z4727,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u71 Z2019 71),Z5460,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u118 Z2809 118) 126),Z6750,(R u126 (R u118 Z2809 118) 126),(R u126 (R u118 Z2809 118) 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4150 u84 84),(R (R Z7842 u52 52) u116 116),(R u71 Z367 71)⟩,⟨Z1369,(R Z5019 u14 14),Z1369,Z1369⟩,⟨(R (R Z2188 u110 110) u122 122),Z5679,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u57 Z3019 57),(R Z6845 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u76 Z595 76),Z4354,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1714,(R Z5142 u84 84),Z1714,Z1714⟩,⟨(R (R Z2316 u46 46) u61 61),Z5753,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3376,Z7148,Z3376,Z3376⟩⟩,⟨⟨Z811,Z4599,Z811,Z811⟩,⟨Z1851,(R Z5259 u22 22),Z1851,Z1851⟩,⟨Z2507,Z5822,Z2507,Z2507⟩,⟨Z3651,(R (R Z7466 u52 52) u116 116),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,(R Z7528 u28 28),(R u65 Z23 65)⟩,⟨(R u26 Z878 26),Z4642,(R u26 Z878 26),(R u26 Z878 26)⟩,⟨Z1914,(R Z5279 u22 22),Z1914,Z1914⟩,⟨(R (R Z2585 u54 54) u58 58),Z5844,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z291,Z3886,(R Z7749 u28 28),Z291⟩,⟨(R u7 Z1146 7),(R (R Z4927 u14 14) u22 22),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2070,Z5483,Z2070,Z2070⟩,⟨Z2848,Z6785,Z2848,Z2848⟩⟩,⟨⟨(R u26 Z460 26),(R Z4210 u22 22),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5043 u14 14),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2235,Z5701,Z2235,Z2235⟩,⟨Z3069,(R (R Z6876 u52 52) u116 116),Z3069,Z3069⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4494,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1754,(R Z5166 u84 84),Z1754,Z1754⟩,⟨Z2415,Z5777,Z2415,Z2415⟩,⟨Z3445,(R (R Z7213 u52 52) u116 116),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3762,(R Z7593 u28 28),(R u1 Z40 1)⟩,⟨Z928,Z4675,Z928,Z928⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5295 u22 22),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2655,Z5860,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z322 71),(R Z4074 u14 14),Z7790,(R u71 Z322 71)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z4960 u14 14),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u57 Z2095 57),Z5504,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2875,(R (R Z6804 u52 52) u116 116),Z2875,Z2875⟩⟩,⟨⟨Z519,(R Z4230 u22 22),Z519,Z519⟩,⟨(R u93 Z1591 93),(R (R Z5064 u22 22) u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2256,Z5720,Z2256,Z2256⟩,⟨Z3254,Z6976,Z3254,Z3254⟩⟩,⟨⟨(R u71 Z740 71),Z4535,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1791,(R Z5189 u84 84),Z1791,Z1791⟩,⟨Z2441,Z5794,Z2441,Z2441⟩,⟨Z3521,(R (R Z7276 u52 52) u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z87,Z3808,(R (R Z7630 u52 52) u116 116),Z87⟩,⟨Z982,Z4703,Z982,Z982⟩,⟨(R u7 Z1990 7),(R Z5311 u22 22),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6723,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4115 u14 14),(R (R Z7825 u52 52) u116 116),(R u7 Z339 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5001 u14 14),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2151,Z5667,Z2151,Z2151⟩,⟨(R u57 Z2945 57),(R Z6829 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4251 u22 22),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u1 Z1672 1),(R Z5128 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u76 Z2281 76),Z5738,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3335,(R (R Z7036 u52 52) u116 116),Z3335,Z3335⟩⟩,⟨⟨(R u96 (R u76 Z790 76) 96),Z4575,(R u96 (R u76 Z790 76) 96),(R u96 (R u76 Z790 76) 96)⟩,⟨Z1825,(R Z5247 u22 22),Z1825,Z1825⟩,⟨(R (R Z2477 u46 46) u64 64),Z5810,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3609,(R (R Z7409 u52 52) u116 116),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3858,Z7705,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u118 Z1106 118),(R (R Z4906 u14 14) u84 84),(R u118 Z1106 118),(R u118 Z1106 118)⟩,⟨Z2030,Z5466,Z2030,Z2030⟩,⟨(R u126 (R u118 Z2816 118) 126),Z6760,(R u126 (R u118 Z2816 118) 126),(R u126 (R u118 Z2816 118) 126)⟩⟩,⟨⟨Z386,(R Z4162 u84 84),(R (R Z7846 u52 52) u116 116),Z386⟩,⟨Z1384,(R Z5023 u14 14),Z1384,Z1384⟩,⟨Z2198,Z5684,Z2198,Z2198⟩,⟨(R u57 Z3029 57),Z6849,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z599,Z4364,Z599,Z599⟩,⟨Z1723,(R Z5147 u84 84),Z1723,Z1723⟩,⟨Z2334,Z5758,Z2334,Z2334⟩,⟨Z3385,Z7155,Z3385,Z3385⟩⟩,⟨⟨(R u1 Z825 1),Z4607,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1866,(R Z5263 u22 22),Z1866,Z1866⟩,⟨(R u57 Z2516 57),Z5826,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3663,(R (R Z7481 u52 52) u116 116),Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3675,Z7494,(R u1 Z6 1)⟩,⟨(R u65 Z845 65),Z4618,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1871,(R Z5268 u22 22),Z1871,Z1871⟩,⟨(R u121 Z2535 121),Z5832,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3863,(R (R Z7716 u52 52) u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u118 Z1115 118),(R (R Z4913 u14 14) u84 84),(R u118 Z1115 118),(R u118 Z1115 118)⟩,⟨Z2045,Z5472,Z2045,Z2045⟩,⟨Z2827,Z6772,Z2827,Z2827⟩⟩,⟨⟨(R u1 Z402 1),(R Z4181 u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1392,(R Z5029 u14 14),Z1392,Z1392⟩,⟨Z2212,Z5690,Z2212,Z2212⟩,⟨(R u57 Z3034 57),Z6860,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u93 Z631 93),Z4475,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1731,(R Z5154 u84 84),Z1731,Z1731⟩,⟨(R (R Z2345 u110 110) u125 125),Z5765,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3413,Z7167,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3735,(R (R Z7550 u52 52) u116 116),(R u65 Z29 65)⟩,⟨Z909,Z4651,Z909,Z909⟩,⟨Z1923,(R Z5284 u22 22),Z1923,Z1923⟩,⟨(R u118 Z2605 118),Z5849,(R u118 Z2605 118),(R u118 Z2605 118)⟩⟩,⟨⟨Z297,Z3939,(R (R (R Z7757 u28 28) u52 52) u116 116),Z297⟩,⟨(R u71 Z1163 71),(R (R Z4932 u14 14) u22 22),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2077,Z5489,Z2077,Z2077⟩,⟨Z2856,Z6790,Z2856,Z2856⟩⟩,⟨⟨(R u76 Z477 76),(R Z4215 u22 22),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R Z1574 u29 29) u32 32),(R Z5049 u14 14),(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨Z2240,Z5706,Z2240,Z2240⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6882,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z713 7),Z4504,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1760,(R Z5171 u84 84),Z1760,Z1760⟩,⟨Z2429,Z5782,Z2429,Z2429⟩,⟨Z3472,Z7241,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3780,Z7613,(R u1 Z45 1)⟩,⟨Z943,Z4683,Z943,Z943⟩,⟨(R u118 Z1960 118),(R Z5300 u22 22),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R Z2662 u116 116),Z5868,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4095 u14 14),Z7808,(R u71 Z328 71)⟩,⟨(R u96 Z1222 96),(R Z4965 u14 14),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u121 Z2115 121),Z5654,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6811,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4238 u22 22),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u96 Z1638 96),(R (R Z5070 u22 22) u84 84),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2270,Z5725,Z2270,Z2270⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z6996 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z749 71),Z4552,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1805,(R Z5211 u22 22),Z1805,Z1805⟩,⟨Z2449,Z5799,Z2449,Z2449⟩,⟨Z3547,(R (R Z7288 u52 52) u116 116),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3827,(R (R Z7665 u52 52) u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1047 u22 22) u29 29),Z4711,(R (R Z1047 u22 22) u29 29),(R (R Z1047 u22 22) u29 29)⟩,⟨(R u7 Z1997 7),Z5446,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2758,Z6735,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4121 u22 22) u84 84),Z7831,(R u7 Z344 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5012 u14 14),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2164,Z5672,Z2164,Z2164⟩,⟨(R u121 Z2956 121),Z6834,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z588 76),Z4326,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u65 Z1695 65),(R Z5133 u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u76 Z2286 76),Z5745,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3352,Z7104,Z3352,Z3352⟩⟩,⟨⟨(R u96 Z798 96),Z4587,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1836,(R Z5252 u22 22),Z1836,Z1836⟩,⟨Z2489,Z5815,Z2489,Z2489⟩,⟨Z3632,Z7428,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3707,(R Z7512 u28 28),(R u1 Z15 1)⟩,⟨(R u65 Z853 65),Z4630,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1894,(R Z5272 u22 22),Z1894,Z1894⟩,⟨(R u121 Z2547 121),Z5836,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z3875,(R (R Z7732 u52 52) u116 116),(R (R Z268 u14 14) u22 22)⟩,⟨Z1129,(R (R Z4917 u14 14) u84 84),Z1129,Z1129⟩,⟨Z2054,Z5476,Z2054,Z2054⟩,⟨Z2831,Z6778,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z422 65),(R Z4186 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u76 Z1430 76),(R Z5034 u14 14),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2221,Z5694,Z2221,Z2221⟩,⟨(R u121 Z3048 121),Z6865,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u93 Z644 93),Z4482,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1740,(R Z5158 u84 84),Z1740,Z1740⟩,⟨Z2404,Z5769,Z2404,Z2404⟩,⟨Z3424,Z7184,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3754,(R (R Z7562 u52 52) u116 116),(R u65 Z33 65)⟩,⟨(R Z915 u90 90),Z4659,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1931,(R Z5288 u22 22),Z1931,Z1931⟩,⟨Z2626,Z5853,Z2626,Z2626⟩⟩,⟨⟨(R u7 Z306 7),Z3967,(R Z7763 u28 28),(R u7 Z306 7)⟩,⟨(R u71 Z1171 71),(R (R Z4936 u14 14) u22 22),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2081,Z5494,Z2081,Z2081⟩,⟨Z2865,Z6795,Z2865,Z2865⟩⟩,⟨⟨(R Z491 u90 90),(R Z4223 u22 22),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u96 (R u93 Z1581 93) 96),(R Z5053 u14 14),(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨Z2244,Z5712,Z2244,Z2244⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),Z6925,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z720 7),Z4511,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1764,(R Z5177 u84 84),Z1764,Z1764⟩,⟨Z2433,Z5786,Z2433,Z2433⟩,⟨Z3498,(R Z7254 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3786,(R (R Z7621 u52 52) u116 116),(R u65 Z65 65)⟩,⟨(R Z966 u84 84),Z4689,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u118 Z1969 118),(R Z5304 u22 22),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2719,Z5872,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z332 71),(R Z4102 u14 14),Z7812,(R u71 Z332 71)⟩,⟨(R Z1231 u84 84),(R Z4994 u14 14),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u121 Z2123 121),Z5659,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u118 Z2908 118),Z6815,(R u118 Z2908 118),(R u118 Z2908 118)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4243 u22 22),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z5093 u84 84),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2274,Z5729,Z2274,Z2274⟩,⟨Z3319,Z7018,Z3319,Z3319⟩⟩,⟨⟨(R (R Z780 u12 12) u14 14),Z4562,(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨Z1816,(R Z5215 u22 22),Z1816,Z1816⟩,⟨Z2453,Z5803,Z2453,Z2453⟩,⟨Z3569,Z7337,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3831,(R (R Z7676 u52 52) u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u93 Z1058 93),Z4719,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u71 Z2013 71),Z5451,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u118 Z2803 118) 126),Z6743,(R u126 (R u118 Z2803 118) 126),(R u126 (R u118 Z2803 118) 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4142 u84 84),(R (R Z7835 u52 52) u116 116),(R u71 Z364 71)⟩,⟨(R Z1363 u28 28),(R Z5016 u14 14),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2185 u110 110) u122 122),Z5676,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R u121 Z2963 121),(R Z6841 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z592 76),Z4342,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u65 Z1703 65),(R Z5137 u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2295,Z5749,Z2295,Z2295⟩,⟨Z3372,(R Z7132 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u76 Z802 76),Z4595,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1846,(R Z5256 u22 22),Z1846,Z1846⟩,⟨(R (R Z2504 u110 110) u128 128),Z5819,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3644,(R (R (R Z7451 u28 28) u52 52) u116 116),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3713,(R Z7525 u28 28),(R u65 Z20 65)⟩,⟨Z864,Z4638,Z864,Z864⟩,⟨Z1905,(R Z5276 u22 22),Z1905,Z1905⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z5840,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z287,Z3883,(R Z7743 u28 28),Z287⟩,⟨(R u7 Z1139 7),(R (R Z4922 u14 14) u22 22),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2064,Z5480,Z2064,Z2064⟩,⟨Z2836,Z6782,Z2836,Z2836⟩⟩,⟨⟨(R u65 Z431 65),(R Z4206 u22 22),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u93 Z1490 93),(R Z5040 u14 14),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2232,Z5698,Z2232,Z2232⟩,⟨(R u121 Z3058 121),(R (R Z6872 u52 52) u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z689,Z4490,Z689,Z689⟩,⟨Z1749,(R Z5163 u84 84),Z1749,Z1749⟩,⟨Z2409,Z5773,Z2409,Z2409⟩,⟨Z3430,Z7208,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3759,(R (R Z7586 u52 52) u116 116),(R u1 Z37 1)⟩,⟨Z919,Z4667,Z919,Z919⟩,⟨(R Z1947 u54 54),(R Z5292 u22 22),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R Z2635 u52 52),Z5857,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4055 u14 14) u22 22),(R (R (R Z7768 u28 28) u52 52) u116 116),(R u71 Z319 71)⟩,⟨Z1182,(R Z4957 u14 14),Z1182,Z1182⟩,⟨(R u57 Z2089 57),Z5498,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2872,Z6800,Z2872,Z2872⟩⟩,⟨⟨(R Z514 u12 12),(R Z4227 u22 22),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u96 Z1586 96),(R (R Z5061 u22 22) u84 84),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2250,Z5716,Z2250,Z2250⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z6957 u52 52) u116 116),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z733 71),Z4526,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1779,(R Z5185 u84 84),Z1779,Z1779⟩,⟨Z2438,Z5790,Z2438,Z2438⟩,⟨Z3512,Z7273,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3803,Z7627,(R u65 Z69 65)⟩,⟨Z971,Z4698,Z971,Z971⟩,⟨(R u7 Z1984 7),(R Z5308 u22 22),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6720,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4111 u14 14),Z7819,(R u7 Z336 7)⟩,⟨(R u121 Z1276 121),(R Z4998 u14 14),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2136,Z5663,Z2136,Z2136⟩,⟨(R u57 Z2939 57),Z6822,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4248 u22 22),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1659,(R Z5100 u84 84),Z1659,Z1659⟩,⟨(R u76 Z2278 76),Z5734,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3326,Z7031,Z3326,Z3326⟩⟩,⟨⟨(R u76 Z785 76),Z4570,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1820,(R Z5219 u22 22),Z1820,Z1820⟩,⟨Z2463,Z5807,Z2463,Z2463⟩,⟨Z3575,Z7392,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3839,(R Z7693 u28 28),(R u76 Z185 76)⟩,⟨Z1072,Z4730,Z1072,Z1072⟩,⟨(R u71 Z2021 71),Z5462,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u118 Z2812 118) 126),Z6755,(R u126 (R u118 Z2812 118) 126),(R u126 (R u118 Z2812 118) 126)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4154 u84 84),Z7843,(R u71 Z368 71)⟩,⟨Z1372,(R Z5020 u14 14),Z1372,Z1372⟩,⟨Z2189,Z5680,Z2189,Z2189⟩,⟨(R u57 Z3020 57),(R (R (R Z6846 u28 28) u52 52) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z596 76),Z4356,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1715,(R Z5144 u84 84),Z1715,Z1715⟩,⟨(R (R Z2318 u46 46) u61 61),Z5754,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3380,(R (R Z7150 u52 52) u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u1 Z814 1),Z4602,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1857,(R Z5260 u22 22),Z1857,Z1857⟩,⟨(R u57 Z2509 57),Z5823,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3656,Z7471,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3722,(R (R (R Z7529 u28 28) u52 52) u116 116),(R u65 Z24 65)⟩,⟨(R u26 Z879 26),Z4643,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1919,(R Z5280 u22 22),Z1919,Z1919⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z5845,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z293,(R Z3899 u14 14),(R Z7750 u28 28),Z293⟩,⟨(R u7 Z1148 7),(R (R Z4928 u14 14) u22 22),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2071,Z5484,Z2071,Z2071⟩,⟨Z2849,Z6786,Z2849,Z2849⟩⟩,⟨⟨(R (R Z462 u12 12) u14 14),(R Z4211 u22 22),(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5044 u14 14),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2236,Z5702,Z2236,Z2236⟩,⟨Z3071,Z6877,Z3071,Z3071⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4495,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1755,(R Z5167 u84 84),Z1755,Z1755⟩,⟨Z2418,Z5778,Z2418,Z2418⟩,⟨Z3446,Z7220,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3763,(R Z7594 u28 28),(R u1 Z41 1)⟩,⟨Z932,Z4677,Z932,Z932⟩,⟨Z1951,(R Z5296 u22 22),Z1951,Z1951⟩,⟨Z2658,Z5861,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z324 71),(R Z4076 u14 14),Z7791,(R u71 Z324 71)⟩,⟨(R (R Z1206 u22 22) u32 32),(R Z4961 u14 14),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨(R u57 Z2097 57),Z5505,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2876,Z6805,Z2876,Z2876⟩⟩,⟨⟨(R u76 Z522 76),(R Z4231 u22 22),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u93 Z1592 93),(R (R Z5065 u22 22) u84 84),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2259,Z5721,Z2259,Z2259⟩,⟨Z3255,(R Z6982 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R u71 Z742 71),Z4537,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1793,(R Z5190 u84 84),Z1793,Z1793⟩,⟨Z2443,Z5795,Z2443,Z2443⟩,⟨Z3522,Z7283,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z88,Z3823,Z7631,Z88⟩,⟨(R (R Z992 u28 28) u52 52),Z4704,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u7 Z1992 7),(R Z5312 u22 22),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2745 u61 61),Z6724,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4116 u14 14),Z7826,(R u7 Z340 7)⟩,⟨(R u30 (R u26 Z1293 26) 30),(R Z5006 u14 14),(R u30 (R u26 Z1293 26) 30),(R u30 (R u26 Z1293 26) 30)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5668,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z2946 57),Z6830,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4252 u22 22),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u1 Z1675 1),(R Z5129 u84 84),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2282,Z5739,Z2282,Z2282⟩,⟨Z3337,Z7050,Z3337,Z3337⟩⟩,⟨⟨(R u76 Z791 76),Z4578,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1827,(R Z5248 u22 22),Z1827,Z1827⟩,⟨(R (R Z2478 u46 46) u64 64),Z5811,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3610,Z7416,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3859,Z7708,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1108,(R (R Z4909 u14 14) u84 84),Z1108,Z1108⟩,⟨Z2035,Z5467,Z2035,Z2035⟩,⟨(R u126 (R u118 Z2818 118) 126),Z6761,(R u126 (R u118 Z2818 118) 126),(R u126 (R u118 Z2818 118) 126)⟩⟩,⟨⟨Z387,(R Z4163 u84 84),Z7847,Z387⟩,⟨Z1388,(R Z5024 u14 14),Z1388,Z1388⟩,⟨Z2200,Z5685,Z2200,Z2200⟩,⟨(R u57 Z3030 57),Z6851,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),Z4366,(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1724,(R Z5148 u84 84),Z1724,Z1724⟩,⟨Z2336,Z5759,Z2336,Z2336⟩,⟨Z3386,(R (R Z7156 u52 52) u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u1 Z827 1),Z4610,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1867 u116 116),(R Z5264 u22 22),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u57 Z2518 57),Z5827,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3668,Z7483,Z3668,Z3668⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3677,Z7497,(R u1 Z7 1)⟩,⟨(R u65 Z847 65),Z4623,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1879,(R Z5269 u22 22),Z1879,Z1879⟩,⟨(R u121 Z2541 121),Z5833,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3864,Z7723,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u118 Z1118 118),(R (R Z4914 u14 14) u84 84),(R u118 Z1118 118),(R u118 Z1118 118)⟩,⟨Z2047,Z5473,Z2047,Z2047⟩,⟨Z2828,Z6773,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z415 65),(R Z4182 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1393,(R Z5030 u14 14),Z1393,Z1393⟩,⟨Z2213,Z5691,Z2213,Z2213⟩,⟨(R u121 Z3045 121),(R (R Z6861 u52 52) u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z632,Z4477,Z632,Z632⟩,⟨Z1732,(R Z5155 u84 84),Z1732,Z1732⟩,⟨(R (R Z2346 u110 110) u125 125),Z5766,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3415,(R (R Z7168 u52 52) u116 116),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3737,(R (R Z7555 u52 52) u116 116),(R u65 Z30 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4654,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1924,(R Z5285 u22 22),Z1924,Z1924⟩,⟨(R (R Z2610 u116 116) u122 122),Z5850,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨Z298,Z3947,(R Z7759 u28 28),Z298⟩,⟨(R u71 Z1165 71),(R (R Z4933 u14 14) u22 22),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2078,Z5491,Z2078,Z2078⟩,⟨Z2859,(R (R Z6791 u52 52) u116 116),Z2859,Z2859⟩⟩,⟨⟨(R u76 Z479 76),(R Z4219 u22 22),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R Z1577 u29 29) u32 32),(R Z5050 u14 14),(R (R Z1577 u29 29) u32 32),(R (R Z1577 u29 29) u32 32)⟩,⟨Z2241,Z5707,Z2241,Z2241⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R Z6883 u52 52) u116 116),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z714 7),Z4506,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1761,(R Z5172 u84 84),Z1761,Z1761⟩,⟨Z2430,Z5783,Z2430,Z2430⟩,⟨Z3473,(R (R Z7246 u52 52) u116 116),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3782,Z7614,(R u65 Z62 65)⟩,⟨Z958,Z4686,Z958,Z958⟩,⟨(R u118 Z1962 118),(R Z5301 u22 22),(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R Z2663 u116 116),Z5869,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4097 u14 14),Z7809,(R u71 Z329 71)⟩,⟨(R u96 Z1223 96),(R Z4991 u14 14),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u121 Z2117 121),Z5655,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6812,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z545,(R Z4239 u22 22),Z545,Z545⟩,⟨(R u96 Z1640 96),(R (R Z5071 u22 22) u84 84),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2271,Z5726,Z2271,Z2271⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z6998 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z751 71),Z4554,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1813,(R Z5212 u22 22),Z1813,Z1813⟩,⟨Z2450,Z5800,Z2450,Z2450⟩,⟨Z3550,(R (R Z7292 u52 52) u116 116),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3828,(R (R Z7671 u52 52) u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1048 u22 22) u29 29),Z4714,(R (R Z1048 u22 22) u29 29),(R (R Z1048 u22 22) u29 29)⟩,⟨(R u71 Z2007 71),Z5447,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2761,(R Z6738 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4122 u22 22) u84 84),(R (R Z7832 u52 52) u116 116),(R u71 Z361 71)⟩,⟨Z1341,(R Z5013 u14 14),Z1341,Z1341⟩,⟨Z2171,Z5673,Z2171,Z2171⟩,⟨(R u121 Z2957 121),Z6835,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z589 76),Z4330,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u65 Z1698 65),(R Z5134 u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u76 Z2287 76),Z5746,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3353,(R (R Z7105 u52 52) u116 116),Z3353,Z3353⟩⟩,⟨⟨Z799,Z4590,Z799,Z799⟩,⟨(R Z1839 u52 52),(R Z5253 u22 22),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2498,Z5816,Z2498,Z2498⟩,⟨Z3635,(R (R Z7442 u52 52) u116 116),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3708,Z7516,(R u1 Z16 1)⟩,⟨(R u65 Z854 65),Z4631,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1897,(R Z5273 u22 22),Z1897,Z1897⟩,⟨(R u121 Z2548 121),Z5837,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R Z269 u14 14),Z3880,(R (R (R Z7739 u28 28) u52 52) u116 116),(R Z269 u14 14)⟩,⟨(R u7 Z1132 7),(R (R Z4918 u14 14) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2055,Z5477,Z2055,Z2055⟩,⟨Z2832,Z6779,Z2832,Z2832⟩⟩,⟨⟨(R u65 Z424 65),(R Z4187 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 (R u76 Z1439 76) 96),(R Z5035 u14 14),(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨Z2223,Z5695,Z2223,Z2223⟩,⟨(R u121 Z3055 121),Z6866,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z647,Z4484,Z647,Z647⟩,⟨Z1741,(R Z5159 u84 84),Z1741,Z1741⟩,⟨Z2405,Z5770,Z2405,Z2405⟩,⟨Z3425,(R (R Z7186 u52 52) u116 116),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,(R (R Z7564 u52 52) u116 116),(R u65 Z34 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z4662,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1937,(R Z5289 u22 22),Z1937,Z1937⟩,⟨Z2629,Z5854,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4050 u14 14) u84 84),(R (R (R Z7764 u28 28) u52 52) u116 116),(R u7 Z316 7)⟩,⟨(R u71 Z1172 71),(R Z4954 u14 14),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2082,Z5495,Z2082,Z2082⟩,⟨Z2866,(R Z6796 u28 28),Z2866,Z2866⟩⟩,⟨⟨Z493,(R Z4224 u22 22),Z493,Z493⟩,⟨(R u96 (R u93 Z1582 93) 96),(R Z5054 u14 14),(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨Z2245,Z5713,Z2245,Z2245⟩,⟨Z3211,Z6926,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z722 7),Z4514,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1767,(R Z5180 u84 84),Z1767,Z1767⟩,⟨Z2434,Z5787,Z2434,Z2434⟩,⟨Z3501,(R (R (R Z7255 u28 28) u52 52) u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3787,Z7623,(R u65 Z66 65)⟩,⟨(R Z967 u84 84),Z4691,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1972 u110 110),(R Z5305 u22 22),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2731,Z6714,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z333 71),(R Z4103 u14 14),(R (R Z7813 u52 52) u116 116),(R u71 Z333 71)⟩,⟨Z1235,(R Z4995 u14 14),Z1235,Z1235⟩,⟨(R u121 Z2125 121),Z5660,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2914,(R (R Z6816 u52 52) u116 116),Z2914,Z2914⟩⟩,⟨⟨(R u76 Z576 76),(R Z4245 u22 22),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R Z5095 u84 84),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R u76 Z2275 76),Z5730,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3321,(R (R Z7020 u52 52) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R (R (R Z781 u12 12) u14 14) u32 32),Z4563,(R (R (R Z781 u12 12) u14 14) u32 32),(R (R (R Z781 u12 12) u14 14) u32 32)⟩,⟨Z1817,(R Z5216 u22 22),Z1817,Z1817⟩,⟨Z2454,Z5804,Z2454,Z2454⟩,⟨Z3570,Z7338,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3833,(R (R Z7687 u52 52) u116 116),(R Z162 u12 12)⟩,⟨(R u93 Z1060 93),Z4722,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u71 Z2016 71),Z5452,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u118 Z2806 118) 126),Z6744,(R u126 (R u118 Z2806 118) 126),(R u126 (R u118 Z2806 118) 126)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4145 u84 84),Z7837,(R u71 Z365 71)⟩,⟨(R Z1364 u28 28),(R Z5017 u14 14),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2186 u122 122),Z5677,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z6843 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u76 Z593 76),Z4346,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u65 Z1704 65),(R Z5138 u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2306,Z5750,Z2306,Z2306⟩,⟨Z3373,(R Z7134 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u96 (R u76 Z803 76) 96),Z4596,(R u96 (R u76 Z803 76) 96),(R u96 (R u76 Z803 76) 96)⟩,⟨Z1848,(R Z5257 u22 22),Z1848,Z1848⟩,⟨(R Z2505 u128 128),Z5820,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3645,Z7464,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3716,(R Z7526 u28 28),(R u65 Z21 65)⟩,⟨Z868,Z4639,Z868,Z868⟩,⟨Z1908,(R Z5277 u22 22),Z1908,Z1908⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z5841,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z288,Z3884,(R Z7745 u28 28),Z288⟩,⟨(R u7 Z1141 7),(R (R Z4925 u14 14) u22 22),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2067,Z5481,Z2067,Z2067⟩,⟨Z2839,(R Z6783 u28 28),Z2839,Z2839⟩⟩,⟨⟨Z440,(R Z4207 u22 22),Z440,Z440⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5041 u14 14),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2233,Z5699,Z2233,Z2233⟩,⟨(R u121 Z3059 121),Z6874,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z699 u94 94),Z4491,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1752,(R Z5164 u84 84),Z1752,Z1752⟩,⟨Z2411,Z5775,Z2411,Z2411⟩,⟨Z3441,Z7211,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3760,(R Z7590 u28 28),(R u1 Z38 1)⟩,⟨Z922,Z4670,Z922,Z922⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5293 u22 22),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2637 u52 52),Z5858,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4062 u14 14),(R (R Z7780 u52 52) u116 116),(R u71 Z320 71)⟩,⟨Z1189,(R Z4958 u14 14),Z1189,Z1189⟩,⟨(R u57 Z2091 57),Z5501,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2873,Z6801,Z2873,Z2873⟩⟩,⟨⟨(R Z515 u12 12),(R Z4228 u22 22),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u96 Z1588 96),(R (R Z5062 u22 22) u84 84),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2253,Z5717,Z2253,Z2253⟩,⟨(R (R Z3234 u61 61) u64 64),Z6964,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z736 71),Z4530,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1787,(R Z5187 u84 84),Z1787,Z1787⟩,⟨Z2439,Z5791,Z2439,Z2439⟩,⟨Z3515,Z7274,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3805,(R (R Z7628 u52 52) u116 116),(R u65 Z70 65)⟩,⟨Z973,Z4699,Z973,Z973⟩,⟨(R u7 Z1986 7),(R Z5309 u22 22),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6721 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4113 u14 14),(R (R Z7821 u52 52) u116 116),(R u7 Z337 7)⟩,⟨(R u121 Z1277 121),(R Z4999 u14 14),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2140,Z5665,Z2140,Z2140⟩,⟨(R u57 Z2940 57),Z6823,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4249 u22 22),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u1 Z1663 1),(R Z5101 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2279,Z5736,Z2279,Z2279⟩,⟨Z3328,(R (R Z7032 u52 52) u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u96 Z787 96),Z4571,(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1822,(R Z5220 u22 22),Z1822,Z1822⟩,⟨Z2472,Z5808,Z2472,Z2472⟩,⟨Z3579,(R (R Z7393 u52 52) u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3840,(R (R (R Z7695 u28 28) u52 52) u116 116),(R Z190 u84 84)⟩,⟨Z1103,Z4732,Z1103,Z1103⟩,⟨(R u71 Z2022 71),Z5463,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u118 Z2813 118) 126),Z6757,(R u126 (R u118 Z2813 118) 126),(R u126 (R u118 Z2813 118) 126)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4158 u84 84),(R (R Z7844 u52 52) u116 116),(R u71 Z369 71)⟩,⟨Z1376,(R Z5021 u14 14),Z1376,Z1376⟩,⟨Z2194,Z5681,Z2194,Z2194⟩,⟨(R u57 Z3021 57),(R Z6847 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z597 76),Z4358,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1717,(R Z5145 u84 84),Z1717,Z1717⟩,⟨(R (R Z2319 u46 46) u61 61),Z5755,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3382,Z7153,Z3382,Z3382⟩⟩,⟨⟨(R u1 Z817 1),Z4603,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1862,(R Z5261 u22 22),Z1862,Z1862⟩,⟨(R u57 Z2512 57),Z5824,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3658,(R (R Z7472 u52 52) u116 116),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3725,(R (R Z7537 u52 52) u116 116),(R u65 Z25 65)⟩,⟨(R u26 Z884 26),Z4644,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1920,(R Z5281 u22 22),Z1920,Z1920⟩,⟨(R u118 Z2592 118),Z5846,(R u118 Z2592 118),(R u118 Z2592 118)⟩⟩,⟨⟨Z294,(R Z3903 u84 84),(R Z7751 u28 28),Z294⟩,⟨(R u7 Z1149 7),(R (R Z4929 u14 14) u22 22),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2073,Z5486,Z2073,Z2073⟩,⟨Z2850,Z6787,Z2850,Z2850⟩⟩,⟨⟨(R u76 Z467 76),(R Z4212 u22 22),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1553,(R Z5045 u14 14),Z1553,Z1553⟩,⟨Z2237,Z5703,Z2237,Z2237⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6878,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4499,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1756,(R Z5168 u84 84),Z1756,Z1756⟩,⟨Z2426,Z5779,Z2426,Z2426⟩,⟨Z3469,Z7223,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3775,(R (R (R Z7595 u28 28) u52 52) u116 116),(R u1 Z42 1)⟩,⟨Z935,Z4679,Z935,Z935⟩,⟨(R u118 Z1953 118),(R Z5297 u22 22),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2659,Z5862,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z325 71),(R Z4082 u14 14),(R (R Z7792 u52 52) u116 116),(R u71 Z325 71)⟩,⟨(R u96 Z1210 96),(R Z4962 u14 14),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u57 Z2100 57),Z5506,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2877,Z6807,Z2877,Z2877⟩⟩,⟨⟨(R u76 Z523 76),(R Z4234 u22 22),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u93 Z1594 93),(R (R Z5066 u22 22) u84 84),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2264 u12 12),Z5722,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3256,(R (R Z6990 u52 52) u116 116),Z3256,Z3256⟩⟩,⟨⟨(R u71 Z745 71),Z4539,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1796,(R Z5191 u84 84),Z1796,Z1796⟩,⟨Z2444,Z5796,Z2444,Z2444⟩,⟨Z3524,(R (R Z7285 u52 52) u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3824,(R (R Z7632 u52 52) u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z994 u28 28) u52 52),Z4706,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u7 Z1993 7),Z5443,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u118 Z2748 118),Z6728,(R u118 Z2748 118),(R u118 Z2748 118)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4118 u14 14),Z7827,(R u7 Z341 7)⟩,⟨(R u30 (R u26 Z1294 26) 30),(R Z5008 u14 14),(R u30 (R u26 Z1294 26) 30),(R u30 (R u26 Z1294 26) 30)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5669,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z2947 57),Z6831,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z585 76),Z4321,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u65 Z1689 65),(R Z5130 u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u76 Z2283 76),Z5740,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3339,Z7079,Z3339,Z3339⟩⟩,⟨⟨(R u76 Z795 76),Z4579,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1829,(R Z5249 u22 22),Z1829,Z1829⟩,⟨(R Z2479 u64 64),Z5812,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3611,Z7419,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3860,(R (R Z7710 u52 52) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u118 Z1109 118),(R (R Z4910 u14 14) u84 84),(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨Z2041,Z5468,Z2041,Z2041⟩,⟨(R u118 Z2821 118),(R (R Z6762 u52 52) u116 116),(R u118 Z2821 118),(R u118 Z2821 118)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4170 u84 84),(R (R Z7848 u52 52) u116 116),(R u1 Z389 1)⟩,⟨Z1389,(R Z5025 u14 14),Z1389,Z1389⟩,⟨Z2204,Z5686,Z2204,Z2204⟩,⟨(R u57 Z3031 57),Z6853,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z621 u14 14),Z4469,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1726,(R Z5150 u84 84),Z1726,Z1726⟩,⟨Z2339,Z5760,Z2339,Z2339⟩,⟨Z3388,Z7160,Z3388,Z3388⟩⟩,⟨⟨(R u1 Z828 1),Z4612,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1868 u116 116),(R Z5265 u22 22),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u57 Z2522 57),Z5829,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3671,(R (R Z7484 u52 52) u116 116),Z3671,Z3671⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35263 ok35263)
