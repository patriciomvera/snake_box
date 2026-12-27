import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s9804 : Store4 := (node (node (node (node (node (lf 286725) (lf 56631493189671) (lf 100063612010550) (lf 286725)) (node (lf 85771907383428) (lf 3383707) (lf 6125039690877872898070) (lf 85771907383428)) (node (lf 11611234469) (lf 3506557) (lf 11611234469) (lf 11611234469)) (node (lf 9371810785588751548574) (lf 837769590141796376) (lf 9371810785588751548574) (lf 9371810785588751548574))) (node (node (lf 1105927) (lf 139654017663182) (lf 981890279936835648) (lf 1105927)) (node (lf 50031738707987) (lf 3359035) (lf 87965628399648) (lf 50031738707987)) (node (lf 12282405043) (lf 105563586355264) (lf 12282405043) (lf 12282405043)) (node (lf 129206375243971) (lf 1144016570403504186) (lf 129206375243971) (lf 129206375243971))) (node (node (lf 647215) (lf 991349) (lf 8053882976) (lf 647215)) (node (lf 105563922088092) (lf 3318163) (lf 105563922088092) (lf 105563922088092)) (node (lf 7010591510958326464662) (lf 864791193073483830) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728659) (lf 139648446742648) (lf 1728659) (lf 1728659))) (node (node (lf 3288473609) (lf 25233924212) (lf 101165807435784) (lf 3288473609)) (node (lf 10847144907794593103878) (lf 3359091) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1482925) (lf 119855828107354) (lf 1482925) (lf 1482925)) (node (lf 17114587355) (lf 918833288083767348) (lf 17114587355) (lf 17114587355)))) (node (node (node (lf 1106053) (lf 131407411962027) (lf 1144014369366933558) (lf 1106053)) (node (lf 100615985488019) (lf 3211535) (lf 720658408315027478) (lf 100615985488019)) (node (lf 12819243183) (lf 3408255) (lf 12819243183) (lf 12819243183)) (node (lf 175926223028256) (lf 864793387331960856) (lf 175926223028256) (lf 175926223028256))) (node (node (lf 581639) (lf 202317723467824) (lf 105561170247744) (lf 581639)) (node (lf 8043618171440365453450) (lf 3440961) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12282388627) (lf 10470121592) (lf 12282388627) (lf 12282388627)) (node (lf 13758972044) (lf 1144019868938387520) (lf 13758972044) (lf 13758972044))) (node (node (lf 1433745) (lf 8523817079) (lf 139646433427556) (lf 1433745)) (node (lf 11476967587) (lf 3514795) (lf 11476967587) (lf 11476967587)) (node (lf 9076653869361651826838) (lf 102263641915450) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1531287650685304852) (lf 864785694508711980) (lf 1531287650685304852) (lf 1531287650685304852))) (node (node (lf 1543675923) (lf 1720444884563509310) (lf 87966299193352) (lf 1543675923)) (node (lf 12282355879) (lf 3408249) (lf 12282355879) (lf 12282355879)) (node (lf 35738356244535) (lf 9329115236) (lf 35738356244535) (lf 35738356244535)) (node (lf 193520556818464) (lf 98964100350004) (lf 193520556818464) (lf 193520556818464)))) (node (node (node (lf 1597587) (lf 129207784521898) (lf 102262635266106) (lf 1597587)) (node (lf 18143619768341) (lf 3178789) (lf 738678304382681120) (lf 18143619768341)) (node (lf 16040452263) (lf 9060679691) (lf 16040452263) (lf 16040452263)) (node (lf 55531042021443) (lf 8053882904) (lf 55531042021443) (lf 55531042021443))) (node (node (lf 221195) (lf 811059) (lf 112158239916108) (lf 221195)) (node (lf 12819095707) (lf 3227975) (lf 12819095707) (lf 12819095707)) (node (lf 1387172460461588500) (lf 864790093561856052) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 16040714443) (lf 10469802080) (lf 16040714443) (lf 16040714443))) (node (node (lf 1695883) (lf 8523800631) (lf 128650914431082) (lf 1695883)) (node (lf 55528894341157) (lf 3457381) (lf 55528894341157) (lf 55528894341157)) (node (lf 105565532897460) (lf 105562176798784) (lf 105565532897460) (lf 105565532897460)) (node (lf 1558297154224275530) (lf 981879284820557868) (lf 1558297154224275530) (lf 1558297154224275530))) (node (node (lf 14161191059) (lf 140204243271870) (lf 828744804740546580) (lf 14161191059)) (node (lf 12416589989) (lf 3539321) (lf 12416589989) (lf 12416589989)) (node (lf 69823350956087) (lf 9060679792) (lf 69823350956087) (lf 69823350956087)) (node (lf 7181475939) (lf 98964100481076) (lf 7181475939) (lf 7181475939)))) (node (node (node (lf 2483101701) (lf 62129856897071) (lf 1144016568390189114) (lf 2483101701)) (node (lf 1261025489527685140) (lf 3391797) (lf 747685503771656224) (lf 1261025489527685140)) (node (lf 864788446912544912) (lf 9060679704) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1468229558850871302) (lf 864791194482769974) (lf 1468229558850871302) (lf 1468229558850871302))) (node (node (lf 1663115) (lf 2023603) (lf 8053882964) (lf 1663115)) (node (lf 8191210140627843104918) (lf 3424597) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1499191) (lf 98964099989511) (lf 1499191) (lf 1499191)) (node (lf 1728595) (lf 10469965924) (lf 1728595) (lf 1728595))) (node (node (lf 1433759) (lf 2023607) (lf 720658405899026440) (lf 1433759)) (node (lf 12148056197) (lf 3457387) (lf 12148056197) (lf 12148056197)) (node (lf 1532077) (lf 112159515148364) (lf 1532077) (lf 1532077)) (node (lf 120410617757850) (lf 94566053969964) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 46730922074131) (lf 3318163) (lf 720657308803399700) (lf 46730922074131)) (node (lf 6862972516324592599178) (lf 3391869) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 140200551833775) (lf 10469965848) (lf 140200551833775) (lf 140200551833775)) (node (lf 128658095751330) (lf 837769594302578742) (lf 128658095751330) (lf 128658095751330))))) (node (node (node (node (lf 548869) (lf 61029808136231) (lf 100063612026934) (lf 548869)) (node (lf 98966046916740) (lf 3178761) (lf 6493974572352735019030) (lf 98966046916740)) (node (lf 3288719399) (lf 3539325) (lf 3288719399) (lf 3288719399)) (node (lf 9371810785588751483038) (lf 864791188308672536) (lf 9371810785588751483038) (lf 9371810785588751483038))) (node (node (lf 73735) (lf 139654017663150) (lf 105561170149440) (lf 73735)) (node (lf 120409073885339) (lf 3522875) (lf 87966299488288) (lf 120409073885339)) (node (lf 12550840499) (lf 10470088788) (lf 12550840499) (lf 12550840499)) (node (lf 129207314784459) (lf 105563586068544) (lf 129207314784459) (lf 129207314784459))) (node (node (lf 81605370723245044590002182) (lf 958565) (lf 8053899364) (lf 81605370723245044590002182)) (node (lf 105563922088080) (lf 3408225) (lf 105563922088080) (lf 105563922088080)) (node (lf 9076653869361651925158) (lf 100064618659894) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14698569923) (lf 810742498980167724) (lf 14698569923) (lf 14698569923))) (node (node (lf 5435957257) (lf 3113076) (lf 855771894291628040) (lf 5435957257)) (node (lf 10847144912192639614982) (lf 3506547) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1482909) (lf 9060532320) (lf 1482909) (lf 1482909)) (node (lf 17114587343) (lf 98962489638964) (lf 17114587343) (lf 17114587343)))) (node (node (node (lf 1335429) (lf 130857656139978) (lf 864793388674187322) (lf 1335429)) (node (lf 12282159251) (lf 3244303) (lf 720658408449245206) (lf 12282159251)) (node (lf 16040468655) (lf 3539327) (lf 16040468655) (lf 16040468655)) (node (lf 175926222913568) (lf 102262634922008) (lf 175926222913568) (lf 175926222913568))) (node (node (lf 1237127) (lf 974947) (lf 1144019866925072448) (lf 1237127)) (node (lf 4228112407) (lf 3522881) (lf 4228112407) (lf 4228112407)) (node (lf 1482805) (lf 139648446816382) (lf 1482805) (lf 1482805)) (node (lf 1679500) (lf 10469769300) (lf 1679500) (lf 1679500))) (node (node (lf 1695889) (lf 8121147495) (lf 128650914381926) (lf 1695889)) (node (lf 11476983971) (lf 3539297) (lf 11476983971) (lf 11476983971)) (node (lf 9076653868811560468630) (lf 102263642062906) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1531287650685190164) (lf 918828890037256236) (lf 1531287650685190164) (lf 1531287650685190164))) (node (node (lf 10134659219) (lf 140204310388927) (lf 1071944679626637320) (lf 10134659219)) (node (lf 819750800901554310) (lf 3424633) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 69823350956091) (lf 9060679782) (lf 69823350956091) (lf 69823350956091)) (node (lf 193520556703776) (lf 98964100382772) (lf 193520556703776) (lf 193520556703776)))) (node (node (node (lf 1597603) (lf 62129856929895) (lf 102262635282490) (lf 1597603)) (node (lf 13745439023113) (lf 3195173) (lf 738678304516898848) (lf 13745439023113)) (node (lf 16040583343) (lf 10470088728) (lf 16040583343) (lf 16040583343)) (node (lf 55531042086981) (lf 94568469954604) (lf 55531042086981) (lf 55531042086981))) (node (node (lf 1155211) (lf 679987) (lf 112158239932492) (lf 1155211)) (node (lf 14966579355) (lf 3260743) (lf 14966579355) (lf 14966579355)) (node (lf 101716973625493) (lf 98965106884660) (lf 101716973625493) (lf 101716973625493)) (node (lf 16040845519) (lf 10469900384) (lf 16040845519) (lf 16040845519))) (node (node (lf 1302663) (lf 7986798647) (lf 1144042956669255786) (lf 1302663)) (node (lf 55528357404677) (lf 3506533) (lf 55528357404677) (lf 55528357404677)) (node (lf 1531963) (lf 105562176880704) (lf 1531963) (lf 1531963)) (node (lf 1558295504352788506) (lf 94566053871660) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 10403111059) (lf 140204243140798) (lf 6125039689778361270292) (lf 10403111059)) (node (lf 1515697) (lf 3187075) (lf 1515697) (lf 1515697)) (node (lf 69823216705591) (lf 9329115248) (lf 69823216705591) (lf 69823216705591)) (node (lf 7181492323) (lf 1144013269855305780) (lf 7181492323) (lf 7181492323)))) (node (node (node (lf 4630585349) (lf 69826438324327) (lf 918839885153534016) (lf 4630585349)) (node (lf 1261025489527685128) (lf 3424565) (lf 747685504442744864) (lf 1261025489527685128)) (node (lf 3691421747) (lf 98966516588596) (lf 3691421747) (lf 3691421747)) (node (lf 1663051) (lf 1144014371380248630) (lf 1663051) (lf 1663051))) (node (node (lf 112709673787525) (lf 1859795) (lf 8053899348) (lf 112709673787525)) (node (lf 53330676293657) (lf 3490133) (lf 53330676293657) (lf 53330676293657)) (node (lf 30239992635415) (lf 98965107179572) (lf 30239992635415) (lf 30239992635415)) (node (lf 6107603027) (lf 10469965926) (lf 6107603027) (lf 6107603027))) (node (node (lf 1695919) (lf 206716307161204) (lf 101165136265224) (lf 1695919)) (node (lf 56628540137507) (lf 3285391) (lf 56628540137507) (lf 56628540137507)) (node (lf 1532061) (lf 9060532308) (lf 1532061) (lf 1532061)) (node (lf 1826911) (lf 1144008871808794668) (lf 1826911) (lf 1826911))) (node (node (lf 46730922074117) (lf 3416479) (lf 720657308937617428) (lf 46730922074117)) (node (lf 8633913990596238000266) (lf 3416479) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 140200551833759) (lf 139648446742552) (lf 140200551833759) (lf 140200551833759)) (node (lf 1603345245797105732) (lf 864791189650931766) (lf 1603345245797105732) (lf 1603345245797105732))))) (node (node (node (node (lf 548899) (lf 1630363545429098570) (lf 1144014369366786102) (lf 548899)) (node (lf 30238650343447) (lf 3211529) (lf 828750302432985110) (lf 30238650343447)) (node (lf 4228243495) (lf 3359103) (lf 4228243495) (lf 4228243495)) (node (lf 1581121) (lf 100063611633688) (lf 1581121) (lf 1581121))) (node (node (lf 188423) (lf 139654017433774) (lf 105561170165824) (lf 188423)) (node (lf 6862900449933387776138) (lf 3375425) (lf 87966299504672) (lf 6862900449933387776138)) (node (lf 12148170915) (lf 10470088806) (lf 12148170915) (lf 12148170915)) (node (lf 8043708269824413548682) (lf 105563586166848) (lf 8043708269824413548682) (lf 8043708269824413548682))) (node (node (lf 1187975) (lf 958549) (lf 128650914381924) (lf 1187975)) (node (lf 105563922071696) (lf 3440993) (lf 105563922071696) (lf 105563922071696)) (node (lf 9076653869361651925142) (lf 100064618807350) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14698569875) (lf 819749698234925100) (lf 14698569875) (lf 14698569875))) (node (node (lf 3288604689) (lf 1720444884563640414) (lf 87965493886984) (lf 3288604689)) (node (lf 10847144912193109417990) (lf 3252619) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1417373) (lf 9060679776) (lf 1417373) (lf 1417373)) (node (lf 17114587295) (lf 98964100251700) (lf 17114587295) (lf 17114587295)))) (node (node (node (lf 1204359) (lf 130857656139946) (lf 864793391090106426) (lf 1204359)) (node (lf 12282224791) (lf 3277079) (lf 720658409120333846) (lf 12282224791)) (node (lf 11745452199) (lf 10470088715) (lf 11745452199) (lf 11745452199)) (node (lf 4765294659) (lf 1144016568389681176) (lf 4765294659) (lf 4765294659))) (node (node (lf 1368199) (lf 974931) (lf 112158239785036) (lf 1368199)) (node (lf 6375596055) (lf 3547567) (lf 6375596055) (lf 6375596055)) (node (lf 1387172460461703204) (lf 94567060668460) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 5436465223) (lf 10469965908) (lf 5436465223) (lf 5436465223))) (node (node (lf 1302667) (lf 8121147447) (lf 8053981286) (lf 1302667)) (node (lf 1351717) (lf 3391845) (lf 1351717) (lf 1351717)) (node (lf 12416639157) (lf 105562176651328) (lf 12416639157) (lf 12416639157)) (node (lf 1826967) (lf 94564443127852) (lf 1826967) (lf 1826967))) (node (node (lf 10403094675) (lf 140203773386943) (lf 104465953177608) (lf 10403094675)) (node (lf 12416508069) (lf 3449251) (lf 12416508069) (lf 12416508069)) (node (lf 35738356211759) (lf 9329115238) (lf 35738356211759) (lf 35738356211759)) (node (lf 1859683) (lf 98964100399156) (lf 1859683) (lf 1859683)))) (node (node (node (lf 7158066364012550996100) (lf 69826572574827) (lf 1053944575440011322) (lf 7158066364012550996100)) (node (lf 18143619768329) (lf 3162407) (lf 738678305187987488) (lf 18143619768329)) (node (lf 62126769446959) (lf 105562176487448) (lf 62126769446959) (lf 62126769446959)) (node (lf 1468216364241534982) (lf 98966516465716) (lf 1468216364241534982) (lf 1468216364241534982))) (node (node (lf 1269899) (lf 13651122103079349665842) (lf 6711672916) (lf 1269899)) (node (lf 12819095703) (lf 3293511) (lf 12819095703) (lf 12819095703)) (node (lf 12148056213) (lf 981883683873701940) (lf 12148056213) (lf 12148056213)) (node (lf 62128917192781) (lf 10469965920) (lf 62128917192781) (lf 62128917192781))) (node (node (lf 1433735) (lf 2089207) (lf 139646433427568) (lf 1433735)) (node (lf 10773348927598900822020) (lf 3359083) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1414164371814629418) (lf 105562176946240) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122060489244874) (lf 94566053888044) (lf 122060489244874) (lf 122060489244874))) (node (node (lf 7748434236364146507923) (lf 3187075) (lf 6493974571253223391252) (lf 7748434236364146507923)) (node (lf 101166882275492) (lf 3219847) (lf 101166882275492) (lf 101166882275492)) (node (lf 140200686117039) (lf 139647037456504) (lf 140200686117039) (lf 140200686117039)) (node (lf 15772442819) (lf 837769591886659638) (lf 15772442819) (lf 15772442819)))) (node (node (node (lf 10000375941) (lf 140203773485263) (lf 105561170018368) (lf 10000375941)) (node (lf 1261025489527668744) (lf 3522869) (lf 792721500716531744) (lf 1261025489527668744)) (node (lf 3959857203) (lf 100066028216374) (lf 3959857203) (lf 3959857203)) (node (lf 58829979623499) (lf 864793393506025530) (lf 58829979623499) (lf 58829979623499))) (node (node (lf 112710479126669) (lf 1859763) (lf 8053981268) (lf 112710479126669)) (node (lf 864779649745649808) (lf 3539285) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 34638307581975) (lf 98965375615028) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794259) (lf 128653330415722) (lf 1794259) (lf 1794259))) (node (node (lf 7600842271574581133446) (lf 206716307161204) (lf 747685501624123400) (lf 7600842271574581133446)) (node (lf 56628540203047) (lf 3408241) (lf 56628540203047) (lf 56628540203047)) (node (lf 1581237) (lf 9060679764) (lf 1581237) (lf 1581237)) (node (lf 53332690034767) (lf 837768494790950964) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 46732801155093) (lf 3449251) (lf 720657309608706068) (lf 46732801155093)) (node (lf 1417261) (lf 3441021) (lf 1417261) (lf 1417261)) (node (lf 7084410014100092207262) (lf 94566053412888) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1603345245797105700) (lf 864791192066850870) (lf 1603345245797105700) (lf 1603345245797105700))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1630363545429098538) (lf 100063612108854) (lf 77978150488493595035746308)) (node (lf 10256632915856606773254) (lf 3162383) (lf 7010483406417541988374) (lf 10256632915856606773254)) (node (lf 11879702699) (lf 3383707) (lf 11879702699) (lf 11879702699)) (node (lf 175926223028272) (lf 1144014369366392856) (lf 175926223028272) (lf 175926223028272))) (node (node (lf 319495) (lf 202317723713584) (lf 1053947873974894656) (lf 319495)) (node (lf 8043618172539944263818) (lf 3408193) (lf 1071961177267748926) (lf 8043618172539944263818)) (node (lf 12282388643) (lf 10470088824) (lf 12282388643) (lf 12282388643)) (node (lf 1679562) (lf 105563586232384) (lf 1679562) (lf 1679562))) (node (node (lf 1302673) (lf 958517) (lf 8053981284) (lf 1302673)) (node (lf 2617548835) (lf 3490145) (lf 2617548835) (lf 2617548835)) (node (lf 9076626847213796245654) (lf 864793392096739386) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1531287650685304900) (lf 837764096744439852) (lf 1531287650685304900) (lf 1531287650685304900))) (node (node (lf 5436219409) (lf 1720444884563640382) (lf 87965628104712) (lf 5436219409)) (node (lf 12282290339) (lf 3375481) (lf 12282290339) (lf 12282290339)) (node (lf 1564735) (lf 9060679780) (lf 1564735) (lf 1564735)) (node (lf 1144036915530023070) (lf 981883682867068980) (lf 1144036915530023070) (lf 1144036915530023070)))) (node (node (node (lf 1335443) (lf 130857655943338) (lf 1144016568389894202) (lf 1335443)) (node (lf 819742003734659206) (lf 3490073) (lf 855785094336987158) (lf 819742003734659206)) (node (lf 16040452267) (lf 9060384779) (lf 16040452267) (lf 16040452267)) (node (lf 15235375299) (lf 1144019866924613656) (lf 15235375299) (lf 15235375299))) (node (node (lf 1188959098322862084) (lf 974899) (lf 981896877006602316) (lf 1188959098322862084)) (node (lf 10671579287) (lf 3162439) (lf 10671579287) (lf 10671579287)) (node (lf 1387172460461703188) (lf 94567329103916) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6376005711) (lf 119857237393498) (lf 6376005711) (lf 6376005711))) (node (node (lf 1433739) (lf 8523800679) (lf 139646433427558) (lf 1433739)) (node (lf 55528357404707) (lf 3424613) (lf 55528357404707) (lf 55528357404707)) (node (lf 12953526455) (lf 981890280943468608) (lf 12953526455) (lf 12953526455)) (node (lf 135254830104726) (lf 94566053740588) (lf 135254830104726) (lf 135254830104726))) (node (node (lf 12013707411) (lf 140204243271902) (lf 5903633724897170210836) (lf 12013707411)) (node (lf 1368229) (lf 3506553) (lf 1368229) (lf 1368229)) (node (lf 35738356211743) (lf 128652189565034) (lf 35738356211743) (lf 35738356211743)) (node (lf 6913040483) (lf 1053941276905127988) (lf 6913040483) (lf 6913040483)))) (node (node (node (lf 1409359877) (lf 69826572574823) (lf 102262635364410) (lf 1409359877)) (node (lf 18143619751945) (lf 3309863) (lf 747685503637438496) (lf 18143619751945)) (node (lf 62126769446957) (lf 9060532248) (lf 62126769446957) (lf 62126769446957)) (node (lf 12027736546106338197510) (lf 837769596718497846) (lf 12027736546106338197510) (lf 12027736546106338197510))) (node (node (lf 1400971) (lf 2023651) (lf 8053850196) (lf 1400971)) (node (lf 14966841503) (lf 3391829) (lf 14966841503) (lf 14966841503)) (node (lf 828761849185206420) (lf 98965107032116) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 62128917192721) (lf 139648446742624) (lf 62128917192721) (lf 62128917192721))) (node (node (lf 1695879) (lf 17114783927) (lf 101165002031112) (lf 1695879)) (node (lf 12148056227) (lf 3391851) (lf 12148056227) (lf 12148056227)) (node (lf 1532085) (lf 1144019867529101376) (lf 1532085) (lf 1532085)) (node (lf 122060489244826) (lf 1053936878858616876) (lf 122060489244826) (lf 122060489244826))) (node (node (lf 1220629) (lf 3195139) (lf 828750302298767380) (lf 1220629)) (node (lf 58827831877675) (lf 3375485) (lf 58827831877675) (lf 58827831877675)) (node (lf 140200686117023) (lf 10469802008) (lf 140200686117023) (lf 140200686117023)) (node (lf 15772442787) (lf 837769592691966006) (lf 15772442787) (lf 15772442787)))) (node (node (node (lf 11074183301) (lf 140203773485231) (lf 1144019866924777536) (lf 11074183301)) (node (lf 50031738740763) (lf 3359031) (lf 855785095008075808) (lf 50031738740763)) (node (lf 3959873587) (lf 102265051471930) (lf 3959873587) (lf 3959873587)) (node (lf 120410282221763) (lf 102265051349050) (lf 120410282221763) (lf 120410282221763))) (node (node (lf 647185) (lf 135255098540210) (lf 119854821310554) (lf 647185)) (node (lf 88521290514576) (lf 3359067) (lf 88521290514576) (lf 88521290514576)) (node (lf 11437512784544503578646) (lf 1144013270459334708) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1728707) (lf 10469965936) (lf 1728707) (lf 1728707))) (node (node (lf 2214731785) (lf 206716307161204) (lf 792721498568917000) (lf 2214731785)) (node (lf 10846928735012479320070) (lf 3482023) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1581213) (lf 9329115220) (lf 1581213) (lf 1581213)) (node (lf 69825498701915) (lf 864790092555223092) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 810733704834072708) (lf 3514795) (lf 6051252714582900473878) (lf 810733704834072708)) (node (lf 26941055131685) (lf 3473789) (lf 26941055131685) (lf 26941055131685)) (node (lf 9371810785588751548590) (lf 98964099989528) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 13134604253569890156580) (lf 1144014369366638646) (lf 13134604253569890156580) (lf 13134604253569890156580))))))
set_option maxRecDepth 524288 in
private def p9804 : Prog := (q (q (ReplayFast.packedGroup 6 0x514076814a824f049c119441982d612aa1c0c16b0701102605b8182873b1024215420584b20e720cec19d0409061e07f8186881706f42584107820e042c106424d849a0f0a0cbc247032d102620c816908110fe60b5818884bb0fe4205424d87ba03dc1f7423384b208ca094c241049a0972093c12702520052205c40d02e60ff20e0c259038204a411f438d82d20e321fdc40b02e60fea1fcc17102d60fe225dc08d05e501be0378071047d10ee0b5812e88670f5406883ec83fb07f417e4281850204ba13ec17104e109be10981f08473090c13e422b81ae036400a41fd855a08e411581fc8463078c13741f1848609ec152843b05ba0b5411380ff03e1081e1218270821b01f408682fc83e307c4103412d848e034417e82db055a04b411881fc85b30b840f882d8823701f408d429f848a0a7a0dfc1bf086510160cd81a6873b06fc11f41d38336074a13fc0bb0739046e08d827e8607076c13942d38176062a126c249049a092c20241f383e6084c10342a188c20cb214dc24b059d09fe123829a84db090413642058436081413f830284fb034413e4149848e05220fcc1f905a50a7e05d829e82630344098420583e6086c10241f98576072a0c7c18f03f10a7614e82a0887707c413c443384aa08fa162c2c503d10e5e120824706750ba60588182857306fc00a426780fa097a128c25102e2099a158c247056109b613d82fd05d20b6c143426583de0e5a127c24f042e0992119c1c1047d079e0c582eb04b507260b58410832f090412283e4825f085c181410d85b60ae40e48233025d02be03180ae81970434065402980c2065c01441b3836602dc13681e685f7078413a42238876064c219422181660bea105c1f50342082a02dc22100b6088a166c24b03de0b3412d429f853e07aa25cc117031512160ad817c88ef00ac11d8237039d11861b8811706a9116e09e818888af014c02280c30121065e0028001032d07ee0f781fa812300ac048409785060abc0ca4091812e118422b802b0122116a230c02b012e1182238c00d001202040b18082812f11dc04a809708e111de23b8093090912de14c812e81c312dc18940298052038225bc31b00fa0c8a166c2e9059a07ea258c259047d0a76116822f0539031612380c4873b0a7c0f44235832607ea0e3c2350576071a182c24104f60ba413042a184b60c141744181848205cc0c040c5818a0a82160c24105c60bf415d82c0857b06ec0e4429d839204bc14e82bc872f0b8416881fa85b30b6410342b1823a0a6a01ac039006a0ac209fc24d023e05a409f430783760b2616482fc860b091c13d4303849e099a06fc1f101bd0c060b180bc84e3045c25540e584e212b2057c1ad015e039200fc01f0105001e003828485ff07bc0fe42fb80da029217ac24705490bce12c81ce85db09640a242e5824204da16fc249059f090412e41a383460752162c23905890b2615c81c885830adc0e4822d04b50a1e097822f04b5028e0518275837a075a138c2eb031108e615b825a83a706ec0e94197832e02be143802280e702bc03980a483ef0954138419983ee0b92071c19901c507fe0c6819483330b040724113822605f20a4c0c50259044e089826e82830954137408f80d6023a017c14104720522014c02904e9008e011802e81bf090c0ff4027804e037a0cbc029032d0656014819481cb00a40cc40e3804e038a043c02701c900960128086825f091c0974131848e04c20e5c2450395072612281c884c3090413041c7848a071a0fdc24303f507f612181fc855b0bb416742ab855a0aaa151c2ad05450a76156829c858f0b2416342bb85920aea16cc2df05b10b4616f82d084ef0c1c13b42d5860e0b52003c2f5000d0a4e17a829284c70c0c13142e38602098a170c2ff04c508d6171823484ef0b8411a400784ee001a064c0370191069601c81a481d700b407540f9806e03e2065c037019503ee01b80fa811f00ac04740a5806a0292054c03501510b960fa8014856306f40ec40e1804e0382145c39702e20e72143c2af0505010e021828705160bcc172828305620654001802e8513001c021828904ed02d605a814285f30bac0c541098212060a17bc16b030d0bae15b82a884bb097413182e905f60be212fc2410376097a15bc2ed05d50ad617d82b685430474096c24702590a5e120824904b909f613e8262852b0c1c1504269848209a213cc4b303f909d614a829704ea09e414182b505ee00ba160c29705820ad217bc003032d0b5e1798294855f0bcc157428985ea0a22053c035014d09fe18482fb05ad060612484b082ff060402c817e84bf072415d825f04fe0bba134c28104d100f601e81aa84d30924134429985f60a62140c30505020a9617b8262853f09ec161413f831204fc1528307053d0bf617e8262853704bc062c263018a0a6a25ac189054e09ee13d82f904c50ae617682b8851f09fc14742bf860e0afa16dc2ed05350406007801103f10326064810101f10a3616d828c80af014402b80148967098c16780c585da0bf2060c0c5008e0302255c263030e0be417d82a684fb0bf413e829b05f209ec17484aa83a3074413182bf060e0bda065c0cb01f10b3617d82cc8963097413382e7095f0c1c18244ad8482093412f44ab84be08bc0964229822e08a2254c11f02d2055212dc24104b5) (ReplayFast.packedGroup 6 0x8ac0fa81c28003000c000815d0012003403f8001000a0c6419d835d000e053c08d8344800f014c02280bf012100161cb800501c20ccc11682df04be0cfc0ba8334800b0384136400382be00060008123000d000600d80a302ee02ec02980450186119400d80a302ee02ec02980450186005c049800500020a4414982af050a128c081800d0706000c00c802108f6007c2494021835a0652002c0170126028c0bb80bb00a601140618023000e008400680090256020c10a818b053a11ec23e80ab020a019418781ad0085000600b80930036028c0bb80bb00a601140618023020600342508025000a0004063809708fa007c24a402582ee014c02280c3014602ec00d80170126040c00680250922007c23c402582ee014c02280c3014602ec00d84a1000e006406a82cd015e0a7c1ad401b814605dc05d8053008a030c0118017000e040c006826105e20aac00d8467094a024c1c6847b05060b5c00f8493018e009c0c4401b8146001c13082f105560bbc163828f02ee02ec02980450186008c00b801b08d20274034806105660a340d1845b0049006e00d818d0146001c13082ef058e05dc05d809703d5008e0518053008a00b40bb80c30176126422e849b092e006c10b4017805a00ac00b8053008a018c0618480802f028c0428029007e010402f80550146001c081802f05de0a3c04c801700460a0c16b8087027204fc0a88157069100be0038053008a00ac0068009095a0d0c017835b0186020c19b807d08dd00a602f8055000e040c02980450056018c061848b0052120c078847f018e01e425680e280f30be40514063810a028a02fc0a3010a014c022802b0186116202ac0a3010a014c022802b00aa030c245405580a60114003824b04b60bbc147809b0132005c061802b091a085c244400782060dac18c80a300aa014c022802d00c60d7403e807b00f20cec0a68345010a030c003809308ba04f40be8462800f0c44016802b0042120422c80db01e6017c1b384890322001a031c06301460c64042c0bb02ed018e0bb80bd01460d7403181eb05860b2c15a82ab057a0d840ba837507f2056c1a54063848a014c02280c30146040c016802b0042003400483190622037424c848108e611740d6808300c605341a28085008605b425a40dd848a014c02280c30146040c015800d00120374245847b010605341a2813d0969037602980450186040c006800901f6020c0a6834501ba04ec0d6831100a6011406180bd020600840798371036e010c0b282a108bd04ee1a2831900a6011406180bd01460154015816f010a121424340fb817a040c07981df08e902f61918327017a0c6c070829c817b0c9c191810302ee0c9412580a3062602ec162825b05de0b1c0f581af03b611dc1738245061a0034004808100a6011405e802d0042053418e821b010a03ec049806308e611ec06e804281f70c742578053008a02f4051802d08ce11741018201027a04ec128846b08c609dc195826b037203ea10dc103029a0c74051813f02ae0c7a0c3c169030e12a20efc46102ca0cb2081c1030632048e167824b062d040e081800d0012020c22b40fb80a608fc09180fa8207040c23880908207014c022830081470d541a8824b01460d5c0ba834f069a0c54133832102c60cc2051c02b06a605dc1aa821b03b6077c1a781bd05e60d041a88103068e028c190421b86a60d54124825b05ce12bc1278350840b090c132404d809a055c0c141c58486091421c4067840a019a0e1c23f02e707140e1801482d7101c2148169082d044e0b9816b0741043e089810e83f3064c0fc823484330594182816103fe0c140b2821902b20ac41cf421982c205940f3c3050729062e0c581e7054e08bc25b4217831a025a03ac23d0476022c03a4173851605ae0b583a902e60e6210ac189054e0aa414c82b7050d082e18283ae83ff08841bc416b82d605a41cd41e183c20bec12a827303fe01ce0de81e105f601cc17941ff816203ea0e6c1cd00e609d20cfc0bb0415009e08280268023067c0084061835a07fa02fc06100bd071e12281c6807700ec0d5420b87f20bac14b41e9860a0fba08ac1150432089a0d1c0bb03d104ce12283068227044c226821b08a1044e10a82170895043e22784550426114a04ac09508d904360f081bd0345003e123810c8017002c0078080803f04cc00f40fb822609ca04bc383035a025a038c0710571004e00980f901f6043c105422d845a0b221b2c365070205c40b983888363016c11281b104210e3600d838282fb055c0be4027827a009a1c1c063004507260e4842287030d941c6838e86cb0d941c3425d84ba0e72111c22308850dee058807486cb0e041c1436382d605c41fb42f787fe103c0b4841e83b30aac17b4095893e025424741d5807200dc10840118022070c052c1d9014a075216cc3e503260f8214dc4b305fd03ae07580f484670dfc068839084430eb403e8394824f076411081d480cf049c00a406580c20194033846880bf018c02f849c83fb052c13940a5816602920d4c3a9076e02ec1bd4181848607f2081c217030102b612182d88053040c0144025815a00920bbc36505360d8a0bac255005606f40f081ce805f0154029802d005605340908157005e051c0ae82570305001e0038022829705dc0ba805c806700cc01c81a881db)) (q (ReplayFast.packedGroup 6 0xf7a012c30507b9008e18283e480430c141e7401f860a0fca00ec3050785006e18283bd060a08641eb800103d2056c20a811d0292034400cc3b9003600641dc815b003a06140228411048e007c1dc401d800e1104000801d084602ec0cb84b504fe059c02f401d803a0ee200fc11d0956031417a829502aa03fc0b283d2803b061400dc15f0845006600083ea80270c1421f820b02ca00041f3812d07a100460098001087a065c13d841d0022045c15382d3000d004e0af83ac800f002c0008013048e006c00c839105360564003401b8002004c0628219000d003600d82550042003410f80268037012c028821d00190066182838a802f0c141f84015860a0fa2009c30506fd0046008843700020f8c11c843480230f340b283aa801b007c0a0400b8776002c0ad841280170eec0b2800107da110c21980c480130c140ff400784660df2002c1bb080a0742001c031001900060ab8163000a001c0148259000200640014005800e0c14000810f005204840a6816100060b9406b80d9007e0014197836906e607c41b74001800e00a40b08003029a000412c8049002e08ec074812102ba007412c808100d605140c180b709750006014825902420534172800101ae0364034823b006e01d4053808906f603b2003c161000d00160128005031e069a003c0090006001c005810d002200d4021801a80170c1400580cd0025002e18280550012001c090805704ae057400182e5005a002c07c8033002a006600e8040802b030402b806d003200ec00a40198032009c0bd802e802b002c12b8023010201ac0a281cf03b606cc107819b075e0eb40dd81d0802701541dc829b0775001e182815d000d00260b08008800f0154003400980aa0534182815d000f0e9c1bc806f009e0172001c16302ae001c0048039002a000c09081bd04b205740098048808704840058042800700e4090840b037a0b9406b8001007e063c0524001807200d417280d901ae0964090815d00ca000c074808b00020bb200ac047060a058403b815d002a0e9a023c305000e002401c815d02420b9406680d701b201341948047004a07b403c404d800e002401c806705c9012601c813500b1011e02680458392112200bc0e701d2018a004c16100120574003830500920114066805305ca01dc0f080148013014c182800900ee05741d38073002b01541df807b04f60b8c16e82bb008d00260908017000e015c12a830502ba0b9406b80d901920784036805b034a002410880750029011e0238061010608a2029c15d060a078402a805300e1012602a82a505c20b54168804900fa0bfc1114049888a111c22181f300921112004c35f06da0d64004836880f710fc099843880e3108c1fe8425083610742068421032607bc129811f0376071a037c4b500de05aa029c04f077d01162148423008a1092003c16102c6055c0a6830502ba0efc0038392809f013c029406187960f541e7806107a5014e1388392800f01540298423000e1072029c271009f01bc027805280df098c25a82ab09720f1c0b483c480b7029c05880b304e5014e1c581690709006e172803f0035010e205818f00a50006021800100b5019e077806581b2035c090815d04b201a40a3814303ea022c021801a80b304840a380b500b1004e074805b039a0bb2002c0050026005202dc2e90812075a02cc121028605740ab810901e9015e12b817901d2050a027c0bb076901362228431088611240ce843e808f0af40e58193085d0116213826f079100a60ae815702520584014844708aa090c022402984ba00a4224804707b500a6022824300fe10441e9842300520c2a022c25d008a013413d82fd04c60a9c18482ad054604bc1ec8429080e105c0c382fe809b1094226840304fa0f52003c425000e106a023c207085501161e98045084610040b88448808b111c1388422807305740ab817f00f600e40ae815702c6044c02280cd008e0efc03283c0808f0604026404582c2055c0ae804e807304d40ae815702c2058c03b800b0072011c11d808f018200e411b8045039e0d940ed8058809f04dc11e81250071012620880f707a500e60248063041a041c0374037800a013c01b8038809301240428071022203d2009c01300cd0126024804b0449013e02d80050412013c02b408582160462041c437087a06d4216407f8822111c21184490876110a03ec2ff01be112a02cc07d06f101360bf80c1009901160bf809504ba0b04022404780b2011c038404d809a127a03ec269071e06a4072838680f7016c182825d021e129a03cc24304f101c608c80ea80df032c07a406d84aa0874118406381f2018a034c1d50049015e0fa803900ae0892033c1a10421019602a82810775018e0d8820c807308341078039000901860f781f880bf0954181404180820202013c1e5004d01761d280bb0765015612081c480a706f4093404d87460ddc05d83b0803b00740d5404585ee0fec0b88363033e0fd2021c04f0099007e0fb81e3003d0106080806e807f04040e0402f811a02e2016c06d015100ae08b84188053045c0ec402783c60062000c00102e500960008066804700040384021800207f200fc0010295006e000822a8033000402e40158002005200bc1f5037d003604f80a1051100260c98204800f064c132400580020662001c00101ae) (ReplayFast.packedGroup 3 0x8007003208640028025000600c4102800a800f001c007801104320082002c15b00520014095824705fa0b6c00481310031000e0018243002e007400f80350056009a001c01d02a6000a002c00103cd000e00d81970006043400940038016006401182fd055a006c00b801505fe07ec06980cf032200940f3802304f60b7415282bf005a00bc002803d03ba00340138229022a06dc0d3800303a5006e00b801b0066084c005403381fa00cc00d80ad003100d60af81e680330c1400c4011860a0042003c305000d002e182800a80670c141264031860a0b62017c305067900b6182833880530c141c94027860a)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9804 : (runProg 5 (evenMask 217) (s9804,get4 s9804 0) p9804).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  intro h14 h28 h30 h46 h54 h61 h64 h84 h94 h100 h107 h108 h116
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u116 (R u108 (R u100 Z1852 100) 108) 116)
  have u98 := (R u116 (R u108 (R u100 Z1858 100) 108) 116)
  have u104 := (R u116 (R u108 (R u100 Z1861 100) 108) 116)
  have u68 := (R u116 (R u108 (R u100 Z1864 100) 108) 116)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u108 (R u107 (R u100 Z2270 100) 107) 108)
  have u112 := (R u108 (R u107 (R u100 Z2273 100) 107) 108)
  have u124 := (R u108 (R u107 (R u100 Z2276 100) 107) 108)
  have u76 := (R u108 (R u107 (R u100 Z2277 100) 107) 108)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u100 (R u84 Z2702 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2708 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2711 84) 100) 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s9804 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z2629,(R (R Z5497 u114 114) u124 124),(R u1 Z6 1)⟩,⟨(R (R Z488 u76 76) u106 106),Z3341,Z7189,(R (R Z488 u76 76) u106 106)⟩,⟨(R u94 Z1107 94),Z3878,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z1602,(R Z4799 u76 76),Z1602,Z1602⟩⟩,⟨⟨Z88,(R (R Z2872 u115 115) u120 120),(R Z5630 u124 124),Z88⟩,⟨Z618,Z3589,(R (R Z7461 u98 98) u99 99),Z618⟩,⟨(R u121 Z1265 121),(R Z4070 u14 14),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1903,(R Z4978 u14 14),Z1903,Z1903⟩⟩,⟨⟨(R u7 Z316 7),(R u62 (R u57 Z2966 57) 62),(R (R (R Z5841 u112 112) u114 114) u124 124),(R u7 Z316 7)⟩,⟨(R (R Z807 u76 76) u112 112),Z3756,(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨Z1388,Z4318,Z1388,Z1388⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z5056 u14 14) u124 124),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R Z6783 u28 28) u68 68),(R u7 Z340 7)⟩,⟨(R Z940 u20 20),Z3833,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z4642 u124 124),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R u107 Z2439 107),(R Z5371 u124 124),(R u107 Z2439 107),(R u107 Z2439 107)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z2758,(R Z5508 u124 124),(R u65 Z19 65)⟩,⟨Z531,Z3384,(R Z7194 u98 98),Z531⟩,⟨(R u71 Z1163 71),Z3882,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z4813 u76 76),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z5650 u120 120) u124 124),(R u7 (R u1 Z101 1) 7)⟩,⟨Z650,Z3616,Z650,Z650⟩,⟨(R u121 Z1277 121),(R (R Z4116 u14 14) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),(R Z4990 u14 14),(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩⟩,⟨⟨(R u71 Z321 71),(R u57 Z3019 57),(R (R Z5862 u114 114) u124 124),(R u71 Z321 71)⟩,⟨(R u65 Z843 65),Z3763,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1392,(R Z4402 u115 115),Z1392,Z1392⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5245 u124 124),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z3234 u61 61) u64 64),(R (R Z6788 u68 68) u104 104),(R u1 Z389 1)⟩,⟨(R u84 Z948 84),Z3859,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1554,(R (R Z4688 u114 114) u124 124),Z1554,Z1554⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z5401 u112 112) u124 124),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z2770 u118 118) u125 125),(R (R Z5575 u114 114) u124 124),(R u65 Z32 65)⟩,⟨Z547,Z3488,(R Z7403 u98 98),Z547⟩,⟨(R u71 Z1174 71),(R Z3967 u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1720,(R (R (R Z4892 u76 76) u114 114) u124 124),Z1720,Z1720⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u57 Z2946 57),(R (R Z5741 u114 114) u124 124),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z745 71),Z3645,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1314 u28 28) u30 30),Z4262,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u71 Z2019 71),(R (R (R Z5036 u14 14) u112 112) u114 114),(R u71 Z2019 71),(R u71 Z2019 71)⟩⟩,⟨⟨(R u71 Z326 71),(R u57 Z3031 57),(R (R Z5869 u120 120) u124 124),(R u71 Z326 71)⟩,⟨Z882,Z3780,Z882,Z882⟩,⟨(R (R Z1443 u76 76) u124 124),(R Z4450 u115 115),(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5290 u124 124),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z3259 u125 125) u128 128),(R Z7043 u28 28),(R u65 Z422 65)⟩,⟨(R u84 Z1007 84),Z3864,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1560,(R (R Z4722 u120 120) u124 124),Z1560,Z1560⟩,⟨(R u57 Z2512 57),(R (R Z5415 u120 120) u124 124),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z2832,(R Z5586 u124 124),(R u1 Z38 1)⟩,⟨(R (R Z569 u28 28) u44 44),Z3564,(R Z7416 u99 99),(R (R Z569 u28 28) u44 44)⟩,⟨(R Z1232 u120 120),(R (R Z4042 u76 76) u124 124),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R Z1790 u36 36) u43 43),(R Z4953 u14 14),(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R u121 Z2957 121),(R (R (R Z5777 u106 106) u114 114) u124 124),(R u71 (R u65 Z233 65) 71)⟩,⟨Z754,Z3710,Z754,Z754⟩,⟨Z1341,(R Z4305 u124 124),Z1341,Z1341⟩,⟨Z2083,(R (R (R Z5045 u14 14) u114 114) u124 124),Z2083,Z2083⟩⟩,⟨⟨(R u71 Z330 71),(R u121 (R u107 Z3060 107) 121),(R Z6749 u68 68),(R u71 Z330 71)⟩,⟨(R u84 Z904 84),Z3806,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z4548 u124 124),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z5310 u120 120) u124 124),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩⟩,⟨⟨Z444,Z3326,(R Z7074 u98 98),Z444⟩,⟨Z1070,Z3874,Z1070,Z1070⟩,⟨Z1597,(R (R (R Z4749 u14 14) u76 76) u124 124),Z1597,Z1597⟩,⟨(R (R Z2556 u114 114) u115 115),(R Z5429 u124 124),(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z2632,(R (R Z5501 u115 115) u124 124),(R u1 Z7 1)⟩,⟨(R (R Z490 u76 76) u106 106),Z3351,Z7191,(R (R Z490 u76 76) u106 106)⟩,⟨(R u7 Z1135 7),Z3879,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1603,(R Z4800 u76 76),Z1603,Z1603⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z2873 u115 115) u120 120),(R (R Z5641 u114 114) u124 124),(R u7 (R u1 Z89 1) 7)⟩,⟨Z635,Z3596,(R (R Z7463 u98 98) u104 104),Z635⟩,⟨(R u121 Z1268 121),(R (R Z4082 u14 14) u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1905,(R (R Z4985 u14 14) u114 114),Z1905,Z1905⟩⟩,⟨⟨(R u7 Z317 7),(R u62 (R u57 Z2970 57) 62),(R (R (R Z5855 u114 114) u115 115) u124 124),(R u7 Z317 7)⟩,⟨(R (R Z809 u76 76) u112 112),Z3759,(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1389,(R Z4350 u115 115),Z1389,Z1389⟩,⟨(R u121 Z2126 121),(R Z5206 u124 124),(R u121 Z2126 121),(R u121 Z2126 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z6784 u68 68),(R u7 Z341 7)⟩,⟨(R Z941 u20 20),Z3840,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u126 (R u94 Z1545 94) 126),(R (R Z4654 u112 112) u115 115),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R u107 Z2444 107),(R (R Z5375 u106 106) u112 112),(R u107 Z2444 107),(R u107 Z2444 107)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z2766 u118 118) u125 125),(R Z5511 u106 106),(R u65 Z22 65)⟩,⟨(R u107 Z535 107),Z3385,(R Z7195 u99 99),(R u107 Z535 107)⟩,⟨(R u71 Z1165 71),Z3886,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z4824 u76 76) u124 124),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z2939 57),(R Z5652 u124 124),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z722 7),Z3619,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1288,(R Z4118 u14 14),Z1288,Z1288⟩,⟨(R (R (R (R Z1976 u98 98) u104 104) u110 110) u118 118),(R (R (R Z5014 u14 14) u106 106) u112 112),(R (R (R (R Z1976 u98 98) u104 104) u110 110) u118 118),(R (R (R (R Z1976 u98 98) u104 104) u110 110) u118 118)⟩⟩,⟨⟨(R u71 Z322 71),(R u57 Z3020 57),(R (R Z5864 u115 115) u124 124),(R u71 Z322 71)⟩,⟨(R u65 Z849 65),Z3764,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1393,(R Z4414 u124 124),Z1393,Z1393⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z5266 u124 124),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩⟩,⟨⟨(R u65 Z415 65),Z3255,(R Z6792 u68 68),(R u65 Z415 65)⟩,⟨(R Z969 u115 115),Z3860,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1557,(R (R Z4702 u115 115) u124 124),Z1557,Z1557⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z5406 u114 114) u124 124),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2826,(R (R Z5579 u115 115) u124 124),(R u65 Z33 65)⟩,⟨Z548,Z3489,(R Z7404 u99 99),Z548⟩,⟨(R u71 Z1175 71),(R (R Z3974 u14 14) u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1729,(R (R Z4935 u14 14) u124 124),Z1729,Z1729⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R u57 Z2947 57),(R (R Z5745 u115 115) u124 124),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z746 71),Z3647,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1328,(R Z4274 u106 106),Z1328,Z1328⟩,⟨(R u71 Z2023 71),(R (R (R Z5039 u14 14) u112 112) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩⟩,⟨⟨(R u71 Z327 71),(R u57 Z3033 57),(R Z5871 u124 124),(R u71 Z327 71)⟩,⟨Z883,Z3782,Z883,Z883⟩,⟨Z1447,(R Z4458 u120 120),Z1447,Z1447⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z5301 u114 114) u124 124),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z3260 u125 125) u128 128),Z7069,(R u65 Z424 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z3866,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1566,(R (R Z4724 u120 120) u124 124),Z1566,Z1566⟩,⟨(R u57 Z2518 57),(R Z5417 u124 124),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z2836,(R Z5606 u124 124),(R u1 Z39 1)⟩,⟨(R (R Z571 u28 28) u44 44),Z3566,(R Z7418 u104 104),(R (R Z571 u28 28) u44 44)⟩,⟨(R u57 Z1239 57),(R Z4058 u14 14),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1871,(R Z4965 u14 14),Z1871,Z1871⟩⟩,⟨⟨Z286,(R u121 Z2961 121),(R (R (R Z5781 u106 106) u115 115) u124 124),Z286⟩,⟨Z777,Z3713,Z777,Z777⟩,⟨Z1355,(R Z4306 u124 124),Z1355,Z1355⟩,⟨(R u57 Z2089 57),(R (R (R Z5049 u14 14) u115 115) u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R Z6754 u28 28) u68 68),(R u71 Z332 71)⟩,⟨Z932,Z3823,Z932,Z932⟩,⟨(R u126 (R u94 Z1536 94) 126),(R (R Z4570 u106 106) u115 115),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2401,(R Z5312 u124 124),Z2401,Z2401⟩⟩,⟨⟨Z455,Z3331,(R Z7075 u99 99),Z455⟩,⟨Z1074,Z3875,Z1074,Z1074⟩,⟨Z1598,(R (R Z4750 u14 14) u76 76),Z1598,Z1598⟩,⟨(R (R Z2581 u52 52) u54 54),(R Z5433 u106 106),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z2740 u54 54) u61 61),(R Z5502 u115 115),(R u1 Z17 1)⟩,⟨Z499,Z3352,(R Z7192 u28 28),Z499⟩,⟨(R u7 Z1146 7),Z3880,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1606,(R (R Z4811 u76 76) u124 124),Z1606,Z1606⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z2876 u115 115) u120 120),(R (R Z5645 u115 115) u124 124),(R u7 (R u1 Z99 1) 7)⟩,⟨Z646,Z3614,(R (R Z7469 u99 99) u104 104),Z646⟩,⟨(R u121 Z1270 121),(R (R Z4102 u14 14) u115 115),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1919,(R (R Z4988 u14 14) u120 120),Z1919,Z1919⟩⟩,⟨⟨(R u71 Z319 71),(R u62 (R u57 Z2971 57) 62),(R (R Z5858 u114 114) u124 124),(R u71 Z319 71)⟩,⟨(R (R Z810 u76 76) u112 112),Z3760,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1390,(R Z4362 u124 124),Z1390,Z1390⟩,⟨(R u121 Z2128 121),(R Z5220 u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z3232 u61 61) u64 64),(R (R Z6785 u68 68) u98 98),(R u7 Z342 7)⟩,⟨(R Z942 u20 20),Z3854,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u126 (R u94 Z1546 94) 126),(R (R Z4666 u112 112) u124 124),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R u107 Z2446 107),(R (R Z5380 u106 106) u124 124),(R u107 Z2446 107),(R u107 Z2446 107)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z2767 u118 118) u125 125),(R Z5519 u124 124),(R u65 Z25 65)⟩,⟨(R u107 Z538 107),Z3427,(R Z7197 u104 104),(R u107 Z538 107)⟩,⟨(R u71 Z1167 71),(R Z3899 u14 14),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u1 Z1663 1),(R Z4825 u76 76),(R u1 Z1663 1),(R u1 Z1663 1)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z2940 57),(R (R Z5715 u106 106) u124 124),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z723 7),Z3620,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z4246 u124 124),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u7 Z1984 7),(R (R (R Z5019 u14 14) u106 106) u124 124),(R u7 Z1984 7),(R u7 Z1984 7)⟩⟩,⟨⟨(R u71 Z324 71),(R u57 Z3022 57),(R (R (R Z5866 u115 115) u120 120) u124 124),(R u71 Z324 71)⟩,⟨Z864,Z3776,Z864,Z864⟩,⟨(R u84 Z1422 84),(R Z4430 u106 106),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u108 (R u107 Z2222 107) 108),(R (R Z5270 u106 106) u112 112),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩⟩,⟨⟨(R u65 Z418 65),Z3257,(R (R Z6839 u28 28) u68 68),(R u65 Z418 65)⟩,⟨(R u84 Z998 84),Z3861,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1558,(R (R Z4704 u115 115) u124 124),Z1558,Z1558⟩,⟨Z2507,(R (R Z5410 u115 115) u124 124),Z2507,Z2507⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z2827,(R Z5582 u124 124),(R u65 Z34 65)⟩,⟨Z551,Z3498,(R Z7406 u104 104),Z551⟩,⟨Z1191,(R Z3998 u76 76),Z1191,Z1191⟩,⟨(R (R Z1787 u36 36) u43 43),(R (R Z4950 u14 14) u124 124),(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R u57 Z2948 57) u61 61),(R (R (R Z5768 u106 106) u112 112) u114 114),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z748 71),Z3649,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u94 Z1331 94),Z4282,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2044,(R (R (R Z5040 u14 14) u112 112) u124 124),Z2044,Z2044⟩⟩,⟨⟨(R u71 Z328 71),(R u121 (R u107 Z3056 107) 121),(R (R Z5872 u120 120) u124 124),(R u71 Z328 71)⟩,⟨(R Z888 u20 20),Z3801,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z4462 u124 124),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z5305 u115 115) u124 124),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩⟩,⟨⟨Z436,Z3318,Z7071,Z436⟩,⟨(R u84 (R Z1017 u68 68) 84),Z3868,(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨Z1588,(R Z4730 u124 124),Z1588,Z1588⟩,⟨(R u121 Z2550 121),(R Z5421 u106 106),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2865,(R (R Z5615 u106 106) u124 124),(R u65 Z66 65)⟩,⟨(R (R Z572 u28 28) u44 44),Z3570,(R Z7439 u104 104),(R (R Z572 u28 28) u44 44)⟩,⟨(R u57 Z1242 57),(R Z4062 u14 14),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1879,(R Z4966 u14 14),Z1879,Z1879⟩⟩,⟨⟨Z288,(R u121 Z2962 121),(R (R (R Z5786 u106 106) u120 120) u124 124),Z288⟩,⟨(R Z805 u76 76),Z3715,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1358,(R Z4308 u124 124),Z1358,Z1358⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z5052 u14 14) u124 124),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6780 u68 68),(R u71 Z333 71)⟩,⟨Z935,Z3827,Z935,Z935⟩,⟨(R u126 (R u94 Z1539 94) 126),(R (R Z4582 u106 106) u124 124),(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,⟨Z2403,(R Z5338 u124 124),Z2403,Z2403⟩⟩,⟨⟨Z456,Z3333,(R Z7077 u104 104),Z456⟩,⟨Z1076,Z3876,Z1076,Z1076⟩,⟨Z1600,(R (R Z4782 u76 76) u124 124),Z1600,Z1600⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z5441 u124 124),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z2741 u54 54) u61 61),(R (R Z5506 u120 120) u124 124),(R u1 Z18 1)⟩,⟨(R Z519 u43 43),Z3382,Z7193,(R Z519 u43 43)⟩,⟨(R u71 Z1158 71),Z3881,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z4812 u76 76),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z5648 u124 124),(R u7 (R u1 Z100 1) 7)⟩,⟨Z649,Z3615,(R Z7740 u28 28),Z649⟩,⟨(R u121 Z1276 121),(R (R Z4114 u14 14) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R (R Z1971 u98 98) u104 104) u110 110) u118 118),(R (R Z4989 u14 14) u124 124),(R (R (R (R Z1971 u98 98) u104 104) u110 110) u118 118),(R (R (R (R Z1971 u98 98) u104 104) u110 110) u118 118)⟩⟩,⟨⟨(R u71 Z320 71),(R u62 (R u57 Z2972 57) 62),(R (R (R Z5860 u114 114) u120 120) u124 124),(R u71 Z320 71)⟩,⟨(R u1 Z814 1),Z3762,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1391,Z4370,Z1391,Z1391⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5233 u124 124),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z3233 u61 61) u64 64),(R (R Z6786 u68 68) u99 99),(R u7 Z344 7)⟩,⟨(R u84 Z945 84),Z3858,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1553,(R (R Z4686 u114 114) u124 124),Z1553,Z1553⟩,⟨(R Z2451 u112 112),(R Z5395 u124 124),(R Z2451 u112 112),(R Z2451 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z2769 u118 118) u125 125),(R Z5550 u106 106),(R u65 Z31 65)⟩,⟨(R Z540 u76 76),Z3437,(R Z7248 u28 28),(R Z540 u76 76)⟩,⟨(R u71 Z1171 71),(R Z3935 u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u65 Z1704 65),(R Z4837 u76 76),(R u65 Z1704 65),(R u65 Z1704 65)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),(R u57 Z2941 57),(R Z5730 u124 124),(R (R Z164 u20 20) u36 36)⟩,⟨(R u71 Z742 71),Z3642,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z4248 u124 124),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u7 Z1986 7),(R (R Z5034 u14 14) u124 124),(R u7 Z1986 7),(R u7 Z1986 7)⟩⟩,⟨⟨(R u71 Z325 71),(R u57 Z3029 57),(R (R Z5868 u115 115) u124 124),(R u71 Z325 71)⟩,⟨Z871,Z3778,Z871,Z871⟩,⟨(R u84 Z1425 84),Z4438,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u107 (R Z2241 u99 99) 107),(R (R Z5275 u106 106) u124 124),(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z3258 u125 125) u128 128),Z7038,(R u65 Z421 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z3863,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1559,(R Z4716 u124 124),Z1559,Z1559⟩,⟨(R u57 Z2509 57),(R Z5413 u124 124),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z2830,(R (R Z5584 u120 120) u124 124),(R u1 Z37 1)⟩,⟨Z557,Z3505,(R Z7415 u98 98),Z557⟩,⟨Z1197,(R (R Z4030 u76 76) u115 115),Z1197,Z1197⟩,⟨(R Z1788 u36 36),(R Z4952 u14 14),(R Z1788 u36 36),(R Z1788 u36 36)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R u121 Z2955 121),(R (R (R Z5772 u106 106) u112 112) u124 124),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z751 71),Z3708,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1338 u122 122),(R Z4294 u115 115),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2050,(R (R Z5041 u14 14) u112 112),Z2050,Z2050⟩⟩,⟨⟨(R u71 Z329 71),(R u121 Z3057 121),(R (R Z6738 u28 28) u68 68),(R u71 Z329 71)⟩,⟨(R u84 Z892 84),Z3803,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z4466,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5308 u124 124),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩⟩,⟨⟨Z440,Z3319,(R Z7072 u28 28),Z440⟩,⟨Z1032,Z3873,Z1032,Z1032⟩,⟨Z1589,(R (R (R Z4745 u14 14) u76 76) u114 114),Z1589,Z1589⟩,⟨(R u121 Z2551 121),(R Z5424 u112 112),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2866,(R Z5616 u106 106),(R u65 Z69 65)⟩,⟨Z615,Z3572,(R Z7444 u28 28),Z615⟩,⟨(R u57 Z1248 57),(R Z4066 u14 14),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1902,(R (R Z4977 u14 14) u124 124),Z1902,Z1902⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z5826 u114 114) u124 124),(R u7 Z306 7)⟩,⟨(R (R Z806 u76 76) u112 112),Z3733,(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨(R Z1364 u28 28),Z4310,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R (R Z5054 u14 14) u120 120) u124 124),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z6782 u68 68),(R u7 Z339 7)⟩,⟨(R Z938 u20 20),Z3830,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u126 (R u94 Z1542 94) 126),(R (R Z4584 u106 106) u124 124),(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,⟨Z2404,(R Z5350 u124 124),Z2404,Z2404⟩⟩,⟨⟨(R Z487 u76 76),Z3337,Z7188,(R Z487 u76 76)⟩,⟨Z1077,Z3877,Z1077,Z1077⟩,⟨Z1601,(R (R Z4797 u76 76) u124 124),Z1601,Z1601⟩,⟨(R Z2585 u54 54),(R Z5472 u106 106),(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9804 ok9804)
