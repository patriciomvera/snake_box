import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s32350 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424613) (lf 90117) (lf 90117)) (node (lf 12148056227) (lf 9372062976718496792620) (lf 12148056227) (lf 12148056227)) (node (lf 5570650179) (lf 1103489672657010736) (lf 5570650179) (lf 5570650179)) (lf 1071985919098699946)) (node (node (lf 10268844169) (lf 105563585773579) (lf 10268844169) (lf 10268844169)) (node (lf 24741897609229) (lf 9150666024534118629430) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 7231871349203642138632) (lf 1695823) (lf 1695823)) (lf 16174948529)) (node (node (lf 3422724115) (lf 1144031962157006934) (lf 3422724115) (lf 3422724115)) (node (lf 16174817457) (lf 16107962480) (lf 16174817457) (lf 16174817457)) (node (lf 135804653068439) (lf 936830091722489876) (lf 135804653068439) (lf 135804653068439)) (lf 141304358756543)) (node (node (lf 828746454143238280) (lf 131951865233480) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953526453) (lf 1103463281961631756) (lf 12953526453) (lf 12953526453)) (node (lf 195719848542244) (lf 122058139484192) (lf 195719848542244) (lf 195719848542244)) (lf 3211553))) (node (node (node (lf 1138823) (lf 3375473) (lf 1138823) (lf 1138823)) (node (lf 56628540137507) (lf 15033860148) (lf 56628540137507) (lf 56628540137507)) (node (lf 15302435010) (lf 1103496271069052996) (lf 15302435010) (lf 15302435010)) (lf 69826572574767)) (node (node (lf 702640716170477700) (lf 1144008871808172043) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1062946280693907596) (lf 139650862661696) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14966972619) (lf 1071957875511640072) (lf 14966972619) (lf 14966972619)) (lf 1859763)) (node (node (lf 1243006692703223812) (lf 1080989262411497483) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1466531) (lf 139654083887216) (lf 1466531) (lf 1466531)) (node (lf 122060489244826) (lf 7674701299961603538964) (lf 122060489244826) (lf 122060489244826)) (lf 17248952545)) (node (node (lf 10537353364) (lf 128657894113386) (lf 10537353364) (lf 10537353364)) (node (lf 104465551409306) (lf 1103489670777962516) (lf 104465551409306) (lf 104465551409306)) (node (lf 13208400242012121219110) (lf 7453376408669798318116) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3457325))) (node (node (node (lf 1409392645) (lf 3506553) (lf 1409392645) (lf 1409392645)) (node (lf 12416589991) (lf 9371981916323250487348) (lf 12416589991) (lf 12416589991)) (node (lf 118211393151171) (lf 5534689829625983565832) (lf 118211393151171) (lf 118211393151171)) (lf 140203907735783)) (node (node (lf 1695889) (lf 12885426183) (lf 1695889) (lf 1695889)) (node (lf 12819243183) (lf 15704342600) (lf 12819243183) (lf 12819243183)) (node (lf 1080987069898670224) (lf 6051198665889813790732) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 7986667575)) (node (node (lf 30238650343447) (lf 126454038577176) (lf 30238650343447) (lf 30238650343447)) (node (lf 30239992635415) (lf 1080989269525135460) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610245099727) (lf 828759098526138390) (lf 122610245099727) (lf 122610245099727)) (lf 3383707)) (node (node (lf 12819095707) (lf 981884785868062764) (lf 12819095707) (lf 12819095707)) (node (lf 106115691372703) (lf 1103478676064174106) (lf 106115691372703) (lf 106115691372703)) (node (lf 131407143297191) (lf 8191237165519779430438) (lf 131407143297191) (lf 131407143297191)) (lf 3277119))) (node (node (node (lf 1105927) (lf 117656804573195) (lf 1105927) (lf 1105927)) (node (lf 828759099600830600) (lf 1008923976489680950) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 129207314800843) (lf 7305586267904576503816) (lf 129207314800843) (lf 129207314800843)) (lf 62129856716849)) (node (node (lf 2214731785) (lf 1835147) (lf 2214731785) (lf 2214731785)) (node (lf 11215908654132681342992) (lf 1144046255204073544) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12618104422856248672278) (lf 828753600296828940) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 2105593)) (node (node (lf 7896026205551422750854) (lf 119858848301108) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135802505322663) (lf 9372063014101892137072) (lf 135802505322663) (lf 135802505322663)) (node (lf 6913040483) (lf 891813891624452122) (lf 6913040483) (lf 6913040483)) (lf 3227925)) (node (node (lf 2886000675) (lf 128654404042796) (lf 2886000675) (lf 2886000675)) (node (lf 175926222913568) (lf 1103496268921569316) (lf 175926222913568) (lf 175926222913568)) (node (lf 1630363545428901930) (lf 936853188446388286) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3195211)))) (node (node (node (node (lf 155659) (lf 3408231) (lf 155659) (lf 155659)) (node (lf 12148121765) (lf 8412535051706494795828) (lf 12148121765) (lf 12148121765)) (node (lf 15235326147) (lf 1103503966308384816) (lf 15235326147) (lf 15235326147)) (lf 16175177957)) (node (node (lf 221195) (lf 15033663499) (lf 221195) (lf 221195)) (node (lf 1351106279510458380) (lf 119859652919360) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7449747535) (lf 7231889363602151653384) (lf 7449747535) (lf 7449747535)) (lf 974899)) (node (node (lf 5570224147) (lf 125358956437604) (lf 5570224147) (lf 5570224147)) (node (lf 1466419) (lf 128658162139236) (lf 1466419) (lf 1466419)) (node (lf 16711868569) (lf 7231871355800711905300) (lf 16711868569) (lf 16711868569)) (lf 1153061708850118878)) (node (node (lf 87421711769747) (lf 1835164) (lf 87421711769747) (lf 87421711769747)) (node (lf 16711622837) (lf 134702523580428) (lf 16711622837) (lf 16711622837)) (node (lf 15369789637) (lf 999906875724562464) (lf 15369789637) (lf 15369789637)) (lf 3162407))) (node (node (node (lf 1204363) (lf 3482023) (lf 1204363) (lf 1204363)) (node (lf 10847144912192639614982) (lf 131953475846196) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 125357547602052) (lf 1103496271203270726) (lf 125357547602052) (lf 125357547602052)) (lf 69826438324303)) (node (node (lf 385041) (lf 123157383012404) (lf 385041) (lf 385041)) (node (lf 3288719403) (lf 1053962172457893952) (lf 3288719403) (lf 3288719403)) (node (lf 16040845519) (lf 7305793433487435923464) (lf 16040845519) (lf 16040845519)) (lf 2007269)) (node (node (lf 86321931657349) (lf 85772108103704) (lf 86321931657349) (lf 86321931657349)) (node (lf 169328347856916) (lf 1144037465016746070) (lf 169328347856916) (lf 169328347856916)) (node (lf 1576312102153994270) (lf 7453376399873705295892) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3162371)) (node (node (lf 1302559) (lf 1080990364876013670) (lf 1302559) (lf 1302559)) (node (lf 69823350956079) (lf 1103512760522489876) (lf 69823350956079) (lf 69823350956079)) (node (lf 15504007335) (lf 828755801064947750) (lf 15504007335) (lf 15504007335)) (lf 3244337))) (node (node (node (lf 4630683653) (lf 3416479) (lf 4630683653) (lf 4630683653)) (node (lf 1515687) (lf 1035927976699035702) (lf 1515687) (lf 1515687)) (node (lf 1035945575395639430) (lf 6124985639985762959368) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 131407411994831)) (node (node (lf 1302663) (lf 589831) (lf 1302663) (lf 1302663)) (node (lf 16040452267) (lf 1035945568885194824) (lf 16040452267) (lf 16040452267)) (node (lf 5839151123) (lf 828743704692031500) (lf 5839151123) (lf 5839151123)) (lf 17114783975)) (node (node (lf 84023517438318590189256710) (lf 8855401009271242670104) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11437512784544503578662) (lf 1144040763820064870) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 140202699612319) (lf 891813891356016662) (lf 140202699612319) (lf 140202699612319)) (lf 3260681)) (node (node (lf 14966841503) (lf 105564659515436) (lf 14966841503) (lf 14966841503)) (node (lf 12819292335) (lf 16443179040) (lf 12819292335) (lf 12819292335)) (node (lf 1892581) (lf 882806693443436586) (lf 1892581) (lf 1892581)) (lf 3440961))) (node (node (node (lf 581639) (lf 83567715745803) (lf 581639) (lf 581639)) (node (lf 10994736874783047434250) (lf 9371909859828724056118) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1053962173398212746) (lf 7305604282303086018568) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 202317723467824)) (node (node (lf 5436088337) (lf 15301959780) (lf 5436088337) (lf 5436088337)) (node (lf 106114751783085) (lf 131955757547606) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430134471) (lf 882806691430170636) (lf 14430134471) (lf 14430134471)) (lf 2105581)) (node (node (lf 18143619768329) (lf 1053942378832674870) (lf 18143619768329) (lf 18143619768329)) (node (lf 9076653869361651925142) (lf 134699301470216) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15504023779) (lf 101166210138144) (lf 15504023779) (lf 15504023779)) (lf 3227927)) (node (node (lf 11476983971) (lf 981902378054369324) (lf 11476983971) (lf 11476983971)) (node (lf 106115624272048) (lf 134702523793446) (lf 106115624272048) (lf 106115624272048)) (node (lf 131407546245323) (lf 999906881764573252) (lf 131407546245323) (lf 131407546245323)) (lf 3342673)))) (node (node (node (node (lf 548883) (lf 3391851) (lf 548883) (lf 548883)) (node (lf 15369412773) (lf 981890283963154484) (lf 15369412773) (lf 15369412773)) (node (lf 14161633475) (lf 134703731900490) (lf 14161633475) (lf 14161633475)) (lf 1957999)) (node (node (lf 1269899) (lf 139648446742539) (lf 1269899) (lf 1269899)) (node (lf 95119232770189) (lf 117660629778496) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989319) (lf 7305703361494888349704) (lf 6375989319) (lf 6375989319)) (lf 2023669)) (node (node (lf 14161191059) (lf 131956026204272) (lf 14161191059) (lf 14161191059)) (node (lf 3691405347) (lf 128658296356966) (lf 3691405347) (lf 3691405347)) (node (lf 136354475983000) (lf 7231916391796985692180) (lf 136354475983000) (lf 136354475983000)) (lf 1148553160883421374)) (node (node (lf 120407060603027) (lf 16107405424) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819259563) (lf 1103512759985618956) (lf 12819259563) (lf 12819259563)) (node (lf 9003074083391570215076) (lf 828753601907441700) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3309863))) (node (node (node (lf 1597587) (lf 3473779) (lf 1597587) (lf 1597587)) (node (lf 12282290339) (lf 1026940573888315444) (lf 12282290339) (lf 12282290339)) (node (lf 47834058006599) (lf 1103503968053215306) (lf 47834058006599) (lf 47834058006599)) (lf 110621361578709332567834670)) (node (node (lf 385055) (lf 12214919222) (lf 385055) (lf 385055)) (node (lf 3154468903) (lf 8855464081656258527296) (lf 3154468903) (lf 3154468903)) (node (lf 62127843385361) (lf 8781532959386884407304) (lf 62127843385361) (lf 62127843385361)) (lf 8121147495)) (node (node (lf 702645114753925252) (lf 98966247473176) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 99517816152213) (lf 125359359737956) (lf 99517816152213) (lf 99517816152213)) (node (lf 123710025195727) (lf 8781587009179482718228) (lf 123710025195727) (lf 123710025195727)) (lf 3260675)) (node (node (lf 6375612447) (lf 1117024659453182064) (lf 6375612447) (lf 6375612447)) (node (lf 11732417495893667069982) (lf 1103478675795738646) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 16577781959) (lf 882806693175001126) (lf 16577781959) (lf 16577781959)) (lf 3391797))) (node (node (node (lf 11074084997) (lf 3441023) (lf 11074084997) (lf 11074084997)) (node (lf 1450149) (lf 15033876534) (lf 1450149) (lf 1450149)) (node (lf 40136939708425) (lf 7231790284410349322248) (lf 40136939708425) (lf 40136939708425)) (lf 140203773452495)) (node (node (lf 1695903) (lf 117653516124167) (lf 1695903) (lf 1695903)) (node (lf 1450033) (lf 131956428636232) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 7453151215494289850380) (lf 14430134419) (lf 14430134419)) (lf 16577781943)) (node (node (lf 118207768879251) (lf 9371981900930087698456) (lf 118207768879251) (lf 118207768879251)) (node (lf 101717107957911) (lf 9371981942711529554020) (lf 101717107957911) (lf 101717107957911)) (node (lf 9371954918370892693662) (lf 7305793441184017317910) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3195149)) (node (node (lf 1297071879269629976) (lf 1035922479140896812) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 17114325151) (lf 134705073340448) (lf 17114325151) (lf 17114325151)) (node (lf 1974501) (lf 891813893100847152) (lf 1974501) (lf 1974501)) (lf 3162439))) (node (node (node (lf 1630343) (lf 1026904284635267079) (lf 1630343) (lf 1630343)) (node (lf 15772000427) (lf 1053962171786805302) (lf 15772000427) (lf 15772000427)) (node (lf 5436432397) (lf 891787497707929608) (lf 5436432397) (lf 5436432397)) (lf 17248952559)) (node (node (lf 14026940557) (lf 16107044875) (lf 14026940557) (lf 14026940557)) (node (lf 132504104607919) (lf 15436824678) (lf 132504104607919) (lf 132504104607919)) (node (lf 14967038103) (lf 1071957875780075532) (lf 14967038103) (lf 14967038103)) (lf 69826438225983)) (node (node (lf 84122774184073) (lf 12886179904) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115288719541) (lf 134702523547656) (lf 106115288719541) (lf 106115288719541)) (node (lf 15772475619) (lf 101166881308704) (lf 15772475619) (lf 15772475619)) (lf 3408153)) (node (node (lf 1351717) (lf 1053962171115716652) (lf 1351717) (lf 1351717)) (node (lf 140750441873584) (lf 1103492970520854566) (lf 140750441873584) (lf 140750441873584)) (node (lf 131407411962059) (lf 999907981276201030) (lf 131407411962059) (lf 131407411962059)) (lf 3490135)))) (node (node (node (node (lf 1138821) (lf 3162479) (lf 1138821) (lf 1138821)) (node (lf 125905692565637) (lf 1035926877187407924) (lf 125905692565637) (lf 125905692565637)) (node (lf 55530236715075) (lf 1103489673596534846) (lf 55530236715075) (lf 55530236715075)) (lf 62129856929839)) (node (node (lf 9887652990688889487364) (lf 119858310512647) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 130304007577741) (lf 126456722931776) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027448519) (lf 891813890416492552) (lf 14027448519) (lf 14027448519)) (lf 2023651)) (node (node (lf 12013756563) (lf 131956428824688) (lf 12013756563) (lf 12013756563)) (node (lf 12148170899) (lf 131957099724906) (lf 12148170899) (lf 12148170899)) (node (lf 122610245066955) (lf 891813891221798932) (lf 122610245066955) (lf 122610245066955)) (lf 17249067201)) (node (node (lf 14698111123) (lf 131956026343536) (lf 14698111123) (lf 14698111123)) (node (lf 12752142506) (lf 1103473178103300116) (lf 12752142506) (lf 12752142506)) (node (lf 56631493189671) (lf 891813892295540772) (lf 56631493189671) (lf 56631493189671)) (lf 3260715))) (node (node (node (lf 872488965) (lf 3408249) (lf 872488965) (lf 872488965)) (node (lf 8486322024707295297670) (lf 1144034164200161332) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217785703672605851654) (lf 5460866824533992112136) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 132507192090855)) (node (node (lf 1187979) (lf 123157517230134) (lf 1187979) (lf 1187979)) (node (lf 7449468967) (lf 1785928) (lf 7449468967) (lf 7449468967)) (node (lf 131956429430990) (lf 8191291192222633558024) (lf 131956429430990) (lf 131956429430990)) (lf 8523800663)) (node (node (lf 810733705035423876) (lf 8412580072309605793816) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 9002839869819446395028) (lf 136354476015736) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 140202833862871) (lf 936831191234117654) (lf 140202833862871) (lf 140202833862871)) (lf 3449251)) (node (node (lf 4228112407) (lf 98967589650476) (lf 4228112407) (lf 4228112407)) (node (lf 12953575599) (lf 1103496267982045206) (lf 12953575599) (lf 12953575599)) (node (lf 131407143526567) (lf 999900283486847014) (lf 131407143526567) (lf 131407143526567)) (lf 3359031))) (node (node (node (lf 13221601413) (lf 83571943604235) (lf 13221601413) (lf 13221601413)) (node (lf 12416589961) (lf 131953610063926) (lf 12416589961) (lf 12416589961)) (node (lf 1477220814650114056) (lf 8781316786604770230280) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 9372026984762365821102)) (node (node (lf 1140957193) (lf 14362001419) (lf 1140957193) (lf 1140957193)) (node (lf 35737416605713) (lf 1080990361923141704) (lf 35737416605713) (lf 35737416605713)) (node (lf 1761367) (lf 7674521151578461880332) (lf 1761367) (lf 1761367)) (lf 25233924214)) (node (node (lf 6715326495144419672198) (lf 1035922482765021228) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107859607) (lf 9150666050922397696102) (lf 101717107859607) (lf 101717107859607)) (node (lf 141302345490641) (lf 7674737329858134196246) (lf 141302345490641) (lf 141302345490641)) (lf 3260687)) (node (node (lf 1335331) (lf 14631141420) (lf 1335331) (lf 1335331)) (node (lf 1581121) (lf 134702523777060) (lf 1581121) (lf 1581121)) (node (lf 1925227) (lf 7453376415266868084784) (lf 1925227) (lf 1925227)) (lf 3293511))) (node (node (node (lf 9739988966106397196292) (lf 1143997877296545816) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8633859947400709554314) (lf 8855464076158700388406) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 663621) (lf 7231862342004387381256) (lf 663621) (lf 663621)) (lf 16175177937)) (node (node (lf 936845489248239752) (lf 17046683659) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 106114751766673) (lf 17047437438) (lf 106114751766673) (lf 106114751766673)) (node (lf 122609976631495) (lf 7674521155976508391444) (lf 122609976631495) (lf 122609976631495)) (lf 14093884494345342271550)) (node (node (lf 12416393367) (lf 1278024) (lf 12416393367) (lf 12416393367)) (node (lf 106115288719513) (lf 1103492968507588616) (lf 106115288719513) (lf 106115288719513)) (node (lf 15772442787) (lf 107764488110112) (lf 15772442787) (lf 15772442787)) (lf 3244315)) (node (node (lf 55528894341157) (lf 8634103141776224976940) (lf 55528894341157) (lf 55528894341157)) (node (lf 5570601027) (lf 1103490771766001706) (lf 5570601027) (lf 5570601027)) (node (lf 1071986469458690250) (lf 7453376422963449479230) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3342687))))) (node (node (node (node (node (lf 155653) (lf 3457381) (lf 155653) (lf 155653)) (node (lf 15369281699) (lf 819754093060210740) (lf 15369281699) (lf 15369281699)) (node (lf 13356277955) (lf 1103490772168654896) (lf 13356277955) (lf 13356277955)) (lf 16175177963)) (node (node (lf 684626317392527492) (lf 10469572619) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 26941055082509) (lf 9372026953419035902006) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465227) (lf 7305658325498614562824) (lf 5436465227) (lf 5436465227)) (lf 141303419117745)) (node (node (lf 5570207763) (lf 15034171399) (lf 5570207763) (lf 5570207763)) (node (lf 16174686353) (lf 16644833400) (lf 16174686353) (lf 16174686353)) (node (lf 9076798001593970114710) (lf 828752501322055700) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 140204310388927)) (node (node (lf 1269787) (lf 136349911810120) (lf 1269787) (lf 1269787)) (node (lf 106115288703129) (lf 134699569905676) (lf 106115288703129) (lf 106115288703129)) (node (lf 1603336999258325028) (lf 130854232637472) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3244321))) (node (node (node (lf 1204359) (lf 3408241) (lf 1204359) (lf 1204359)) (node (lf 56628540203047) (lf 125356405981236) (lf 56628540203047) (lf 56628540203047)) (node (lf 13222035588) (lf 1103503967650562116) (lf 13222035588) (lf 13222035588)) (lf 69826438324327)) (node (node (lf 774698310208405636) (lf 12080021511) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1062944631225090188) (lf 9371909865326282195008) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040714443) (lf 7231979435594699227144) (lf 16040714443) (lf 16040714443)) (lf 1728691)) (node (node (lf 86321931657363) (lf 1144039658134208523) (lf 86321931657363) (lf 86321931657363)) (node (lf 1466515) (lf 139654620758136) (lf 1466515) (lf 1466515)) (node (lf 122060489179290) (lf 7305793440084505690132) (lf 122060489179290) (lf 122060489179290)) (lf 17248952513)) (node (node (lf 10537353356) (lf 131956428996720) (lf 10537353356) (lf 10537353356)) (node (lf 1564735) (lf 1103490770289606676) (lf 1564735) (lf 1564735)) (node (lf 13208400238163494748198) (lf 7674737337554715590692) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3522861))) (node (node (node (lf 2483134469) (lf 3539321) (lf 2483134469) (lf 2483134469)) (node (lf 11879637129) (lf 9372062981116543303732) (lf 11879637129) (lf 11879637129)) (node (lf 127008023044291) (lf 5682263782215928414216) (lf 127008023044291) (lf 127008023044291)) (lf 140203907735759)) (node (node (lf 1302667) (lf 12885426187) (lf 1302667) (lf 1302667)) (node (lf 16040468655) (lf 16107044936) (lf 16040468655) (lf 16040468655)) (node (lf 131956429430928) (lf 6124985642184786214924) (lf 131956429430928) (lf 131956429430928)) (lf 17114800375)) (node (node (lf 47830836387863) (lf 131951596797976) (lf 47830836387863) (lf 47830836387863)) (node (lf 34638307581975) (lf 1117018066544164964) (lf 34638307581975) (lf 34638307581975)) (node (lf 140202699612375) (lf 7674638250666331865110) (lf 140202699612375) (lf 140202699612375)) (lf 3178761)) (node (node (lf 14966579355) (lf 1008906383632285740) (lf 14966579355) (lf 14966579355)) (node (lf 140200686117047) (lf 134701180551200) (lf 140200686117047) (lf 140200686117047)) (node (lf 135805189808295) (lf 7453376409769309945894) (lf 135805189808295) (lf 135805189808295)) (lf 3309887))) (node (node (node (lf 73735) (lf 15033491467) (lf 73735) (lf 73735)) (node (lf 1400875) (lf 8486466144289054965814) (lf 1400875) (lf 1400875)) (node (lf 129207314768067) (lf 7674521149379438624776) (lf 129207314768067) (lf 129207314768067)) (lf 202317723713616)) (node (node (lf 3288473609) (lf 15301640199) (lf 3288473609) (lf 3288473609)) (node (lf 11216124826914795126800) (lf 14631485526) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12618104419007622332438) (lf 828755799320117260) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 17249018041)) (node (node (lf 1253401) (lf 1035926880811532340) (lf 1253401) (lf 1253401)) (node (lf 135802505322647) (lf 1103458883646619656) (lf 135802505322647) (lf 135802505322647)) (node (lf 7181475939) (lf 936849887898239002) (lf 7181475939) (lf 7181475939)) (lf 3277077)) (node (node (lf 11476967587) (lf 131952938975276) (lf 11476967587) (lf 11476967587)) (node (lf 106115691389105) (lf 1103503965503078436) (lf 106115691389105) (lf 106115691389105)) (node (lf 1630361895557480490) (lf 891820490707484740) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3342667)))) (node (node (node (node (lf 286731) (lf 3424615) (lf 286731) (lf 286731)) (node (lf 11611185285) (lf 9150404814656219037748) (lf 11611185285) (lf 11611185285)) (node (lf 13624729795) (lf 1103512762401538096) (lf 13624729795) (lf 13624729795)) (lf 16175177901)) (node (node (lf 352267) (lf 125354795368459) (lf 352267) (lf 352267)) (node (lf 1351104630041640972) (lf 1035933474257174592) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5302214727) (lf 7674611221371986198536) (lf 5302214727) (lf 5302214727)) (lf 811059)) (node (node (lf 10134659219) (lf 126458468032614) (lf 10134659219) (lf 10134659219)) (node (lf 3691421747) (lf 131956697071716) (lf 3691421747) (lf 3691421747)) (node (lf 16711950489) (lf 7674593213570546450452) (lf 16711950489) (lf 16711950489)) (lf 1153061708850118846)) (node (node (lf 10671595675) (lf 15302099044) (lf 10671595675) (lf 10671595675)) (node (lf 12953526425) (lf 1103489670241091596) (lf 12953526425) (lf 12953526425)) (node (lf 15906676933) (lf 1071964470836232224) (lf 15906676933) (lf 15906676933)) (lf 3211559))) (node (node (node (lf 1335435) (lf 3359091) (lf 1335435) (lf 1335435)) (node (lf 10847144912193109417990) (lf 136351522422836) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15302434948) (lf 1103503967784779846) (lf 15302434948) (lf 15302434948)) (lf 69826438324271)) (node (node (lf 647185) (lf 1026919677798285319) (lf 647185) (lf 647185)) (node (lf 3288719399) (lf 1080983770222166080) (lf 3288719399) (lf 3288719399)) (node (lf 1712209) (lf 7453367386077380771848) (lf 1712209) (lf 1712209)) (lf 2007221)) (node (node (lf 99516339658901) (lf 10470227992) (lf 99516339658901) (lf 99516339658901)) (node (lf 1387137825643986964) (lf 8855464093750886432854) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1576329145188204574) (lf 7674737328758622568468) (lf 1576329145188204574) (lf 1576329145188204574)) (lf 3187075)) (node (node (lf 2214846491) (lf 1117019161895043174) (lf 2214846491) (lf 2214846491)) (node (lf 69823350956063) (lf 134700240994326) (lf 69823350956063) (lf 69823350956063)) (node (lf 16577847527) (lf 828759099599880230) (lf 16577847527) (lf 16577847527)) (lf 3260721))) (node (node (node (lf 4630814725) (lf 3359103) (lf 4630814725) (lf 4630814725)) (node (lf 1368201) (lf 1144014369366540342) (lf 1368201) (lf 1368201)) (node (lf 1035945575865442438) (lf 6493920521460625080328) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 131407411994799)) (node (node (lf 1433735) (lf 1105992) (lf 1433735) (lf 1433735)) (node (lf 12819226791) (lf 131956025983048) (lf 12819226791) (lf 12819226791)) (node (lf 1522263958621798418) (lf 7010429357724455305228) (lf 1522263958621798418) (lf 1522263958621798418)) (lf 17114783959)) (node (node (lf 84023517546408279848181766) (lf 9371909843336049639448) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11437512784544503578646) (lf 1080992568060018794) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 140202699579599) (lf 936849887629803542) (lf 140202699579599) (lf 140202699579599)) (lf 3293449)) (node (node (lf 35736342700049) (lf 981890283426283564) (lf 35736342700049) (lf 35736342700049)) (node (lf 12819292319) (lf 134703328296992) (lf 12819292319) (lf 12819292319)) (node (lf 16712081639) (lf 891813892698193962) (lf 16712081639) (lf 16712081639)) (lf 3473729))) (node (node (node (lf 1122439) (lf 10201653272) (lf 1122439) (lf 1122439)) (node (lf 11745468587) (lf 123159933534262) (lf 11745468587) (lf 11745468587)) (node (lf 8634058124478159274122) (lf 7674539163777948139528) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16175194349)) (node (node (lf 5436219409) (lf 15435874311) (lf 5436219409) (lf 5436219409)) (node (lf 132503030849709) (lf 139652339056726) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430134423) (lf 891813890684928012) (lf 14430134423) (lf 14430134423)) (lf 2007277)) (node (node (lf 18143619751945) (lf 1080963976596946998) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076626847213796245654) (lf 1103472077786349576) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15772459235) (lf 882796790993436704) (lf 15772459235) (lf 15772459235)) (lf 3277079)) (node (node (lf 12013887651) (lf 9150548925446248644652) (lf 12013887651) (lf 12013887651)) (node (lf 1153027620231119024) (lf 1103486373450989606) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 131407546245291) (lf 1071964475802632260) (lf 131407546245291) (lf 131407546245291)) (lf 3277139)))) (node (node (node (node (lf 548899) (lf 3441003) (lf 548899) (lf 548899)) (node (lf 15369281669) (lf 12080185396) (lf 15369281669) (lf 15369281669)) (node (lf 15235375299) (lf 134704134553680) (lf 15235375299) (lf 15235375299)) (lf 62129856929895)) (node (node (lf 1400971) (lf 810742494416699403) (lf 1400971) (lf 1400971)) (node (lf 130303739125901) (lf 14631305280) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449731143) (lf 7674638242969750470664) (lf 7449731143) (lf 7449731143)) (lf 2007267)) (node (node (lf 10403111059) (lf 125359358771211) (lf 10403111059) (lf 10403111059)) (node (lf 12282405043) (lf 131956831289446) (lf 12282405043) (lf 12282405043)) (node (lf 16644751512) (lf 7674638249566820237332) (lf 16644751512) (lf 16644751512)) (lf 17249067257)) (node (node (lf 14698127515) (lf 16644276344) (lf 14698127515) (lf 14698127515)) (node (lf 12819259547) (lf 1103464382010146836) (lf 12819259547) (lf 12819259547)) (node (lf 1892455) (lf 828755800930730020) (lf 1892455) (lf 1892455)) (lf 3326247))) (node (node (node (lf 1597603) (lf 3506547) (lf 1597603) (lf 1597603)) (node (lf 15503515811) (lf 1035947773143072820) (lf 15503515811) (lf 15503515811)) (node (lf 56630687899719) (lf 1103512764146368586) (lf 56630687899719) (lf 56630687899719)) (lf 110620845065368920025317422)) (node (node (lf 647199) (lf 12214255627) (lf 647199) (lf 647199)) (node (lf 4228243499) (lf 9150620994035402981440) (lf 4228243499) (lf 4228243499)) (node (lf 12396716465226540187664) (lf 7674737322161552801800) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 8121147479)) (node (node (lf 810733705035423890) (lf 7896026202248525037592) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 101716973625493) (lf 126458871365734) (lf 101716973625493) (lf 101716973625493)) (node (lf 140202833862875) (lf 101165136347158) (lf 140202833862875) (lf 140202833862875)) (lf 3293443)) (node (node (lf 2080595991) (lf 1144046257217454192) (lf 2080595991) (lf 2080595991)) (node (lf 96114251527134608588390430) (lf 134702523662358) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 16577781927) (lf 891813892429758502) (lf 16577781927) (lf 16577781927)) (lf 3424565))) (node (node (node (lf 13221568645) (lf 3473791) (lf 13221568645) (lf 13221568645)) (node (lf 12416491657) (lf 125356540198966) (lf 12416491657) (lf 12416491657)) (node (lf 44535120453641) (lf 7305577260705321746440) (lf 44535120453641) (lf 44535120453641)) (lf 9372026984762366017742)) (node (node (lf 1695919) (lf 14630322187) (lf 1695919) (lf 1695919)) (node (lf 35737416622125) (lf 1117018059967332424) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698569923) (lf 7674512144379207122956) (lf 14698569923) (lf 14698569923)) (lf 16577650871)) (node (node (lf 100615985504407) (lf 94568469561388) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015777091751) (lf 8855491123045232099428) (lf 105015777091751) (lf 105015777091751)) (node (lf 9371950412022486253726) (lf 7674728322658879438870) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3162383)) (node (node (lf 1297071879269629968) (lf 1116987273641525292) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 140200551833775) (lf 134706147213344) (lf 140200551833775) (lf 140200551833775)) (node (lf 2040037) (lf 7305793455477668479024) (lf 2040037) (lf 2040037)) (lf 3211591))) (node (node (node (lf 1122313) (lf 1035911486239457304) (lf 1122313) (lf 1122313)) (node (lf 11745452195) (lf 1080983769551077430) (lf 11745452195) (lf 11745452195)) (node (lf 614469) (lf 936823494652723208) (lf 614469) (lf 614469)) (lf 16175194321)) (node (node (lf 11879456905) (lf 16644104312) (lf 11879456905) (lf 11879456905)) (node (lf 12953460909) (lf 15705260138) (lf 12953460909) (lf 12953460909)) (node (lf 16577650887) (lf 7453376395475658784780) (lf 16577650887) (lf 16577650887)) (lf 1720444884563640414)) (node (node (lf 101715094462613) (lf 119859653607488) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416639157) (lf 1103486371437723656) (lf 12416639157) (lf 12416639157)) (node (lf 15504007363) (lf 882802288551657504) (lf 15504007363) (lf 15504007363)) (lf 3490073)) (node (node (lf 29140078338083) (lf 1080983768879988780) (lf 29140078338083) (lf 29140078338083)) (node (lf 1597507) (lf 1103496269055787046) (lf 1597507) (lf 1597507)) (node (lf 131407411962027) (lf 1071965575314260038) (lf 131407411962027) (lf 131407411962027)) (lf 3162463)))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (node (lf 125906229436549) (lf 1144013269854912564) (lf 125906229436549) (lf 125906229436549)) (node (lf 6778560579) (lf 1103490773108179006) (lf 6778560579) (lf 6778560579)) (lf 69826572574823)) (node (node (lf 95118293082253) (lf 123156845395979) (lf 95118293082253) (lf 95118293082253)) (node (lf 130303739076749) (lf 128655746220096) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966989007) (lf 909828288926007304) (lf 14966989007) (lf 14966989007)) (lf 2023635)) (node (node (lf 14161240211) (lf 136354475335800) (lf 14161240211) (lf 14161240211)) (node (lf 1499315) (lf 136355146301546) (lf 1499315) (lf 1499315)) (node (lf 122610245066907) (lf 936849887495585812) (lf 122610245066907) (lf 122610245066907)) (lf 17249018097)) (node (node (lf 8043492070650799079562) (lf 139652607737982) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12752142490) (lf 1103478675661520916) (lf 12752142490) (lf 12752142490)) (node (lf 61029808136231) (lf 936849888569327652) (lf 61029808136231) (lf 61029808136231)) (lf 3309867))) (node (node (node (lf 1409359877) (lf 3424633) (lf 1409359877) (lf 1409359877)) (node (lf 12416508069) (lf 1053965470187470900) (lf 12416508069) (lf 12416508069)) (node (lf 98531217821732469624815622) (lf 828739306377019400) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 140203907735787)) (node (node (lf 1187975) (lf 1026920777309929483) (lf 1187975) (lf 1187975)) (node (lf 7449600047) (lf 1835080) (lf 7449600047) (lf 7449600047)) (node (lf 123159329751184) (lf 5534689831825006821388) (lf 123159329751184) (lf 123159329751184)) (lf 8523800631)) (node (node (lf 1237015) (lf 10201137176) (lf 1237015) (lf 1237015)) (node (lf 1098977826827436180) (lf 139653010899070) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123710025162911) (lf 7674584207470803320854) (lf 123710025162911) (lf 123710025162911)) (lf 3482023)) (node (node (lf 6375596055) (lf 981883686356418604) (lf 6375596055) (lf 6375596055)) (node (lf 12953575583) (lf 1103503964563554326) (lf 12953575583) (lf 12953575583)) (node (lf 127008828350631) (lf 1071957877524906022) (lf 127008828350631) (lf 127008828350631)) (lf 3424567))) (node (node (node (lf 11074183301) (lf 105562176487435) (lf 11074183301) (lf 11074183301)) (node (lf 1515697) (lf 136351656640566) (lf 1515697) (lf 1515697)) (node (lf 1477224663142154248) (lf 675614713043927048) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 9372026984762097385646)) (node (node (lf 2214731789) (lf 1785867) (lf 2214731789) (lf 2214731789)) (node (lf 62126769446957) (lf 1144040757645852744) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232641470535) (lf 101164465258508) (lf 52232641470535) (lf 52232641470535)) (lf 25233924214)) (node (node (lf 7895918115861830975622) (lf 1144008873822109740) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135802102669463) (lf 9372063008604333998182) (lf 135802102669463) (lf 135802102669463)) (node (lf 17248821457) (lf 8191246163922941165590) (lf 17248821457) (lf 17248821457)) (lf 3293455)) (node (node (lf 2617548835) (lf 15033794604) (lf 2617548835) (lf 2617548835)) (node (lf 35738356162593) (lf 1103486373316771876) (lf 35738356162593) (lf 35738356162593)) (node (lf 61030076604459) (lf 7674737344151785357360) (lf 61030076604459) (lf 61030076604459)) (lf 3342663))) (node (node (node (lf 79791760533807327459983364) (lf 94568469331979) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1417261) (lf 9371972910223507357750) (lf 1417261) (lf 1417261)) (node (lf 5436383245) (lf 7305649318299359805448) (lf 5436383245) (lf 5436383245)) (lf 16175177905)) (node (node (lf 1204243) (lf 1035945571099918422) (lf 1204243) (lf 1204243)) (node (lf 132504104607917) (lf 15302656100) (lf 132504104607917) (lf 132504104607917)) (node (lf 118211661586583) (lf 101165002129428) (lf 118211661586583) (lf 118211661586583)) (lf 141304358953199)) (node (node (lf 10268876937) (lf 15033663560) (lf 10268876937) (lf 10268876937)) (node (lf 136902151184567) (lf 1103496267042521096) (lf 136902151184567) (lf 136902151184567)) (node (lf 8634112179769926238370) (lf 108863999754272) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3277083)) (node (node (lf 55528894275589) (lf 9150620983040286703660) (lf 55528894275589) (lf 55528894275589)) (node (lf 5033746499) (lf 1103503965905731626) (lf 5033746499) (lf 5033746499)) (node (lf 1071986469458690218) (lf 7674737351848366751806) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3514795))))) (node (node (node (node (node (lf 286725) (lf 3539301) (lf 286725) (lf 286725)) (node (lf 125905692565667) (lf 100067638165556) (lf 125905692565667) (lf 125905692565667)) (node (lf 13624713411) (lf 1103492971191943216) (lf 13624713411) (lf 13624713411)) (lf 15906726117)) (node (node (lf 1138699) (lf 1277963) (lf 1138699) (lf 1138699)) (node (lf 11068262641749675245580) (lf 9372062982216054931510) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5436465223) (lf 7674593206973476683784) (lf 5436465223) (lf 5436465223)) (lf 9445818464107209818288)) (node (node (lf 1812127763) (lf 125358956118023) (lf 1812127763) (lf 1812127763)) (node (lf 132504104607889) (lf 17047486590) (lf 132504104607889) (lf 132504104607889)) (node (lf 16711950551) (lf 7674584206371291693076) (lf 16711950551) (lf 16711950551)) (lf 140204310257855)) (node (node (lf 1270031589404983306) (lf 14362574934) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 136902151184565) (lf 1103472078054785036) (lf 136902151184565) (lf 136902151184565)) (node (lf 195719848296484) (lf 891820483057057824) (lf 195719848296484) (lf 195719848296484)) (lf 3277089))) (node (node (node (lf 1335431) (lf 3441009) (lf 1335431) (lf 1335431)) (node (lf 10846928735012479320070) (lf 126455917625396) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125357547602052) (lf 1103512763743715396) (lf 125357547602052) (lf 125357547602052)) (lf 61030076833871)) (node (node (lf 774704907278172292) (lf 12080021515) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1062946280693858444) (lf 123159933616192) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14966972615) (lf 7305766411889671651336) (lf 14966972615) (lf 14966972615)) (lf 1108019663920054450)) (node (node (lf 99516071190675) (lf 1080992560946429963) (lf 99516071190675) (lf 99516071190675)) (node (lf 1482805) (lf 1035947775424774230) (lf 1482805) (lf 1482805)) (node (lf 120410617757850) (lf 7674728321559367811092) (lf 120410617757850) (lf 120410617757850)) (lf 17248821441)) (node (node (lf 86321998758028) (lf 136354475507832) (lf 86321998758028) (lf 86321998758028)) (node (lf 35738356211743) (lf 1103496267847827476) (lf 35738356211743) (lf 35738356211743)) (node (lf 16040911075) (lf 8191246171619522560036) (lf 16040911075) (lf 16040911075)) (lf 3178801))) (node (node (node (lf 4630618117) (lf 3187075) (lf 4630618117) (lf 4630618117)) (node (lf 1450151) (lf 105565330604086) (lf 1450151) (lf 1450151)) (node (lf 963883583311200390) (lf 666607513789169672) (lf 963883583311200390) (lf 963883583311200390)) (lf 140203907735727)) (node (node (lf 1433739) (lf 963875882433953856) (lf 1433739) (lf 1433739)) (node (lf 11745452199) (lf 16643981384) (lf 11745452199) (lf 11745452199)) (node (lf 1728595) (lf 6272559594774731063308) (lf 1728595) (lf 1728595)) (lf 16712130775)) (node (node (lf 47832447000599) (lf 136349643374616) (lf 47832447000599) (lf 47832447000599)) (node (lf 65424633159703) (lf 1144039664308437092) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610245099679) (lf 855785094336987158) (lf 122610245099679) (lf 122610245099679)) (lf 3211529)) (node (node (lf 12819095703) (lf 9150404810258172526636) (lf 12819095703) (lf 12819095703)) (node (lf 140200686117039) (lf 134701314785312) (lf 140200686117039) (lf 140200686117039)) (node (lf 9076870067985174806694) (lf 7674737338654227218470) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3350935))) (node (node (node (lf 188423) (lf 864774700399067160) (lf 188423) (lf 188423)) (node (lf 10994466657705893576714) (lf 8855401025763917086774) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 981897982089117834) (lf 828747002958528520) (lf 981897982089117834) (lf 981897982089117834)) (lf 202317723713584)) (node (node (lf 5435957257) (lf 15301927012) (lf 5435957257) (lf 5435957257)) (node (lf 11216124835161333678096) (lf 15034138710) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 12618104422856248573974) (lf 828759097855049740) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 2039993)) (node (node (lf 18143619768341) (lf 1116991674104348724) (lf 18143619768341) (lf 18143619768341)) (node (lf 7010591510958326464662) (lf 1103463281693196296) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6778806339) (lf 7453376403172240179226) (lf 6778806339) (lf 6778806339)) (lf 3162391)) (node (node (lf 12013838499) (lf 136350985551916) (lf 12013838499) (lf 12013838499)) (node (lf 141300197744825) (lf 1103512761596231716) (lf 141300197744825) (lf 141300197744825)) (node (lf 13355938164155175485482) (lf 909834889216999492) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3178833)))) (node (node (node (node (lf 548875) (lf 3457383) (lf 548875) (lf 548875)) (node (lf 15369347237) (lf 864790089333997620) (lf 15369347237) (lf 15369347237)) (node (lf 14161600707) (lf 134703329247300) (lf 14161600707) (lf 14161600707)) (lf 15906676909)) (node (node (lf 614411) (lf 128653330300939) (lf 614411) (lf 614411)) (node (lf 97318390292645) (lf 1053947873035092032) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989323) (lf 828759097586614280) (lf 6375989323) (lf 6375989323)) (lf 679987)) (node (node (lf 10403094675) (lf 126458468065382) (lf 10403094675) (lf 10403094675)) (node (lf 3557187619) (lf 136354743648356) (lf 3557187619) (lf 3557187619)) (node (lf 16644833494) (lf 8781397857995132813332) (lf 16644833494) (lf 16644833494)) (lf 1153061708849987774)) (node (node (lf 120407194837147) (lf 15436316774) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711688377) (lf 1103490769752735756) (lf 16711688377) (lf 16711688377)) (node (lf 15906676901) (lf 909835981346619424) (lf 15906676901) (lf 15906676901)) (lf 3227943))) (node (node (node (lf 1597579) (lf 3391859) (lf 1597579) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 139650057355316) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630279) (lf 1103512763877933126) (lf 1630279) (lf 1630279)) (lf 69826438291535)) (node (node (lf 385035) (lf 1026919677798285323) (lf 385035) (lf 385035)) (node (lf 4228259887) (lf 1144034165005467712) (lf 4228259887) (lf 4228259887)) (node (lf 62127843434569) (lf 7674728314962298044424) (lf 62127843434569) (lf 62127843434569)) (lf 2023543)) (node (node (lf 99516071190661) (lf 963856092365504536) (lf 99516071190661) (lf 99516071190661)) (node (lf 169328347742228) (lf 9371981935014948159574) (lf 169328347742228) (lf 169328347742228)) (node (lf 12913288357382309134366) (lf 8191246162823429537812) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3195139)) (node (node (lf 2214846487) (lf 1117021360918298730) (lf 2214846487) (lf 2214846487)) (node (lf 69823216672815) (lf 1103472078725873686) (lf 69823216672815) (lf 69823216672815)) (node (lf 16040911047) (lf 8191147093527231856678) (lf 16040911047) (lf 16040911047)) (lf 3309873))) (node (node (node (lf 9463472261) (lf 3383707) (lf 9463472261) (lf 9463472261)) (node (lf 12416589989) (lf 117659958689846) (lf 12416589989) (lf 12416589989)) (node (lf 8486466157489704943750) (lf 828743704423596040) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 140203773485263)) (node (node (lf 1695879) (lf 589835) (lf 1695879) (lf 1695879)) (node (lf 16040452263) (lf 136354072559688) (lf 16040452263) (lf 16040452263)) (node (lf 14698602707) (lf 7231790286609372577804) (lf 14698602707) (lf 14698602707)) (lf 17114783927)) (node (node (lf 84023517546408279781031942) (lf 8855464059666025971736) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11437512780695877238806) (lf 1144046261378203760) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8265145767599913156766) (lf 999900282413105174) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3326217)) (node (node (lf 10625612834976808763408) (lf 11543314476) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 17114325175) (lf 134703462531104) (lf 17114325175) (lf 17114325175)) (node (lf 1974503) (lf 7453376411968333201450) (lf 1974503) (lf 1974503)) (lf 3522881))) (node (node (node (lf 1237127) (lf 963853892201398296) (lf 1237127) (lf 1237127)) (node (lf 11611234467) (lf 1026940574022533174) (lf 11611234467) (lf 11611234467)) (node (lf 5436432453) (lf 101164196823048) (lf 5436432453) (lf 5436432453)) (lf 132507192107217)) (node (node (lf 9731940489) (lf 15435874315) (lf 9731940489) (lf 9731940489)) (node (lf 12953460911) (lf 1835226) (lf 12953460911) (lf 12953460911)) (node (lf 14967038151) (lf 909828289194442764) (lf 14967038151) (lf 14967038151)) (lf 17181868268)) (node (node (lf 1261025489527685128) (lf 1116992773615976502) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 9076653869361651826838) (lf 1103473177297993736) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15369789635) (lf 891803990382395424) (lf 15369789635) (lf 15369789635)) (lf 3293463)) (node (node (lf 15235113123) (lf 1026940573351444524) (lf 15235113123) (lf 15235113123)) (node (lf 140750441922744) (lf 1103489671985922086) (lf 140750441922744) (lf 140750441922744)) (node (lf 130307900334251) (lf 909835988728627270) (lf 130307900334251) (lf 130307900334251)) (lf 3359063)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457387) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517413499013) (lf 119858847612980) (lf 99517413499013) (lf 99517413499013)) (node (lf 8338874188302428700867) (lf 134705074077790) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 69826572574827)) (node (node (lf 1663115) (lf 11543085063) (lf 1663115) (lf 1663115)) (node (lf 97318390243469) (lf 15033958464) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449862223) (lf 855785093397463048) (lf 7449862223) (lf 7449862223)) (lf 2007251)) (node (node (lf 12013723795) (lf 126458870685798) (lf 12013723795) (lf 12013723795)) (node (lf 1482931) (lf 136354877866086) (lf 1482931) (lf 1482931)) (node (lf 136354475983000) (lf 855785094202769428) (lf 136354475983000) (lf 136354475983000)) (lf 17249067249)) (node (node (lf 10671579283) (lf 17046929534) (lf 10671579283) (lf 10671579283)) (node (lf 12819194011) (lf 134700106776596) (lf 12819194011) (lf 12819194011)) (node (lf 61029808365639) (lf 828759099465662500) (lf 61029808365639) (lf 61029808365639)) (lf 3162411))) (node (node (node (lf 7158066364012550996100) (lf 3252619) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12282355879) (lf 1053962171652587572) (lf 12282355879) (lf 12282355879)) (node (lf 56630687948871) (lf 1103503968455868496) (lf 56630687948871) (lf 56630687948871)) (lf 110621361578709332567638062)) (node (node (lf 647215) (lf 12214951990) (lf 647215) (lf 647215)) (node (lf 7449468971) (lf 9150666030031676768320) (lf 7449468971) (lf 7449468971)) (node (lf 132506252353743) (lf 8191246156226359771144) (lf 132506252353743) (lf 132506252353743)) (lf 8121147447)) (node (node (lf 810731505810817156) (lf 8412535036313332006936) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1098979476296319140) (lf 128657894621290) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 123710025195679) (lf 882787994900365334) (lf 123710025195679) (lf 123710025195679)) (lf 3318163)) (node (node (lf 4228112411) (lf 1144050655263965304) (lf 4228112411) (lf 4228112411)) (node (lf 11732696719070564040734) (lf 1103489670912180246) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15503777959) (lf 909828290939273254) (lf 15503777959) (lf 15503777959)) (lf 3473717))) (node (node (node (lf 10000375941) (lf 3506559) (lf 10000375941) (lf 10000375941)) (node (lf 1515685) (lf 126456051843126) (lf 1515685) (lf 1515685)) (node (lf 44535120437257) (lf 7674512142180183867400) (lf 44535120437257) (lf 44535120437257)) (lf 9372026984762366017710)) (node (node (lf 7600842271574581133446) (lf 136348502523976) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 62125695688749) (lf 1144039658134208584) (lf 62125695688749) (lf 62125695688749)) (node (lf 14698569875) (lf 8191020978444014092300) (lf 14698569875) (lf 14698569875)) (lf 9372063017957162926262)) (node (node (lf 118209782161559) (lf 11544002604) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015777091735) (lf 9372026978707803340900) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101321425) (lf 8191237156723686408214) (lf 15101321425) (lf 15101321425)) (lf 3211535)) (node (node (lf 10625612834976808763408) (lf 1144008871808401452) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 140200551833759) (lf 1103473179177041956) (lf 140200551833759) (lf 140200551833759)) (node (lf 2040049) (lf 7674728336952530599984) (lf 2040049) (lf 2040049)) (lf 3227975))) (node (node (node (lf 40133852209157) (lf 1080947482513244184) (lf 40133852209157) (lf 40133852209157)) (node (lf 15772016811) (lf 1117012566570106934) (lf 15772016811) (lf 15772016811)) (node (lf 5033730061) (lf 999873890375434248) (lf 5033730061) (lf 5033730061)) (lf 16175194289)) (node (node (lf 14026940553) (lf 16643981323) (lf 14026940553) (lf 14026940553)) (node (lf 11879686289) (lf 16107913328) (lf 11879686289) (lf 11879686289)) (node (lf 14430036119) (lf 828744804740546580) (lf 14430036119) (lf 14430036119)) (lf 1720444884563640382)) (node (node (lf 10268893333) (lf 1035933477881299008) (lf 10268893333) (lf 10268893333)) (node (lf 101717107974297) (lf 1103489669972656136) (lf 101717107974297) (lf 101717107974297)) (node (lf 15504007331) (lf 891809487940616224) (lf 15504007331) (lf 15504007331)) (lf 3162395)) (node (node (lf 55528894275619) (lf 1053965469650599980) (lf 55528894275619) (lf 55528894275619)) (node (lf 4765294659) (lf 1103503965637296166) (lf 4765294659) (lf 4765294659)) (node (lf 131407411765419) (lf 936859785516154954) (lf 131407411765419) (lf 131407411765419)) (lf 3277151)))) (node (node (node (node (lf 1335429) (lf 3309935) (lf 1335429) (lf 1335429)) (node (lf 8412526040113556504708) (lf 117659824472116) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6778593349) (lf 1103490773510832196) (lf 6778593349) (lf 6778593349)) (lf 62129856897071)) (node (node (lf 95118293049477) (lf 1026915279751708683) (lf 95118293049477) (lf 95118293049477)) (node (lf 792728653582860428) (lf 131954281152576) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040730831) (lf 936849886690279432) (lf 16040730831) (lf 16040730831)) (lf 2023603)) (node (node (lf 7748434236364146507923) (lf 139653010145291) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388643) (lf 139653681234026) (lf 12282388643) (lf 12282388643)) (node (lf 122610245001371) (lf 999900282278887444) (lf 122610245001371) (lf 122610245001371)) (lf 17249018081)) (node (node (lf 86322065875085) (lf 125359359230052) (lf 86322065875085) (lf 86322065875085)) (node (lf 12752076954) (lf 134702523645972) (lf 12752076954) (lf 12752076954)) (node (lf 65427854647335) (lf 7305793448880598712356) (lf 65427854647335) (lf 65427854647335)) (lf 3391789))) (node (node (node (lf 2483101701) (lf 3449251) (lf 2483101701) (lf 2483101701)) (node (lf 11208532105) (lf 1144037462735044660) (lf 11208532105) (lf 11208532105)) (node (lf 98531217821735768226848774) (lf 7231754255613330292744) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 132507192090831)) (node (node (lf 1302673) (lf 1080963973643681803) (lf 1302673) (lf 1302673)) (node (lf 11879702699) (lf 15301640264) (lf 11879702699) (lf 11879702699)) (node (lf 131955422773392) (lf 5682263784414951669772) (lf 131955422773392) (lf 131955422773392)) (lf 7986798679)) (node (node (lf 30238247673875) (lf 1143997876692123672) (lf 30238247673875) (lf 30238247673875)) (node (lf 1098979476296204436) (lf 1035953273251348580) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 140202833862863) (lf 828753600967917590) (lf 140202833862863) (lf 140202833862863)) (lf 3514795)) (node (node (lf 6375858207) (lf 819749695013699628) (lf 6375858207) (lf 6375858207)) (node (lf 17114341567) (lf 1103512760656707606) (lf 17114341567) (lf 17114341567)) (node (lf 135805726941383) (lf 7305793449980110340134) (lf 135805726941383) (lf 135805726941383)) (lf 3522871))) (node (node (node (lf 13221666949) (lf 9060286475) (lf 13221666949) (lf 13221666949)) (node (lf 1450121) (lf 139650191573046) (lf 1450121) (lf 1450121)) (node (lf 1663051) (lf 828744803935240200) (lf 1663051) (lf 1663051)) (lf 9372022478413690945710)) (node (node (lf 3288473613) (lf 1835143) (lf 3288473613) (lf 3288473613)) (node (lf 62125695672337) (lf 1080992560946430024) (lf 62125695672337) (lf 62125695672337)) (node (lf 47834326425623) (lf 828752500785184780) (lf 47834326425623) (lf 47834326425623)) (lf 25233924214)) (node (node (lf 7896026202252887867526) (lf 98966516072500) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015642841239) (lf 9150666053121420951658) (lf 105015642841239) (lf 105015642841239)) (node (lf 140752589668560) (lf 8191291199919214952470) (lf 140752589668560) (lf 140752589668560)) (lf 3326223)) (node (node (lf 2885984291) (lf 125355869110316) (lf 2885984291) (lf 2885984291)) (node (lf 175926223028272) (lf 1103489671851704356) (lf 175926223028272) (lf 175926223028272)) (node (lf 1630363545429098570) (lf 882809992917844030) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3457353))) (node (node (node (lf 9740205138888510980100) (lf 98966515908619) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941055131685) (lf 9150620988537844842550) (lf 26941055131685) (lf 26941055131685)) (node (lf 663565) (lf 828753600028393480) (lf 663565) (lf 663565)) (lf 132507057660081)) (node (node (lf 1543675923) (lf 1080981567373705302) (lf 1543675923) (lf 1543675923)) (node (lf 132503030833297) (lf 15436873830) (lf 132503030833297) (lf 132503030833297)) (node (lf 135804653068487) (lf 882786895388737556) (lf 135804653068487) (lf 135804653068487)) (lf 141304358887647)) (node (node (lf 12416393365) (lf 126454307012680) (lf 12416393365) (lf 12416393365)) (node (lf 12416639129) (lf 1103503963624030216) (lf 12416639129) (lf 12416639129)) (node (lf 1876069) (lf 111063023042592) (lf 1876069) (lf 1876069)) (lf 3326235)) (node (node (lf 10773348923200854310916) (lf 9371981911925203976236) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5570617411) (lf 134702523875376) (lf 5570617411) (lf 5570617411)) (node (lf 1071986469458493610) (lf 7674737355146901635140) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3375461))))) (node (node (node (node (node (lf 548869) (lf 3359079) (lf 548869) (lf 548869)) (node (lf 125906229436579) (lf 981884786404933684) (lf 125906229436579) (lf 125906229436579)) (node (lf 14161584323) (lf 1103496269726875696) (lf 14161584323) (lf 14161584323)) (lf 15906726061)) (node (node (lf 106507) (lf 14631010315) (lf 106507) (lf 106507)) (node (lf 1351106279510458404) (lf 12885491776) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6376005711) (lf 828755799051681800) (lf 6376005711) (lf 6376005711)) (lf 974947)) (node (node (lf 3422740499) (lf 125358956118027) (lf 3422740499) (lf 3422740499)) (node (lf 8855301943827497320592) (lf 126459138850916) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 15101255833) (lf 828753600833699860) (lf 15101255833) (lf 15101255833)) (lf 140203773386943)) (node (node (lf 1270031589404983306) (lf 1786012) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 12416622745) (lf 1103473177566429196) (lf 12416622745) (lf 12416622745)) (node (lf 15906676963) (lf 936856480001851424) (lf 15906676963) (lf 15906676963)) (lf 3195173))) (node (node (node (lf 1597575) (lf 3457393) (lf 1597575) (lf 1597575)) (node (lf 10847144907794593103878) (lf 128654940913716) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125357547602052) (lf 1103492972668338246) (lf 125357547602052) (lf 125357547602052)) (lf 61030076833839)) (node (node (lf 253969) (lf 119858848161844) (lf 253969) (lf 253969)) (node (lf 1433647) (lf 1026940574693621824) (lf 1433647) (lf 1433647)) (node (lf 16040714439) (lf 7674701293364533772296) (lf 16040714439) (lf 16040714439)) (lf 2040053)) (node (node (lf 99516339626131) (lf 1144042956669141003) (lf 99516339626131) (lf 99516339626131)) (node (lf 169328347856932) (lf 1053962173934288982) (lf 169328347856932) (lf 169328347856932)) (node (lf 1826911) (lf 8191237155624174780436) (lf 1826911) (lf 1826911)) (lf 9482770504547611443392)) (node (node (lf 10537304204) (lf 1080989265364385892) (lf 10537304204) (lf 10537304204)) (node (lf 69823350956087) (lf 1103503964429336596) (lf 69823350956087) (lf 69823350956087)) (node (lf 15504007367) (lf 8191291207615796346916) (lf 15504007367) (lf 15504007367)) (lf 3211569))) (node (node (node (lf 2483200005) (lf 3219847) (lf 2483200005) (lf 2483200005)) (node (lf 12416508041) (lf 12214403126) (lf 12416508041) (lf 12416508041)) (node (lf 1035941177349128326) (lf 6051198663690790535176) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 140203773485287)) (node (node (lf 1695883) (lf 123158188318784) (lf 1695883) (lf 1695883)) (node (lf 12819226795) (lf 17046683720) (lf 12819226795) (lf 12819226795)) (node (lf 5839151171) (lf 6493920523659648335884) (lf 5839151171) (lf 5839151171)) (lf 16712130743)) (node (node (lf 84022336846697872777953286) (lf 8412679151501408124952) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11437260579116744491030) (lf 1080990369036763238) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 140202699612367) (lf 882806692101259286) (lf 140202699612367) (lf 140202699612367)) (lf 3227913)) (node (node (lf 14966579351) (lf 864785691287486508) (lf 14966579351) (lf 14966579351)) (node (lf 140200686117023) (lf 134701985955872) (lf 140200686117023) (lf 140200686117023)) (node (lf 16175128805) (lf 828759099868315690) (lf 16175128805) (lf 16175128805)) (lf 3408193))) (node (node (node (lf 319495) (lf 83571943997464) (lf 319495) (lf 319495)) (node (lf 90068884478223274941366282) (lf 9150548930943806783542) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1053955576127045770) (lf 7231817306008113594376) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 1657386792661942320)) (node (node (lf 3288604689) (lf 15301640203) (lf 3288604689) (lf 3288604689)) (node (lf 11879702701) (lf 126458199326806) (lf 11879702701) (lf 11879702701)) (node (lf 14967038163) (lf 855785093665898508) (lf 14967038163) (lf 14967038163)) (lf 2105589)) (node (node (lf 13745439023113) (lf 12215091254) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651925158) (lf 1103464381204840456) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7181492323) (lf 101166075904032) (lf 7181492323) (lf 7181492323)) (lf 3211543)) (node (node (lf 15235063971) (lf 139649520484396) (lf 15235063971) (lf 15235063971)) (node (lf 141300197744817) (lf 1103478676869480486) (lf 141300197744817) (lf 141300197744817)) (node (lf 131407546245347) (lf 936856486981271620) (lf 131407546245347) (lf 131407546245347)) (lf 3244369)))) (node (node (node (node (lf 286739) (lf 3359083) (lf 286739) (lf 286739)) (node (lf 12148056197) (lf 105565196386356) (lf 12148056197) (lf 12148056197)) (node (lf 15235342531) (lf 134703463465030) (lf 15235342531) (lf 15235342531)) (lf 1080994218402152620)) (node (node (lf 1155211) (lf 131951865233419) (lf 1155211) (lf 1155211)) (node (lf 97318390292621) (lf 1080969471201968192) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731147) (lf 7231916385199915925512) (lf 7449731147) (lf 7449731147)) (lf 1666396739890462770)) (node (node (lf 12013707411) (lf 131956025982987) (lf 12013707411) (lf 12013707411)) (node (lf 3557187603) (lf 139653278580836) (lf 3557187603) (lf 3557187603)) (node (lf 15034138776) (lf 828759098391920660) (lf 15034138776) (lf 15034138776)) (lf 1153061708313116862)) (node (node (lf 10537361555) (lf 15704752234) (lf 10537361555) (lf 10537361555)) (node (lf 9150449853405433594008) (lf 1103503963892465676) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 15369543845) (lf 936857579513495584) (lf 15369543845) (lf 15369543845)) (lf 3260711))) (node (node (node (lf 1335443) (lf 3424627) (lf 1335443) (lf 1335443)) (node (lf 11745419427) (lf 9150548929844295155764) (lf 11745419427) (lf 11745419427)) (node (lf 56629748359235) (lf 1103496271471706186) (lf 56629748359235) (lf 56629748359235)) (lf 69826438291503)) (node (node (lf 385031) (lf 1080962874132037643) (lf 385031) (lf 385031)) (node (lf 7449485359) (lf 8634103152771341254720) (lf 7449485359) (lf 7449485359)) (node (lf 7583965257) (lf 8191237149027105013768) (lf 7583965257) (lf 7583965257)) (lf 8523817079)) (node (node (lf 99516339626117) (lf 94568200896536) (lf 99516339626117) (lf 99516339626117)) (node (lf 101716973740181) (lf 9372062999808240975958) (lf 101716973740181) (lf 101716973740181)) (node (lf 123710025195735) (lf 8191291198819703324692) (lf 123710025195735) (lf 123710025195735)) (lf 3227907)) (node (node (lf 4228128799) (lf 1144042958682570858) (lf 4228128799) (lf 4228128799)) (node (lf 69823216672799) (lf 1103473178237517846) (lf 69823216672799) (lf 69823216672799)) (node (lf 16040911015) (lf 855785095410728998) (lf 16040911015) (lf 16040911015)) (lf 3375413))) (node (node (node (lf 10000343173) (lf 3408255) (lf 10000343173) (lf 10000343173)) (node (lf 11879620745) (lf 14631223350) (lf 11879620745) (lf 11879620745)) (node (lf 44535120453701) (lf 7010429355525432049672) (lf 44535120453701) (lf 44535120453701)) (lf 140203773485231)) (node (node (lf 1433759) (lf 1138760) (lf 1433759) (lf 1433759)) (node (lf 16040583343) (lf 139652607492168) (lf 16040583343) (lf 16040583343)) (node (lf 14430134467) (lf 7305577262904345001996) (lf 14430134467) (lf 14430134467)) (lf 16577781975)) (node (node (lf 100615582834835) (lf 9371972893730832941080) (lf 100615582834835) (lf 100615582834835)) (node (lf 11437512784544503480342) (lf 1117021365481701482) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9371954918371161129118) (lf 1071957876451164182) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3178765)) (node (node (lf 1297054836638023696) (lf 119858310742060) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 17114325167) (lf 134704133701664) (lf 17114325167) (lf 17114325167)) (node (lf 2040039) (lf 882806693846089776) (lf 2040039) (lf 2040039)) (lf 3547567))) (node (node (node (lf 1368199) (lf 123155503964184) (lf 1368199) (lf 1368199)) (node (lf 129204227498147) (lf 1035947773277290550) (lf 129204227498147) (lf 129204227498147)) (node (lf 663627) (lf 882780298318970888) (lf 663627) (lf 663627)) (lf 132507192107185)) (node (node (lf 11879456909) (lf 15704342539) (lf 11879456909) (lf 11879456909)) (node (lf 16174686383) (lf 15302606948) (lf 16174686383) (lf 16174686383)) (node (lf 16577716439) (lf 936849886958714892) (lf 16577716439) (lf 16577716439)) (lf 2089087)) (node (node (lf 1261025489527668744) (lf 105563585839168) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 9076653868811560468630) (lf 1103478674856214536) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15369789603) (lf 936839987327189024) (lf 15369789603) (lf 15369789603)) (lf 3326231)) (node (node (lf 8338730055520019054755) (lf 1035947772606201900) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 140750441922736) (lf 1103490771497566246) (lf 140750441922736) (lf 140750441922736)) (node (lf 130307900137643) (lf 936857586492899398) (lf 130307900137643) (lf 130307900137643)) (lf 3408215)))) (node (node (node (node (lf 1106053) (lf 3539307) (lf 1106053) (lf 1106053)) (node (lf 125906229502117) (lf 123157382496308) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 134706147819630) (lf 1613893) (lf 1613893)) (lf 62129856929871)) (node (node (lf 1155085) (lf 11543085067) (lf 1155085) (lf 1155085)) (node (lf 130304007577765) (lf 125357211287616) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027448523) (lf 882806691161735176) (lf 14027448523) (lf 14027448523)) (lf 2007219)) (node (node (lf 14161207443) (lf 128657893703691) (lf 14161207443) (lf 14161207443)) (node (lf 12148170915) (lf 139653412798566) (lf 12148170915) (lf 12148170915)) (node (lf 16644833432) (lf 882806691967041556) (lf 16644833432) (lf 16644833432)) (lf 17249067233)) (node (node (lf 14698143899) (lf 125358956576868) (lf 14698143899) (lf 14698143899)) (node (lf 12013887643) (lf 1103472078591655956) (lf 12013887643) (lf 12013887643)) (node (lf 61029808365607) (lf 882806693040783396) (lf 61029808365607) (lf 61029808365607)) (lf 3195179))) (node (node (node (lf 1089541) (lf 3375481) (lf 1089541) (lf 1089541)) (node (lf 15503646887) (lf 1080983769416859700) (lf 15503646887) (lf 15503646887)) (node (lf 98530627489893313900199942) (lf 1103512765488545886) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 110621361578709332299202606)) (node (node (lf 81605370723245044590002182) (lf 963870384875814966) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243495) (lf 14362001480) (lf 4228243495) (lf 4228243495)) (node (lf 132506252353681) (lf 8781541966586139164680) (lf 132506252353681) (lf 132506252353681)) (lf 8523800679)) (node (node (lf 810733704834072708) (lf 105563317338136) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1098979476296319124) (lf 131956429504624) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 123710025162959) (lf 891795194289324054) (lf 123710025162959) (lf 123710025162959)) (lf 3350935)) (node (node (lf 6375596059) (lf 810742495758942252) (lf 6375596059) (lf 6375596059)) (node (lf 12953575607) (lf 1103490770423824406) (lf 12953575607) (lf 12953575607)) (node (lf 131407143526599) (lf 936849888703545382) (lf 131407143526599) (lf 131407143526599)) (lf 3522869))) (node (node (node (lf 11074117765) (lf 3539327) (lf 11074117765) (lf 11074117765)) (node (lf 1351817) (lf 128655075131446) (lf 1351817) (lf 1351817)) (node (lf 1477224663142154308) (lf 8191020976244990836744) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 8855513644349823500462)) (node (node (lf 1187857) (lf 139647037456456) (lf 1187857) (lf 1187857)) (node (lf 62126769446959) (lf 1053968763756265544) (lf 62126769446959) (lf 62126769446959)) (node (lf 981902380672499858) (lf 8781316788803793485836) (lf 981902380672499858) (lf 981902380672499858)) (lf 2039929)) (node (node (lf 118209782145171) (lf 119858311430188) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802505339063) (lf 9150639029324633423974) (lf 135802505339063) (lf 135802505339063)) (node (lf 17248821471) (lf 8781532967083465801750) (lf 17248821471) (lf 17248821471)) (lf 3244303)) (node (node (lf 1297071879269580816) (lf 117659287601196) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 9371810785588483047582) (lf 1103478676735262756) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 136355549855972) (lf 8191237171017337569328) (lf 136355549855972) (lf 136355549855972)) (lf 3260743))) (node (node (node (lf 40133852274697) (lf 1116976279532273688) (lf 40133852274697) (lf 40133852274697)) (node (lf 15771984035) (lf 1053965470321688630) (lf 15771984035) (lf 15771984035)) (node (lf 614413) (lf 828752500516749320) (lf 614413) (lf 614413)) (lf 132507191877809)) (node (node (lf 14027202705) (lf 17046757502) (lf 14027202705) (lf 14027202705)) (node (lf 16174686381) (lf 16644784248) (lf 16174686381) (lf 16174686381)) (node (lf 16577650839) (lf 7231799298206673846292) (lf 16577650839) (lf 16577650839)) (lf 1720444884563509310)) (node (node (lf 10268893321) (lf 1144019868938387520) (lf 10268893321) (lf 10268893321)) (node (lf 12953526455) (lf 1103490769484300296) (lf 12953526455) (lf 12953526455)) (node (lf 15772442819) (lf 104465953177632) (lf 15772442819) (lf 15772442819)) (lf 3195163)) (node (node (lf 29140078338053) (lf 1144037462198173740) (lf 29140078338053) (lf 29140078338053)) (node (lf 5033730115) (lf 1103512761730449446) (lf 5033730115) (lf 5033730115)) (node (lf 129207851638955) (lf 1071971072872398928) (lf 129207851638955) (lf 129207851638955)) (lf 3318163)))) (node (node (node (node (lf 1597573) (lf 3342703) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 14631206964) (lf 1368103) (lf 1368103)) (node (lf 6778560517) (lf 1103492972534120516) (lf 6778560517) (lf 6778560517)) (lf 69826572574799)) (node (node (lf 6346382602072256233604) (lf 1053936877918584843) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1062946280693907620) (lf 136352327729216) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 13893198023) (lf 999900281473581064) (lf 13893198023) (lf 13893198023)) (lf 1859795)) (node (node (lf 1220629) (lf 1053967664244621323) (lf 1220629) (lf 1220629)) (node (lf 12282388627) (lf 136355548954736) (lf 12282388627) (lf 12282388627)) (node (lf 122060489244874) (lf 1071957876316946452) (lf 122060489244874) (lf 122060489244874)) (lf 17249018049)) (node (node (lf 86321998758028) (lf 126458870857830) (lf 86321998758028) (lf 86321998758028)) (node (lf 11946770586) (lf 1103486372243030036) (lf 11946770586) (lf 11946770586)) (node (lf 13208400242012121219142) (lf 7674728330355460833316) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3440941))) (node (node (node (lf 4630585349) (lf 3473785) (lf 4630585349) (lf 4630585349)) (node (lf 1368229) (lf 9371972909123995729972) (lf 1368229) (lf 1368229)) (node (lf 98531217821735768159698950) (lf 7305541231908302716936) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 132507192090799)) (node (node (lf 1433745) (lf 105557948629003) (lf 1433745) (lf 1433745)) (node (lf 11879702695) (lf 15435874376) (lf 11879702695) (lf 11879702695)) (node (lf 1080987069898670224) (lf 666609712812425228) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 7986798647)) (node (node (lf 47830433718291) (lf 125354526933016) (lf 47830433718291) (lf 47830433718291)) (node (lf 1499191) (lf 1053967671760863332) (lf 1499191) (lf 1499191)) (node (lf 140202833862815) (lf 7674593214670058078230) (lf 140202833862815) (lf 140202833862815)) (lf 3547567)) (node (node (lf 10671579287) (lf 100067101294636) (lf 10671579287) (lf 10671579287)) (node (lf 106115691372719) (lf 1103473178505953306) (lf 106115691372719) (lf 106115691372719)) (node (lf 135805726941351) (lf 7674728331454972461094) (lf 135805726941351) (lf 135805726941351)) (lf 3244351))) (node (node (node (lf 13221798021) (lf 1105931) (lf 13221798021) (lf 13221798021)) (node (lf 1515657) (lf 981902378725457974) (lf 1515657) (lf 1515657)) (node (lf 12175328513094792527882) (lf 7231799291609604079624) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 1974385)) (node (node (lf 5435957261) (lf 1835019) (lf 5435957261) (lf 5435957261)) (node (lf 62126769446929) (lf 1144042956669141064) (lf 62126769446929) (lf 62126769446929)) (node (lf 52232641372183) (lf 8781388846397831544844) (lf 52232641372183) (lf 52232641372183)) (lf 3080313)) (node (node (lf 7896026205551489900678) (lf 12080873524) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 105015642742935) (lf 9372063010803357253738) (lf 105015642742935) (lf 105015642742935)) (node (lf 1859683) (lf 828753601236353050) (lf 1859683) (lf 1859683)) (lf 3195157)) (node (node (lf 6644080675) (lf 126455380754476) (lf 6644080675) (lf 6644080675)) (node (lf 175926223028256) (lf 1103490771363348516) (lf 175926223028256) (lf 175926223028256)) (node (lf 1630363545429098538) (lf 891817192172601406) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3490121))) (node (node (node (lf 9740205143287027277830) (lf 100066027552779) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 26941055131661) (lf 9371981917422762115126) (lf 26941055131661) (lf 26941055131661)) (node (lf 565261) (lf 7010510420318724866056) (lf 565261) (lf 565261)) (lf 17248952529)) (node (node (lf 1812111379) (lf 1117010364392734806) (lf 1812111379) (lf 1812111379)) (node (lf 12953460881) (lf 15705309290) (lf 12953460881) (lf 12953460881)) (node (lf 122609976533143) (lf 891794094777696276) (lf 122609976533143) (lf 122609976533143)) (lf 141304358887615)) (node (node (lf 12416393353) (lf 128653330301000) (lf 12416393353) (lf 12416393353)) (node (lf 16711622839) (lf 1103512759717183496) (lf 16711622839) (lf 16711622839)) (node (lf 195719848542276) (lf 114361557975072) (lf 195719848542276) (lf 195719848542276)) (lf 3178785)) (node (node (lf 11611185315) (lf 9150666019036560490540) (lf 11611185315) (lf 11611185315)) (node (lf 6644359235) (lf 1103486374122078256) (lf 6644359235) (lf 6644359235)) (node (lf 1062978719843958954) (lf 8191291225207982391364) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3391845))))))
set_option maxRecDepth 524288 in
private def p32350 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23c05243398d560ce219dc6ab0675119e04a8466847301bc11c4279812609e2223c071088d0566036815882bf01b40af416180da05820aec06d02b9056e036815a8b231aa42c843378d560cda19ec6ab06790cd635583349c170244705419b8122066a224c0710891112e038844a888b01c4222417382e63b42717c6ab1c5d38b62058e2c9c0701bc7014f378e2e1bb279ac2cf1d8d3b3e7678078830b022407f81849e6715dc01a4f3185163cbe3da87a190521e8275bc05501413a860718eb68f2f3a843cb4f2d809a03b40504f2b8b1e1092754c08f1d511136038844c9e53153c2a88f27899a1492739c63b0e2a1c3a3e1c7f70f851e3615b8067036a0ec43c68e729e4b0ed43c6c78d106a1efa3f1c7c50fc51dd642287748f23021c06e828300860262399c0150e661e42791c0fd02ca051a790c09103863c5a041c06b010538660298e189e3f0b2432e475985060374738422780ce089a05bc759016d3c7613d8f1b809a03b47494f1981ee126406a4f1781ee3c5624d80d49e270bb406a42ef85de03523b1c81b0ec53c461ed81cc9e1f03c40d34f0d81163aea785c7d10e851cd6031808d0e6a3bc2784c5cd09793c1e3bb87d29e0b0df41b34eef80de3bba781c65f09793ba61fd8ee89d333a6405b4f01856239ca74dc0f71d353bfe3e987e1908e1f8274dc093057a03523a9c063016e1d4c422874300fa001477142fd85fa03523eac0b71d3605223abc0b70ea61d5c42288350e861f5403d8007086d3bee05b87530eae211441a87430faa3bec21b446b812a11aa77ec06f057e035277dc00700f911a604a84a108d13be61ed896e9def0d0c7404ef586863aea778c48300c60fec7784ef380c63bc622984389ddf16d4225475d8eba02da776c0b70ea621143a1807c9dd7018c0b481489dd3176c22f4ee78ea602da772c30107dd3b8e73a8226905b2124416868e9dc3100c2114edb80c63b6a3d4c7470f513b7e070807f80c601fa76ec17d03413b6e01e80789db305a407082ab1d013b5e0318e8e9d4b0f6c1724e8180c63a943fb8791044a003c0028e809d4b018c3a5876d1d493a6674c822a8f83206c3e04ed58ed21de2742c015016e3a14396479b8fee1e6a769c06d038e13c40ad4ed182163b0a3edc7c50fb51d563aa80b69d0f02dc74381849c4702dc2598e230ea53b3e75e81cc84cb022c1324ecd90761f22399c7f70e6520ee41e883a8eb71d6c05b48558fe21fec42a432982ca0ca2765c5cd0cb9397672e83269d93158470b484b909a212c7304ec7893a0352762c4a90a9d027e076809e9d8701b40e2835502b11e5642287949d8307842cd822c9d7f20d43c64ebd8f061d1e41a87469d6f019c75b4ebb80ca02dc74d814c9d73397436d4eb7807601e23a8c8470ea139be73782e28147023c0514eb59c1a1ff2755c08b00ce078475582670f163ace42387969d333a643c64e95811e015c051c0f101451e260338eaa8e6f0254234409f811e013404f47358fb602dc39b875c8e571e243c8872b0e6a1d0c3ec8e949d631d5c05b4e959d2a01f2757c8350fa93ab63c887f70fb13aae0f082269d5309ec0514ea787f6137c21f4ea580f2000c0a34ea381320b843a88ea1908e1e9a74fc095092e035274ece9b016d3a5e74b80b68ed320d43b44e9b8ed23a6641a87569d2f1d6471981468f5b1cd43d64e95800e10e2749c08f01451d9642287649d23019401e80e102d23a3e03c8e6d816e39b43a1477b90361dea746ce3905c1028604780a09cfb39f43c44e8b8366051a744c8450f111dde42387768fa321143e84e878eee3a1642387549d071dfc0e7476b8ed6206c3c74e81828e01e473fc7651cfb21143a1475f908e1d7a73dc7350f2139e642788119092204273bc0e9039939d63c880b70e6a1d6a739c1e1044939c61708e6f816e1e94736c8450ea5209e42986650e771cec4134e6b93aa39a625786629ccf084471d4e65894a154a708c6af1c211ef638a86410e151cfe39f87bc8e831d044254e638d621b62730c6af0ded397e36e83291cbb20e43d8c8490f6139663558e588e7320ec39c87c907b91d063a088370db9396e16883dc9cb30c4c19b4e578d5e1b7272ac1e50069394e35d86f68f7321343dc4e5186160ca2727c145069520be417868e8ee71b0c385473d8e7a1dca726c7390f760d2a3f6c84d0fd91ece1cd839d064209e2182c83d0f650bc618282f101a9392e01780310af539260f682c904f1391e16f81cb07c13916162827889871bcc331884b109a208225cc4b90182130a721c6bb074e0d22720c01b0062108a71fc39b073e024c0f182c704f138f61de839a9c3f102c70f4e3b8d560e0419a4e398f1221143d24e378e321bb271ac7d71c67206c3b54e31888e169c2d886a49c5f0c5419a41e7818e033401a41e583ca079c3524e2d80e2127c2224e2b89520352714c11109ad1fce42287f29c4f042c0984e2589361302711c8450fc93886161865a9c3f025424f84648ab31564376421b812a101410d4e1d8932386e0388403088d386603580f50105086e24b8464840f086c10380349c2f1b6c2c08e1590721ffe42487fe9c271a8c34d81bf03820da2708c6db0dea383e41b8e0d909a212a705c11b0335382635a86dc9c0f1b7434483269c0b0b6c3344e0383d20b1411c428785b60a1a700c43308ad) (ReplayFast.packedGroup 6 0x1a940f6839ea0eb022c154875a9dff122c1fd843f1dfe117a839c48f07f6166c21f50718b3610f2837c1050fa941b609c846aa0d7023424687faa0d30adc0de8eb0a0cf04b419e506580aa0a3e077828f1d25418e2ec8278a0c31adc37a505f894e112a82ec681093212f282dc83b1c0d014602880829097212c41b50598ac6385a82bc58520ab385436d5053899a3fea2c1c5630b05414682180d501220e7a827c47108da3332826c66520971cec41f4fe79fce38227dccfb9086d0d3e2328600868f0d1c344834e9a1b0aac1578d0ca09309f4132504780b604d2822c1b3020a061a821c093058e0352820c0fd020a32f23eac0650fa940fe0d981871daa052281ec05f006940ee38b8708a07315cc81bc6d10d4940d606080bf0e0e19623cbc2a905c21e5c13242678552077413e8266a06706fc0898160a06313b4817c4a50895404624f90109d3b06b474e814aa05b177c815c3a304c60e62814c3931f010a6614c80ef1d25409e1db831b073140962548e20a04715842c05021900e1ff23f5c7eb0cc9407e17983f0a03b04ac19b501b84120cd280cc71f0dd904e62668520826704e400d8132a02f185437a5015858e0f5a809c6030dd9404620584468e3715fc400881288571c6c37644218842007c215500f80b240362028422a0171edc1935009862a0e7a803c08701160a22802c7210dd9400e18583a706954006369815506d13ffe138839e8bc318542f04ffd8ad617e27fdc1930a413fe6391830107e13fde41c86dc9feb1c8c3764ff38ade15b401a4ff18d36147a17ec08d01161782175c2eb05f93fbe322864301aa3fb625b855c9fd7191406a4fe98dba3f9e76683de85130b6c1444fe5859e195a7f1c21106693f8613885fa9fbf09c41cc4fdd83c609e27edc08d01163f427ecc83b10253f5e17983ea9fab1c141cd4fd3893612dc06a4fd18ac6178a7e7c0670fb23abc73d8fcd9d62002c1134fcb811a123c3fd4fc9880611127e3c0f11f8b01640504fc388723f06785807c9f7f15c42fc4fbd855a0f6c3ad87c307613eee01f845108723ee6785807a9f6f133428f4fb58a36382a7d9c0c1017e3d142b886589ec702647b181ce9f6306e41a181469f5f1334297851e9f5b13c40b04f5f8c0a3d7a7d5c0591d253e9e27a815d1f4e3d62799c5791e653ea62db85bd0d493e9e1a8835b081b103c20686a49f4b1f6c21b4fa381160acc7434e7d9cfa089a7d0c40908453e7e24c84469f3b0a647494f9b84ba326a7ccc6430e113e5e0bc8ed29f2b13d40ae4f9383b63b6c73e82249f230c4c19a4f8f890e1fea7c6c4f51eb13e2e03681c501a93e2602a8e929f0f1b2c38b85390e193e1602f8f2a9f07197c3194e838eca3a0a7c0cf7907ad1a0e73d8eee8cfb1a0c33e86ec9eff036401c80789efb0ad47584f7b8dca145a7bcc31b073d3dde30582a29eeb0eec06a4f738582072478b4f71839238aa7b7c65b0cb23db62b885fe9ed70fd421b4f698c7a03527b3c10b02c11fae39d87ea9e6b07140368f349ecb056c01884449ec71d443c04f5b89523d6a7b0c36306ba1a92715c2cf1c553d7e2b585fe9d7b3af40e74f5d8b1e3b8a7adc7071e893b8602e8ee09eb312642224f57864e1ec43e383dc9eab052471980149ea7126425d4f518cfe19e43764f4f8a4a154a7a6c29b0dd93d2e1f286ec9e9313b42224f478ff63a0a7a2c2cf0cb53d0e093820100693d06278815e8ec704843b180149e7f100c2264f3d83ca087279dc4a71c353ce635586a7071d3c8e303829e9e330714779c10b02b11fc638382cf07ad1a3e3f8868e9dd70014774c74700f13b9e0d5803b1d9d3b8e20184269db303c425e4ec18c0e0a82755ce7f00f13a9e3e683de8813102420386a49d4b06dc3fd46ff859e1bfc1eb4ea38e2e1b2c29c87089c631ee43d7404381ba010c1418e309d3313d42254e8b82d23a2a1b6c4f508890d961b2869d06d93a461158ead087138c60438ea28eb3021c3ac484d80ce3b8a424c0671d31211e0388e308e6b122c39a472b80d21caa422c1ad1d2120f61568ea4906b0234774483380d23b02418c48d1d4d20be0d68f22905701c478c4829835a3baa40fc1ad1db120762428ef290370ac4755407d80c601f203cc06300f101ee031807a844b019c11242678116099a0c3c089030d10ee034843a887301a421c4099810e026221bc069086d10fe034843e887b01a421e422980ce08a2116c067045908ae033822a829b01940a6414980ca05220a5c0650295051e032814684d3022c134445f811a117a40cc83d105d202e41e880a8f7720f43dd4801907a20023cec8490f391cbe41a872e8ec320d43b047fb908a3b9a394c8450e511f3e42288188f9b1f3c3e647b78f9e1eda3d1c7cf0f451fc63fd87f08fbf1fec3ef481590522052406c82910191f7641487dc900720a44014731909a1cc2407c84d101d201e42688068f8b1f1440f47f98f8a1fe23f4c7c50fd11fde3fb881c8997206c26547f590361fd23c2c81b0f091cb6423872c8f0f211c3c3468f90661a3a3f5c8310d1d1cc6415868e89971fac26540158e620052397c72f00291cb639680148e531ca400a4ecf81c2018c7674f0180c606ac071816b00763b3a777c0671e013a2e08280651d1506160d581849da312647774e4981263922722c0931c89119604a8464814b)) (q (ReplayFast.packedGroup 6 0x231c2118d88918f22a4038806d0046005c07088c71be2356c0be81ad026a0ccc45c8da4918f22a42298915118d246612d8dd6922b033405d83fd18461672463c0e100da37fc6ae81ad1e56369c45ccebd1db522a60138017084601c403688a908a645246a848a99152354c0b48d86915315546aa81691b11218e6f385551bd1210621284af0ba224620b7c16f00e2210469583fd225d2106038816f1a5a1cf62aa88dc87ff155425d416f82de114c1ff91131a5e114c0368cf91a361cf443781691a011cf6682838b04b6342c68943ff82de11448ad845307fe15546928557225116767a884bc87ff349c1fec027002e108a0fbce7f105105be8a5816f0a0a44020b7c06b18ae452c0b7850710c6058c26c806f189201b46208b65189a0184013801707fe07dc62a912f090a109c27384ef188a162435281ad01d23a748378c4f0726310a0fbc16309b201ac6868c4482df13640358b6509ce13bc8af806b00de31240368c41189a0324030886310de246c8898c55090a0ffc8b2916722c21d6c62c87ad1cf60ff42ce842f0db2210439e816f04b6312c12a8c4703ee076c463822507b60cfc3f88c4e83ef218c03083d906ee0e0417088b9115207cc0fb813c87fb218c1fe8914a2cf01ac0748c44a2cb01b40358c41035a31121fec06b189a0ffc0378c4900da31045b2806122c20ff462c83092111458e28e90e487ff01ac0378c490556096c62543fd9d623abc21f801107fe0ff475d83450e6145862cd82b91d623abc21f801107fe0ff475d834506821cc636c8731106d452e0358c5716ca452c8afc5550aae31548979129a2521bb2686c06d00d631040d680cd017613040378c4900e2314c0308681213e312c62c8d0d01ce124c2cd915d087e003400887d4a2bb1f5c7578e331d6200240a447df8046005c83f81348b331f7c4204107855601843aa875b21f61cb473d859d0b32041c08482250e6204f441b86d910ed44263f0878a9a630adc77b4d218f620cb2682c2551a09342e0378d0b0556038c0ed806d19f203246809109035a207c76d8ef7067e1d0c6908e890fe2089c2cd8d30a2b7009c00b86a9084e2e828acccbf035a32ea8abc0391d1d45566a3915382d235e28a8cdef229f11446f34f2b804e005c79550fda1fa003421f514d9b9609fc6e8514ba202143228ad1010a2945260b48d8499ff01c40368d3702ce33fa8a3c3930d49451635786f29d3b0d0c15b8e9ca28701bc038806b19060ae415b8cb70e0e32928a0c5d704b609542c98c8f18f244fe0ed90faa27b009c00b8609084944ee0668027226144e60d9906ea26f1ec419351358ac215fa2c2c1f90b0944c63018466a2070ae41558ca10cea3232880d1010dca232c038806b004e005c8988c99220644b2898c06b004e005c229844f226144ce8968c989f87004c0028fc2a263440c64b512f80e244bc22984551a4544be038806b18a6113c628511d80da01ac88e413d828204f4742512d88a611546f1512b8e861f4421b5129804e005c2c58426a24f183471b51258c1a1bb2891cedb0e86088c3fd4f5786163d5a7ddc3f51f751ed63da857ea243402c81144c38d6e186c261511da2324474626806d00d6447e0b28c5ca23b01b488c911b80d631b288cd11902d205ac67a511999f6059c6995117845a1dac0a6511582d23602889c0cd222302ec25d510f9ea21302886c3dd0f9a215a885c193034144063729100a21305a40b58cf8a20f0ef41f7487380de01b41e6831b06dd219e4398867086621b2882c06f00da0c4c1b55101819a02ec01380170baa130488091038ba6109a880c06b193a01c46f78de708a2232a84fc0cd0176427a87fc7490fae114c21b800700f543f61558fcea1f70aac426472b8e56089a87cc69f0d4607ba87bc31b073543d60df90f389ea05dc0ad50f183b643be15c8226a1db01340768082a1d7079c22350e9894e111a7ccc7151f31439e06080bf0e0e1972872c40508c9438e366870a99170abc06e8eb098d7022c0448c8b072a31aa870c1b3020a053286fc06503761d6a86ec4cf21b7104c35250d98a3a387a86bc2b1045910a602e8428a1ab06e40a650d18b3602342ed81e1109a089c40d879305ba1f14319508fa11e18ca4b5d0d11f0e1ad41e6853912d6414c57a50d3894617c42098466a1a31acc57450cf86ee0fb2866c80f0f5d432e0ad836ea19320e43ff857ea18f1904862c6c90e11430e36986a4a1831c9437650bf8ac615fa85ec1550da642e285dc3751cb1422e36683c3211542e6266851f2022140a85bc41d0afd3e260d18f8903411c6e2b1871b0bb942d630985670bb942ce1d383de9edb02540498f6ca1630fac857c2d10cc942b66f58ca108a237ca855cc7d1b6211446d950a990022092853c5630b02402e8058804a14b082419e4e7d9cfa01f23dec6c90f79428e1d1870a99c70a0c67150a1812a0244291509f8ce6130284ecd4918ba114c6a5509b9c1a1bd284cc6090dd9425e2ff86010c06196a84ac6110de9424e2c087b590061ed2848c48f0c6e423e3fb875aa11b025404885330a45393e3608e4ea1171c6438650898b4a1a92843c73b0cc542162b18580a10708241514e4d9c9a2142840c34b0e7e210a793c09501223c9a718ce31069541fe35586eca0fb023c83dc0910345206640c8850a0f307ac0f686a4a0ef) (ReplayFast.packedGroup 6 0xaac46e8ca5189e0cfc1b98225188e1e2c3bb819d208a31a245cc55b019a02ec45c84bc8dc704f429383fd00ee1b8c374855d00d6240447f8c50920305f409e85270dc61ba4682855c91ff033405d84bd0c120d12371c13d07fa01dc62286ed0ab6231426f86e2918b01b40358c5f10c3113c63146e3827a149c4308cb707fa01dc62280c90dda156c47e802302fa005c09a83330b221c84371849103620d140358cad04b6175c07488c5191e164c87e48c5889e03a48a0486180ee311406486ed0e421c5c39286e3120223fc46286af0dba20fc39d886091fb01ac8978c5490c323f4430813d092206c403b80611a0205f4257886d0cc6072c8b04c4580d6008c00b86ab16ca05f409a48738ce6196a432c0cd01761ba4375859d0ab91f7e06680bb00da01ac5b38c5f089e167463140c980ee0ff4038806f00d6320c640844f190a01ac0378b6d02dd01de06680bb00e201bc03b886508aa03246e28bef0b39032603b807110e60324622855b0fbe303c3764c478046005c09b47df8ab601c43ef8ba30dd91f7e0be87de988b033488880c990ca115403b813d0a4e01c40368def1a5635640be81bb0dca096c6ed80c90a2d21e61a1881e81930aac071806d00e2356406580c91b1e15740b4881f0e4a1c5c77b833f07ae37ea43bc1691d7a01e2439c86508aa01dc43b887300e23114695487790ca11541fe80cd017601c4463915090eb1d0c03c48738dca05f409e80cd0176231c374852710df157428b486580ee0ff409e80711bc6348c439886f1b0a01c46f186e51bfa348c0be806d1aa2149c0b488770aba1c9438b872104b6219443c88751ba619841ed8e1090df01c40be806d1aa224540b4886e90e70ff403b807100da35446c281690956378c691817d08ae1b943ee887710cf20fc36f467f84b63752083c5290ff21dba03bc45308a20ff409e80cd017601b46238cf700ee21b443384df1e12354a03bc13d07fa1144229867f19ee21cc06680bb00da01dc2ce8d5280ef01dc6238c4b0dca114c228813d09220ff403781bb09be05a443088ff04aa096c67e8dbf1b3e37540ed810699fb033405d806f00c212f43398d6b22c2362a625c45107fa01b46a39153189533de09e83fd08a2114c33f816302fa312a33fc06d19ee137c33f4c4b988e114c22883fd027a033405d807100de01b48a88d471b6212f462586811b9d311e229845107fa04f406680bb00e2136433f8c4702fa141c25d91508cff124406680bb00de01b4030915b1a4a33dc68484bd0cfe06ec34088b919fa34446668169010e3122623cd0508a611441fe806d1aa6379c0118017026a0ccc6c38169188d041e083842f21f53416439816e9a03033405d806b097a23f42578c54820f0aac071806118923ac40b180751d5e041c21f800f04423aea67cc1db044932e630d859e996f01c40368cb58d3e1a642814c598c360e9c8304c578d3a140a627c0cb01921c9438b83d69897124403081bb09be2184624c0e305561fec3ea8743000601e261ecc2908aa307247dc1e1109923de158878891e7033405d913d097923960dc8ef691bb0aac0d6806106860f6c112885b1ce9212e4258e569173005c05188b78c161bb2454c6b50cf73ae47284459804e005c3548426827b2374454813d0aaa01ac5be816f819a02ec2ce413d915201ac09e816f1972113c1fe8cae82df05bc46e88a9027a155c22c844f0cf605f4227806b11630ff464b467b80d6009c00b88b10cf6108c64b48b180de01ac01380170846320233dc06d00d61f7c1fe8c5f18de06b407486e5090a01ac4588c8901160ac445b88b9228219ac89d867b196232ac8688c8e9173033405d806b004e005c3068e9308ce30f42388caa916f180c30291409163032c0358025116209e430186050bde45040468caa9163183430582932282021c61e48738046005c355813488b323740b788a900d6116464e4587832643da22cc06b0dca05f45bd85570046005c09a85130dda0cbc27784e707fa1a946568587068b1074472413d915201c40358cb3027a22a4035807119321b940b7817d06831364289413d915201ac0388c990dca23cc45c88a900d601c464c86e511ba32d463880e902de05f40378c8300da318406680c900c221cc19f834506820d0c36c8ca5107220fc41b87dd1c1a116473088b10aa6218443691430e0e1c1465b8489116e20b41fc88f7066631ec02581db027923de1de838e916f01c4037855f0b2e171447d48b18a7223da439c06b00e232640be80cb0192008c00b88b1194a21cc09a837307020f5a439c5390e0a21cc45b48b180d601c464c83a3116214e445b86cd10e522c60be80cd019201bc0368023002e154c2778135065e0dbc45848b980d622a4038816f193205f446e8cb50dca14bc28948a991ba05bc45c88a8988b033405d88c78cf212f245cc45108aa105c06680bb00e222e42aa8c2b0b3922e6038806d0046005c8a88d5902fa04d46c7833301c205a40d688b91b4522a646e816f00e2231c2aa88a902fa0ff462248a991ba05bc463855500e2009c00b88a9084631168968de6915305bc46e88c70aaa310c45480e100e201b40118017026a0ccc1fe8c4708a635446228d9c988f03840368d531b3e31160d688b8988701c4013801708462452620cd7f08a635ea48acd8508a6361a463c027002e))) (q (q (ReplayFast.packedGroup 6 0xe542904ca58b361caa651c1930a4531ee0c98c758a421a8c1cf4c73817e030413c803308cd31be25482c901a931ae25284ed1f9131a634e839898cf0b441f74c6383f20a2a62acc55113a181444f4c558c1a181c48f4c5386360d9a628c3bd0e15313e1e190e28eaf1d5c000800d1f71312e3fd800d086d311e7ec86dc84533f0c1144c4382d234c261fd04b0dbd2b6e351836a95af39fc03d4919862a0e6a47fc4a3059217d432b472b9f861caa479c4a903921c1c2a748e583c2435a46ec5430271231e38b870c918b016c09b48b18d7a1acc35c8b5a90e721b456d861315bd21b630d861515ad21ae1cf828d1c7d219627c8e6490bf01ac0768e2a90b705dc876485983b60adc11248418aea00d2218c6af08611f7e2018f588f0f1c8c342475f8b5a43a2371c5f520d907a60f48e448cab128428e854e8ca7044c761455b8e4222da22cc1c507ad0ff632980d30ca907f6138829e819b1c641f640cb9daa061a064c053010502ee358856121921b6a03bc59b21dd0186036806b00c203241fe807718b601b406680bb08a612ec69c407787fa018406580c900ee11640b580e108a600ec03680cd017601bc013801709761b8c69f84250afa163c12d8d3b1a86076c76d87450ea21e1c3af81fd1d52336222cc06b00c201b41fe80c908b21b8c6318027002e210222cc06b00da2d9c06680bb221d0ff603080c907fa1f7c22884590ab6033405d88c70dd91166036845917691f7e1fe806d00d601840648b67120223cc3ef43fd819201841fe86e380da231422884531aa5018603b806102ce1b8a030c06100ee032c03586e302ca3dec42c855b0aaa31d45b4886490b301dc1fe86e302ca23723a0c6950d22140a371c06110d51456290846a88631d0437943ff8f160892030c3fd00c105be28e819a80c30ffc03b80c9019a02ec371806102de12ea1a2c5030a1905be0b1885f02de03f42aa8431068a1aa447f8900886306b4037806b1902323c65782ab01ce137c24887d482df01ac5b4816e827b06b407387d480c303241ff806b0dc604f4065807710b2145415588dd01ce23740b1838b035a03f4030885b0862075242cc06b07fe1b8c064813d11ba0f6c28a82ab01ce06b40b1807710b2113c65181cf035a03f403580610862022c0448c89072a319a42cc8dd07b6145415580e7035a058c07e806b00c2329c42c806b18d5216621881ce8edf139c35244318f061dfc3b487fb08620522371c25b01951456037806b0dc632021ffc0cb02c6032403b84510a2a1dbc43683ff04b635ca1ffc06f10da35ac07e80cd01763a843a187650f120ffc6c4476f8a2a0324228807702c6032c06680bb00c221643b784bb0076058c07e855501c221b47558789123121b622c88e490b31454064845100ee00ec0b180fd00de444c2aa88590f122fd44728dc090b30384755467f855e1fea28ac0c900ee032c0b185150cfe114c228806f07fa36fa33fc45108a601843b783fd0cfd1dbe0d680e101fa3a8415587430e8e1d947448829086610c47e6451588a2310a26bc4d70d49032e03b811f223a01ac0658515193a032422788b08a2b01ac03680cb18ba01bc63e80c900ee047c1fe8c9707ea14543b78e33030231b442c81ad10da15544398c9e90db01ac0368c5d035a03240378c7d019a02ec03880610982427c8818681215a323424980e7016d145603580cb00ee01b462e80fd023e060463681ad0292136428a806b00da032c62e80c900ee047c0c0886d09be155464f48e591e6033405d886389761f3e80284bc8197032c07080e31ae2033405d87cf0d0212f23e7c0710192114c1fe9150819701dc01d807907fa032a3c4c1bb09be0522065c7430eca0324229845100ee01b46a380fd0196218c6bc84df1051032e064845100de36c42298de70e961eb43a187cf1d12033406580bb00e201ac01284c1213e197c34090ad1b9e124c2cd82af05c61e24319827b20c637223afc28301311cf615580e311c90f8616d83e0819301c439e8d7b0192096c6ba4121837234c2064c0770e7a0324038806d1a6e03f408f8cff00de35b475087450ebe00ec090473d819201c4036873d187e06b46ac845507fa3542622c751013121de0d680e110ed1cf661f81ad00da01c40d8873d1ab530fe064807702d6038401d8c3f1dd21e0a61fc0c900ee05ac07081ce9203156c37640c980d601c403b806d18c203240b28c70819301ac0388c7107fa32a403b804900d601c40648cb301d201b463088fd835a03f40e787830ec31d8409040c9819a02ec25e806b00e22ddc7a84077819a02ec06484bb00ee0ff4038806b11fa326464b844f193923f61fe807711fa03240be8f7a91bb01c403588b998de31cc2278c708dc7113c642413d991e113c64940c980ee0ff409e807100d603243718c7100d631bc45c855b188a2196376852710c922e6227806b18e51b8e064807722350326064807707fa04f4038806b03621b8c5b88c99192e124422783f5193a21cc46e88b91875237606680bb00d6018404380db0eba440c25e487380d601c464c806d18ba137c24880cd01961f6c3fc843f0a5a164c2cd86ef10e63282371c0c900ee0ff409e807100d631143718c5311ba05bc0358071187e32a423d8cb291bb01ac038806d18c2149c45c855d19661c9424380e904aa096c63d8c9103b6) (ReplayFast.packedGroup 6 0xb6c39c51978ace188c2ef434986161ad41a45195a32a2c1457e862315fd46567088b04a327166c87d5165818645928c8c4a10aa100860488021230909ce8be8398804b00940f7827301a9463e048802b22a1463635786b50d6229fa8c5c4a12289462625084a32221461e2b386130bbd46161cd839d012645f28c1c18f22a146068af818f22be45cc0c5815aa2ff03047d5517d86420c8c01a517b877a0fb28bcc2db07b945de15e8278a2eb1c641de87b3073a0b243854a618d661ad4530517386360f34366915306dd45c638c83bd0e1945162028466a0c318548a2502d8ace188c81690608b071b442c1516fa21a1bd2843c4af210d45b616d916ba09a395a8b4c61b0cc5459e2538444a2cb033c0e487b2a297098c8a54e499c921e7a8b0c11f0341457e18d83cd0735456e18d83cd073116162c290a91c0944de0fc86af226d44463899110a26f395c70b88390d1644da805c1f920ae1614344900aa2a707a41cc45cb8636172c086839ea2a30e7c1cd82c704f1452e1d1839ca2931a841cc5147823e39428a1c6cf0d49424e849832c9d93039c89f4e798c46311c73c90609b0f361c13c47878c161e1a013c0270e6e3b24576514185a21ce639c86daa27b0f5c1cc51038b9a2bc2838c3a71ead415682a90be9d93125c6eb4d878ade361a6ffc6230d6e1bca398c30b0e61370611b8dc099ef09e41cc45cb86360e7c838819a804f009c37486eb0c1618242e58cf7218e37fc6548ec912aa257c4c5898d12ce264c0fc856322053b264f08a2716122c4452b8b1b03f21afc76445cb804e182c40b898f227a009c3058817132a45044c9845d0c12262c305895503f2172a8a0c6af0c12262c2b1860b12aa07e470b513d804e182c40b895e995331ec65784a3195137fe3618d431bfe1c2423390d30822451c2904817902e31ea897c6c706f60d9a88ec4332239065e0cb83d10a421a6c386511da23a1b72894c807106d447641f880d0b3d203e2b086b11c2d172e2b185cb0b02203c4c64e5b8746396a88dc30107d5444e368836a901f1ff44078c46a13f07e472ece5d1c1137f60c9909e85df0c0c1774583846e3c12013c0270b061c5467b90c71bfa17444aa898f131a259c4c5895f03f2159c84990daa2231b0c38451038d7e385a6fecdfd195d160e2e880270b0631ec4aa895f131607e44ca898f220617544c9510f83f2440e2b186af1c2d029602b80a4a1ff07e486dc30b064d3b2e20890da988f159c31185dc8b07009c22e82630ba23b2c40b8583131d205e6568c468b0725544c581f91fa2204c40b88010f46160c23f828aa13f148434a86ec9d97009c6568c4712bd37ee18d83b7073537063688c52988f064c0d14027a13e311c6e08dfb079e009c4c44c47a13e10ac22e8c471d96263c4c98971132a262480286970d520e644c583a30ac6395c3908839108620443e685dd07ba18441688685053e0a8425b80570141311e84f845d04c610ac4c78993132a1abc4c490050d52262c6238fd0a1fb0bdc14f50f785a20a7a013c0951bfa119c01380d521eb12dc6eb4ecb8e460bec86b829f0542015c05080bf01e23b2a551c6b31545433686685e2a1df0e8c1ee50d7892e128c34250d189aa06642904e3d8d3a38f2864c49708cd431e1e686cd0e1942ee18d9038a15b102c24f8466a13f064c2908c7509aa1044136846703ce02740d14ea79d4e215a6adc4051ab531a6634870ca0e30c6c1e58398a0df0e7c1cc81c1033539761858e5c9d973b2c3c350698d961a92831c6cf0b89348669086dca0bb1a2c2f15045831e069281fc0d107ad40664098801217d3ff63898d429f9b018446b48d580c223527e1c3a71fcd3ed6018801f02693eb63118b3c9f4f1a9c38e86ec9f47133c01a4f9d8d760e9c37a4f7b8316068a7b1c71721893d0e17586849e5712ac3314f098ace1ac43984ef78d921712774c6b1188e42d26b5ce751ad62142773c61b1c213b561b48eb9837e044c0cd4eab9cba1b7a41dc83b0dbd3aa641c86de9d4343742354e9d9022208c3314e758d6e186c3794e659632186c5884e49860a0cb256cc6150c462b62722c6150c462c4a690cd21107138ae01a83231c1f13443524dff8d863e626fecf990e2a369a6fdc3d11b8110ae353842a9baf1c842ae4dc18e2a1c346d3c6910dd9369617c82a49b471a9c80c4d9f8c262c5a6cec4330b3d362630a84309b0f078c2c8486d90da2b726c2c6151c2135ce2f086151ae3205442986f49adb383c7044d6b9076395a6aec61b20c11e1e17d87869ab708342c84d559fb21782465c0611195350e361870c9a7f0b2432c4d3b81b63d8a69cc1c71f5934be1078f429a5b05e47d341b5836a3e8a371c4a30dc532e635b8cb89a57039487f4c8b810e322a693c06720d11cd6072873490bf023c42f41fd8c0e07f2692c1b7030d348e24990709a2703dc82e4d11820a40fa686c16b1dcd09961598264907b039c41e4835891620d2419c2b5106520c603488308cab070c32a416f838605ba685c11321e934261d38e528fe307243f84d0581e23e72417c065105d313e38c8c4e9a030c541cc4cff8c0a3ff267ec12b217533de38a90c699b3070c7da4cb78be639223b9c7130ee532b66398cad1d2532ce2e68446995f1cdc23384111ff532b600e801f04f2034c2334ca98dd21c24387869b194f)) (q (ReplayFast.packedGroup 6 0x458450f4e3d943e427c5274e1783263fbc71e8ac894ef29dc57c86af0dba20e441b88111c1a40b48814a77832628d671f8e17066920167308a348f6729dc4fb88050f66385651389e1213e295a53bc51122e61b341e68f8722a605e453b47b393ee1ecc40285631953287c8b089d8900b20143d98af30ac6293c70488390ffe2ab685b8ab88f471e8c57a87a31c2a27dc6548aad21de289c4f09137163943be87791a713cd43be2b191a722c228b270ac7a315ea1e8c65489f71c2a43bc51389e1230707e4433ceab0d16219a877c9d90ac60b6c877916183f2219a877c51121de3a8c3089182a1df144438b8a1d0d661b6441f88430e761f3433286110c26289436490ef0e1538564fb8ca9141e2a6c4e481f91c291e8e65489f703261ecc1cd839f03460e8c131809723921e8c59089e322c228a28e4ca2713c2458458e47a39b0a28b43d189e6995327dc28886ab1952183c376871715f22a4c5798af5234f395c41f873b0c2a469c33251a3a3c60cd28c7c3a707b92ab65568aa9155618547088e57074620e48f78398a30730fc33248058a220f347c388049953463c0c987b31c7e0e6c1cf8335058e38f41b991a293ef14444fb86a30d2e0c8c18a8ca923061c8437691c915ee44ee0c98525227641f40c98ffb0a6a14c446e8edd1a41472635191c923422bda8e4c51123022bda8c1c9f719521a5c30786ed15ee1444392871706361a8c8c151a9817e3a4a8d0c31b0d4614448c1c1931ff6149429a8095234602fc7c451818a663fea6cec6131b39452e1de8f86a19714bc8294b3b8d760e9c59d4c738a221c948a8839f034631cc00e828f1dba0fc24fbc9f71952432c8a5819315ed452e28887251c7e45441cf81a10346007414783f102fa38ec63950cb95ee064c71e8ac923ba3fbe288819322a206841cf81e9006631cc8e4853108ce05d40be85250d360daa71ec51101a214d4657ccaf1945385e1b98e3c995314448e78fa6969f08fc1b54b3b8c2a0b6c8b74a6b9d4e3e7251dc0c10aa527de3d991a915ed27d61e8818b0735270e38b8fef0e11201667e91808f67144438b8533194632a46fe45118f66201428883150636270c51d89f5169d270e8e685110636432c4e18a6b13b5270e86591cd1c2e144418d86a303263fec292852708ba270c0fc8e5d14a1270e4e18b3b13ed432e288831514413986538909f13e1348639182f107e12cee7048839106e20447068fd122963982535d09f14d52ca636786a5108315cc4204a77a3060e641cd81e90316432a288caff15da385c8e68511032646841cd839f0746098c8f489f7165207e43598d208a23144457f4a3d83260e6a288c511239a2bb4357819307360e7c1d1826323d514462888a7723422cea288c8051c2e28f42888b3a90ab215427051f1a3c2278a8f7c26310224592433c8670b0147b615680eb1ce1446e1bb8723223547a68f48e56a3d71b748f4c839106e20447068fd11cc211742938522a2c31abc0fc8d21a2c234828f2c19323ca414a8d0c193234245428f3c3cd0d9a454a8f2c5451591478e100820f006935b66b68d08a3bb064c8ee51a1832600cc82984cd0a8246828f0c38b1ff1477e2679038a3bb38fc8edc3731c5d47364028b029c2f29dc3d9c7b315f5219e401886694ef29dc8cd8aec9c2b385436f47318d6a1cc2572c2630c22177a53bd1cd100a2b924fac9f5213e29da572caff1606276c5108ae503f2158c3598e169c2b385484251cd95da0c544028511832638fc19d812b0a21426e84d8820a35702dc3fa8528a2a70c6c8a98c52a21b0b6c8865183805e460a402caed100a414c35384cd03261b1483b8323062a15048cd85451e5214248d54805a39a20128ecceb52109475e3e383e09ae335c48b2c5630bbd39260fc8e4905151e8e0fc828b0f464212402c193100a1a8c8a8839f003a47248b285510182475674981a2a0ef41dc8a851c983264722402c1931ff614948b291908f471e8c40250a783f2429a8e9c01d005e04d28e8c4a10a99473e2ea860ea39b1ecc8d4c7130d4e17547f1c60f0dd931ce00e802f235123760d081a3102f015409a47b3902e2bb45108193062a1ecc71f833b025623747f185108f670c540c9839f123231cc3d991c8a39703042a851c98a46471e65681a298e7064c1dd8f89018231cc7948ca2a38b1cec3e551c3899e081a8e0c11702b946fe364870aa37b18441d18772a3770e8c1318d00a373133c83451b7862a46d61c3901ca3670c5473351b1870640727f1c3891fc546be26786a4a35b18548b54817864a205a8d5c467003e46a609a81a0a34f2bd416d89d8a34b01640d250158c2a3e7271ecac9017a3e22564c39f202a0e6a530c6b71591238616d8664902f174c40b47b3a2ca068c7c4808f017e03043d98f81195a3ca240bca2116062bb40c98a610ba2238457f8b011c7a205c58285271b11468e1eb87b294c3298458151958942119a530caed032646548af88dd14c2294418591611cbd46862338524a32b465457648178326205c291519583262c144ed8aff152a4654580916d8c2a45b28cacb050b8e395c7ec8aff160a465457e83a30c46159c1ce917584c6177a800d1692096398a71ece3d22e90de61bc900086970c2c1a5519f8c2a198a81bc01d0066108a2b4c6a90ad240da8cec5271bfd466e2a19052a333) (q (ReplayFast.packedGroup 6 0x3b6a37bc6b910aa1bda94ac6150bbd4a4e2549284a52319d447f528f821a0444290528d856e08aa652c49319494a2e06c807ca5130ff432b84a90e19412e24c844a8cd3412c3345287807a01ea942c2cf0cb14a0e0e987ab8f0a1eaa940c039013149fe0828148a2c712848b1527d807221da3d4c7a905c149ee1fd848b087149e601c807aa4ef02f406884bca28b125c8a2527588ba147a938c01b24e149ce3bb87808f2f077413e8796a4e300c4212526f82ca3322738c08b055209f4738526d8b26076c113526b8c0e3e9a8ffc11323fd49a60278134a4cf057c0ae80bd24cb006c041444d893e102c2265263801a4986009884ca4871814921434d80ca019c1a6525fa1da098292ec7690e5e131c8fb525b8a66148292cc10b02b9495e0e2815ea4ab148429284a1080a3dd48c2525380be0872928d0ef02691bce35886230de5493e34f85210a4a104c8ca481990321bda81cc6ab207142c630d90231d6a1ffc1d188232161435e257841d2153198c854857e8f47185482a87a308da198a31ed0d70c7a17e28f6c487037a47b2926c4630a3d3ad66ae8eb520450dc61b88e58a45f0dc47c8481581d6121c73848038ac6200c40a922f0b013a7674e85dc9f6f017c8fc4e538a863eda726c6bb1c9a394a13ac27504d61442776c0631dd9492e01d80ff01c2061c905807a9e2b03d403581c91e29492624583fb086d491e07a92458aaa44ea69fc5f51a7d490e2b585faa48318ec2fd523f81c601f291ec5711fc148ee0c986a307353f5634e869b03263f547fd511583263b72270c0fd099213826a6c2230b41327e6a69115193d48e62fa8466a20b1b4c882504ba0961b6a882c373220948de6d984df1b7148d6350869906d548ce63e859b193148c638a90e2a45f45940f88263053d48b67f0827122913f863038fe08e67076c39988589a571214695522982ca48a28bdc71922f548ae392855c90bf072442f4d438e26350a891c0672245424604690909d2f019474b4fbd835e3ef28aec06522b93ab62cd90731d5a08aa914c1ad23ed489e22a803f00f548963c7874900f200141134fb982d234ac2298e33105200440018fb8a273022489c522382ea47ea17cd0050a210ba617c82e901a9485e38b9216a443017472081309a871b0c38482cf1a85487e0278082a43b03d425e521b8c22198a90cc05d08453fae135839c8c87190c7f543c5878e0f1406a52178a6615726d2c09b1b49485606780d10cb1484e04880950a4948461b4823b06dd483e8b091ce86af0d5c3524f29812202540618f292141483634d869d023900860488093018603147c08020a4171ddc3a245bf8b7e1a92904c1a703460434823520780ba04d28d7c035031e461288fc4cf08292cb636991ae916322c45965039862640e288cc52f0271383e88c8c6d223e31326e3c6cf1c1d364e0488093073d338e6e38ce31b2547e604a91f8a40b07241cd4d5b8322356a861c4cd2185480e15e82c30bf548061d18e10a3ff06fc0ad51fd862a0cda8fdc1bf022605628d8c315236147e62028034a3ef03f40a451f5882211928e1c36b06ce07140ad4dd58d52375435491cf238528ee05e8a3aa3e70b3c32e418983120682801c6bb2005376e26f91389bab0c4c8614c93992637542288dda9883310463651f189aa06448f891950a4947c628f852108ce06440f3418d831a1482840c6af2102395a8f7c03b00f547ae69c8180a3d30dac8eec1170d49473e3698e0ea39b049c01a51c9862e0c6401a5161863a45828d3c3510d49468627b84eb0d4945ce05f80c10cb9458618f8034a277126c25d4c4980ce3122887c6d309a20c7c352510382560cf2700c4af1c011d5e03487568f771eec42850ef821e04443524fcd8136068a6adc4d50a412cb63588b2c923715ac30382710bf6246c6ad819318ea0e74167870703923e0248dc56b0c0e09c42fd85ff012a1aa484990cf1ab6064c63a839d1b463dc448d90930c221aa40c98c75073a38dc2938f7108623f326adc2710ad6181c2ff85fb0946356c2324f7587723dd2867c6072181424e04d82f90541414626984669fc707e48494d538c2a35461d38e1098bf354c62f84531aa13b962b190b695071abc35a8a829cc340cc0d04e1583261492654c0f11f5531ce3078fa693ef02fc05e83d693eb100c2244805896a12dc82847a38ac61772012c7a3195227d43d18ca91cc231cc012880513ed31ce288872518e61a8c34b832322761bb2654c7a3219e00944fb8ca91c2938f68c686d8804b14443d189f7004a3b9419183150d461c9434b86ed2276197c71e91f1060223741c983ee9dcb14443d18725004a1a5c7f14e3d8e4a38f24fac5110e4a27d271ece3d13eb0edc77240258f46398463989f7004a27d251cca37146a28e24fac9f513b1433e288909f8e4a3fbe1db90ce93eb287c8878af8804b14443d1907d0e4a27dc4fa83bd07320fbc13181e9057a09e436f81ed03c620e440891650c221c3c29e82ff004931ce0c98c729cc31e8c6548e1787023fe2654c7a30a22319e392860f20fd28d66c291ad0f670e8c63347a38f661e8c18d831513ee201428886a3230246823d9c7a306360c5435189f70a221ecc8d08e3d13b11ece2b1918119511e8e3d987a3146a385c5794a35946a29de0c98af28f471ecc3d189f714ee385c4ec89f70ac6) (ReplayFast.packedGroup 6 0x4c8466181a90922137c3c48c491c66331c3a48edb27254e1e9c3908ea723102c3af5387a72e32fc07081a907b607549cb9391197632fc07081bf197a02240e38cd52642330c15b806703521dfc3c287fb244a12442c99387199d4e5e9c88cbb197e03840df8cbd0112071c66a932119860adc03381a902c633243729381199e124405b878504b6331c1ed81d2a7234e449cac169197d4e469908cc306860adc65f80e110f23e4c9c8539384a233029c8ccc1271f0944663538d8cee130273fce7f00fd4e2e0e29389997e05a465d4c43988632fa9c3c48d270b4044668538381c64afe9888c389d1707140e08cbf1d1632ea318c63119953a6665f8cc91d3209246614e9981a2058c9bf8169197633243729381199e03840d48063038a332c15d81bf197a02247588ebf1d5e3a641a092bf087d4e0627a85129d33164c2cd8e99199d4dfe2498495091e333c66a92a519a14df60b4937ba6d630e29b6c0e326d94de6157936c9d173a2c65e53779db633029bac24119914dce0e28160a6e300f49ad536f855a0aec6638cd701ee127477e536d848a331a9b5c2471991423e663863784b633221b6ccd70cc212240758593054e034c26c836d197601940dc822d19860b1466290750fee18cc31b85db0de2334466a908f1c3d08b60dc80650686445c7588ebb1d7e003c11651178012002c88b4e398cc203ac15382cb058e330c6629335198223dc71c82e286db110c1b650e18116078487d508f88864da466b84d90b26022c15380bf09fe14bc28e8cbb197a01940d990e1198e44ec8ca8cd30bb21984075908ea1c30a9c15f82c11986332c0f08343045a1dac870536999ae124c24a8ccf26cf13b466a5365a6c207528eec11523b94d8e1f187f0a6c3058c0b4935f82b232ea824c2a920914d0626c84df2681473e1658b81005e04649af86a5239e1b3c11c535f805e0b2c2dc863104714d7627f8cd49c47121c7114f4f83921c1c2fa8f4ea6b7332411d8cc084a7094c6605359801e089a114c45304524d5e2c986750cb501ae03580f301a94d56229855519a54d4e0d782ad0ff54d4647f92910ce603e29a7c08b05663ac274dc2ab0562331c74d8cc4a69b127438385550aa14d2e24284830912333c6688cd70b5a113281ec40920794d26664835919754d1e0e3815aa68b0aac242806901d6030425484a319aa33440468cbf03623ac47579345089e333499880c8a68b492482784df019205dc65d534384fa33129a0c16119753c562488f1519a94cfe072807ca67b331c45bc2591991197616484a30bea197447f84670e2a00cc45b827885c709f4171533b86b2332270cc1771c314a8e138802709424a8a318c35319910a361c886ef01820b1c146886b060e1764326865f0c62335a47dc08b11f54ce66629315872a32f228dc05f170206a40d881af035a06ac66a8ccb197632f424d855509e201b404881130aa2153481987050a360d740f29314a66f08ac4248e89000221d299ad32f26514cce0098076a66305fc664532f81d60ae42298ca4a65b09f440d4f15891612146688cd3012a3c52995c2ab00ce21343ad8e6f03b207843fb827b198a18cc1ca85d907224542994cc3904a7094c6644e7d8002002c73e5327a6323322991ccc7055e03ac2298ca519864c8c992c23b19914c8e66384530cc212140758cc1007a01f43a687e909654c861248cc8a63f07147a0cf41263b05e4664531b8e0e4bd48f95319997e06ac65e931782f247ea98ac40900694c4e03b8ccea623097c664530f8b360fd4249843ea5070f6c0d79282852b0a5465450898b564222986c09b034d3e6638a80d50c863e6424d8684a6171b3438a83cd0e1618ec8a95309866a396402d8130a60f13cc27486a494f7382453d5155a2aa325a982c47b08da3342981c16902954c0629e8f98a5ff017409b528ba5160a8a97ec1b30ef6061a958c05925614bee3ea915d25f3004421b52f7873e07041cc52f58d4217cc1cf454f8a9e3ca406a52f381ea487a530c6b914c14bc604a809301220e84977c6a30a49420e047809321053dde04780931eed4a2e00c802b25154bb60758796a5d7023c0498ec0a5170bdc10e4f29818e3ca2785c0391e164a2a974cf6f0bf938c636081451c613de604980911ef145368a68ceaa12f031c06280950126425a973c09301220e72804c09301224022418c8311e0f3c1c69252e58412440a215c60b08554b8e2b5803104e20c8c7f08f5f073e128c0cc8464a5c3024c04a8f5ea5bf09c40fe82a301de028296ec209053d4b6e35486930d221a9c2eb82450b894b662298bdea5af1aa435382370bad4b562e285d6a5a703f40dd8148a5a303940718c06a59f1a2c19352cd832637ea965cf0b24914b2607892c7892e12f2962c2b90556302a961c1db25830aac11352bf8026089a95ec6a92577108460652b984aa2dc2913c0e5244d4ade34b8d92a56b1aa421052b38c863a8a958c6a91dc54abe2108b74a55b1b441b751d9a3b2405a955c6070ae217ea954c38d1fad43de13190f6a54f026c15252a589da38b2951c4110a3211aa950c3cd1b8141e683c8278a1470f7430890a2a53f09b41cf4c4f8c22313a94ec0e31db54a6e36b8516a41f483c01a52058386481294cc4cd23e94a5e03180e3055202da42ac39f065e0c8c09a404387b60ab402147a98f52))))) (q (q (q (ReplayFast.packedGroup 6 0x334c3d3c4ff1eb1053e0898cbd0356053a2dfc593088d053e2df8cc300ce044c65e8089015a00a40118483029e035406b877b816e1dec07d81868a0306dc66b80290046120c0a780d501ae16fc6618067022632f404480ad01f6124c65f81ab1d0d06de0898117022a2e0476381b725ea1a920dbcf07029e06dc32d865f0906044c08a886b19963b1c014802301aa035c65e80ad01f60d8c1cf83d707b20bc466382e50f4e1ddc6928cd50a021b8a0dbcb810226045408b8ec71e9e33442c98fa9036e333a7a7c5f5073d3b1e783814f10d6332c08b811500622e048f985931f52333c0db846719a106de01480230906053c06a80d710d6332c2df8cc3022632f405680fb091606dc66a86310112212419f931e836f019c04481b71d8d3c1e01480230906053c06a80d710d6332c2df8cc300ce044c65e8089022e045405680fb00622e0438187070d4a33540db8e9b19a21234763c0b70ef6349274dc5f10a29053e0a793111872038465f414f90d6332c0a78cc906aa4c620a7c4810b7e330c0338113197a0224056801b016e1d6c758877b1cf63abc74d8cd7029e127c24b8ccf19a6166c99980c1103a30e40bb8082829f044c65e8089015a12042df8cc300ce02dc3bd8e9b19ae3ac475780c110d6332c07d801b19a2349466a84a50936333c669859b1de230e498f814f01053a6e07d84a91a4a3352711c0230052120c06b8e8b01aa127466948b7a4c210fa435c113074604541cd45bfa67616fa2e1c24b0efa30e22dfc117022a00bc5c082390b7e333c2ddc5bb0b861a922dfcb81022e0454017823908be335c0898cbd015a21ac9b58c3926da16fc0db8cd50936334c3bec245264516fe5c0845f26d630e466b849300d202242df877c90d74dec01480230906035406b8b81022e0454017823908be335c2498069022632f404480ad0b7e18c43bed3711d1d18c60d58cbe8b7f2e04241816302be1b3c2d486a4815b0a9c2df8cd7005e02b431885af0471051e0a3937d197d18c60569375198e0ab431845bfa6f202b22dcc453257d117e2dc85be815b02a415380fb0062006c0118029005e120c66182b9056e0aac1588cd71996331c66280ad01aa01ac65f8c3922fa0e5465e845f04f221ac1758cc1206a195c66a877d022e32ec0b48edb241634923becb812111117e66182b1198a0adc6658395006200a4011801b22fa02b415c8cd7005e120c5c085f308be335437184d11c56140408e46e38e0e3d3c26a855288bf330c1588cc50572335c2fa8cd10bb20adc6658395197a02b401186e319a602d405880fb1a4a1df43f187f908be14a41fd904f0e5f13647e48cce815b330c15c8cd7094633442538ccf07f612a466a8023056233141558cc7056e332c05a80af015a03ec018801b005245f41ca8cbd1a4a1de43be87e308be17644358cc103b61cbc01e88b68dc70ae466b8483093a3a6a120c52709062e0432983551d8632f40af80fb022a134426c84f509ee333c352845304823344783924884833b0c018848306aa057c32986e3198e388c66b82b90482330a711c4a30be241b2371c2af0552335c3718cc48f7f06c471143538912124c2478cd3199e334404a882a84771bbc65f81ad067e035c05c8cc7090601cc0b480f919920d4c665936f07b60ecc3df874704764dda74cc5ad206139fe1618ec695af457421b47539cf62392241d2bf09064e1c6698e8b271e333c9908cc301a211546668e1b1f9231ac2c985ad09b213d466a8cd719764e4474c82b9045a44e466581c11979120e9c38cd30ea6120c668848719aa4e3c9528cce8ea71d4c61c93310ea630e49c38cd31d1639fc56b9321198606a405e8051198244fc99e4fb1803e020a56bd38719a63a2c9c78ccf2642330c068808d011202b46688cbd081606fc0e08cbb199608b426c84448ea732fc9c38cd31d164c846618753011200040048cbd037e070465d8ccb02d22b5c7d84753a70e334c7458e7f2642330c0d48753056e332c0e281c1271632ec65e904100fe4bf43a44e8b81ca4afa73fd2bf0b264e3c66781a901a239fc223901108063344666808d272539fe9908cc3056e088c665938b1cfe3a2a9c9c03f1dd94e3e9908cc3272632ec0e28ccb056e4e1c6698cbf01d24e3c61c8453090a1cac2cd8cd7270e334c9c98cbb197e03a424281bf197a02240d493211986019c0e28ccb056e071c66a938f1872114c711865f016e1fd406880cf0b26196c377852aa71f4c846618067270e334c9c98cbb197e03a424281bf197a02240d481c519960adc7588ebf1d5e02f40bb938f01060cfc0299267199a13649ccc44f1ed54e4e9c38cd3090a4c846618067035232fc074939309be33540e481c3199632f482082b7068602247588e971d7e058c0b48c39271f4c8466180bd00a24e3a9cbc25f24dd4e4e9c38cd3197e12140748fb9257d22de45b8c38a72312449c88ccea71f21646605387a57e4c84661806703524e1c66581c5038207249c58cbf197632f48208cd501c202249c98ccf27224e3c71988291992136412d87df198e3334155803f1d1d4e3e9c38ccb039233549c581c1197e03849c98ccf272232f404493211986019c0d487491db633049c780b6a72312542468cd7272233429c7d32119860aac9c75393a70e332c0e08cbd011232fc07081c919aa071465d90412716) (ReplayFast.packedGroup 6 0x32ec0568cc909a2038412c44d18376137c03b43e3851a0f8c65f428d80d632f4018828c87c7052466382c31c46053c65d81bb023a333c26f80ad01f61f540b4926f04b3096461c414982924afa1d0c59b00ed05269c1814f197606ec08e8ccf09be01ac65e80ad006201dc2cd8cd702920a36045808d198a334425185f5033211aa0a4c14f197602b40dd811d199e137c07d93950fa901de7e79263087d01ae08e8ccf029e32ec03280ad011206cc9908cc300d6331c14693830b2601dc66a84df09221d743ed88b680ef0524665802900d6331c0119383074201dc66b8183023a333c018801b0e0e1344245848519a2334c3398d3f07c513460358cc72706053c65d81b301120194056877a829301ac66393211986053c65d8343029101ae03b8cd72642330c0a78cbb0366022408e8ccf015a03ec011802909060b0c71183a101aa01ac07b8c39197e334c0b484851992376c74b8cd5067e0d0c9b18cca874301dc66b814f197606cc044811d199e01940568481094612a424e875d19a2335466987db07410a3603b8cd7029e32ec0d98089023a333c03280ad198e4e0c268875d0fb60a3425184a9093a334466a8cd307430fec26f85b9086d0a360a78cbb1702120c0c1920d00ee335c663828d07424c846618343199616dc66a9383036602b4044806509a21d543bb80fb1a4916de014802301aa00c400d802f21ce4c6c8be8e2b0dc60e7a268c14f19764c8466183a10686332c146807719ae060c08e8ccf0062006c011802909061204248848b01aa335466890e70bea0f8e8be839e8743331c146932119860474667814f1976052466583a11e2a30e440f8cbe8743331c0a48ccb270601dc66b814f197606cc044811d199e02b407d80230052120c75d84d909be33547b8934d262203e20a4c28d27064c846618149023a333c0a78cbb004600a42418481090a035466980f5187221e465f428d80ee335c9908cc3029e32ec0d980ad01f60b3c1648ccb198a0e840c34077a642330c0a78cbb0366047466780ad0b36124c03b83e3198e4e0c1468343108e332a1f1c077023a333c9908cc3029e32ec0d980fb057a0b046628ccb068620cc129878a80ef047466793211986166c0a78cbb01f6008c014848300ee035c74580d519a6126c24b8cd51062334203bc11d199e124c9908cc30b36053c65d81b301120194056875b0eba39ec3ed828d07c6331c43580771872004c002843f028a3a3a1f1c14f19764c846618cc9023a333c24981b3015a0224032875b1cf6166c12690f119810a3608e8ccf0926053c65d81b3015a02249908cc30b3621220a4c14f197602240328fbd197d04762df811d0b6a330a08ec14f197600c408e81bb19aa12947a4411d806200a4011801b029e32ec2dd8343199602b42df85930292211c19f8483199216dc66383e322fa20ac6698e8b07ae019447d8cc5072a32f408e808909a221343ad81db0fee330414684448b6f16fc74385b70b7a129c018801b004600a40178b811c561112743c0ad270605242df859311f633140a78cbb0b760d0c6658cd71d0e4cac04493149d0f16fc2d885a719ae00c400d8023005200bc5c0866119a638ac7ac484785820b1c6638cc5270623ea0a4d2bf029e32ec9ca80ab016612042df8593029e32ec05680fb0062111426c81491c66489466185c126fe335a3cbcccb208633123bcc14f1976008c01484831ee603dc6658efd0686330a2dfc031088e053c65d80ad01f6006c0608481094a127c24c8cd519a2334c0dd808d1d1616fc3ea816301064e5461c45bf8062136422445bb829e32ec05680fb006216ec24084a5093e126466a8cd119a606ec0468e8b1d76136422485bb094a33540a78cbb090206ec24c8cd31d1602b424f8cd1011a01943ad8e7b0b2616d41158cc28b774afc2df8cc70062111426884d9088e053c65d80fb09da33540dd814d1c664e549c18593029e32ec0568b81244a330c2dd85c10232335c65e8495227116fe3bc8cd3006211140118029090616fc07b8e7f26d11de6018844526ce3a2c01884470b26111426884d9029e32ec05680fb170206ec2438ebb0112445c65e8cc3023216ea318c07d000a08922dfc14f197603ec01885bf057e0b0415e8cc319963314222844709b2164c86a876b11c916fe0a78cbb015a03ec01880230052120c5c080d500d6035c61c8cbf02d206b474b8089197a046408d88468a034dd466143a18ef23afc0f08151868608920a7c14f02a2335c16482cf022604541d04151829e054466382bd057e331466185010f1616fc2c988f68b7f14043c5814f02a2331c15f8cc3057a33140f09313029e034c01884468a03044c65e850101f6094e3bb818682a30544661814f0596332c1628cc504a60f6c65f4253a7061e5c9ad4151a70614040a780d3022632f404480310c62335424a8151187221ac66785bf2706094a435d3830b36094e89f825282a314040338113197a02240568eb11d5e1d6c73d848302a2333c2cd80771092004c002833f087e3a3c26c816302bd05460a780d3090605443d3c4f51ec905460188151088918c601886310912124c66987a7199d18c69c18501022632f404480ad029e034c01884830c62333c2cd8849067e3d02318c4ff0889140608981b78c6232f20a7ccbf0a02333c0db8cd70062053c24a848919aa)) (q (ReplayFast.packedGroup 6 0x3ac473d87431d5e10dc9a0833f0c624ca20a4c2ab094633442548cd50b7202347458481268a30e401e8eed028f06c465f40fb82d24d22065cd3919a901f606b807c816f15ac2c840098c6e331c66480b70492330c12a80f51872330401e82ab017e32fc9c18673093a008c2418b810dca032c08e8ccf01f600242c9807d0cae175c3a185d90ad61e5408d8267197633144229351011a334208ec5ad1c361d7c32b85d7081e18142c840098dca0aac9c1802309062e0407d85930866195c2eb856b023632ec0b488451db600240fb411b82f2056c0ac84eb09ee469a07dc1db05564e0c0118483044e3a243a18edb02c605a49b08cbb06aa056c66584d9035e01da065c023272233540158f97197502de339849d097902d6201875e815b06c483540ab81ee39fa015ccbf187205a405580b3016a00ac03780b71986331c66480ad19964d8c19f8e80815b02ac059806f1a62330a015c02b090602b41618f168057008c0158019005a0254668848b199e16b487540b782d202ac0598023090601bc661881f10f2018419f8ccb00fe1fc43a483d90f0a4d92056ccbf1872331c0358481090603540568cc3016e046c11d8555067e32fc61c80b30902120c2a880fb09b2410465e80cb2605046e66583db187205a405580b5264a33042d787a91c064d0a07dc481090603ec2a840b7997e30e424084830e0e15542a880b701f71954668848b09da333a05bc483208202dc65e40ad80d605a405580b3016a008c241881f10f2332419f8ccb0fe20f641f280ad208232f405b8fd326ca3d6c3c28593244902de38380b30902154426c80cb105102b63838481090603540118b81072602b4668848b199e02dc2a884f909fa3ea435286ed0bce439a05bcfd3034e3d6c66c8fa8815b069c0b7406b859a0b3c66188791995008e018811d199e01ac65e802309021244245814d19a9008e0358cbd029e32ec05680fb004600a4241814919aa051c08d80b719ae0a3425480d50436334c79080f5197e331c61c81690279086e08d814919aa02dc66b828d07c6051c08e8ccf029e32ec05680fb197e06b47dc87d5272e30e20a6c5bb19a102de08e8ccf016e330c2cd814919aa046c1f18147029e32ec05686e300ed046e0a380b719860474667814f197602b408d814d048e335c2cd822d19960b041638cc7198a38e447b8cd30f261f6c839930f19a2086c666414d81a6051c05b8cc30292335408e8ccf029e32ec07d80a71d164e0c6698cc70ef20b0c15e814d19ae33143b6859b0ea5091e0a380b71986053c65d80ad01f60b3c1648ccb198a06e41a18f0c8237051c05b8cc3029233540358cbd029e32ec05680fb0a3a3344046811b048e335c1678ccb03723bd2123c11b00d632f40a48cd50a3a33440a380b719860474667814f197602b42cd822d1dfe332c2ed82c71989046e0698147029233540a78cbb01f6029c745938319a6331c3bc82c3057a053466b8cc50ece1f8408d4147816e330c0a48cd5023a333c24184d9028e3a2c9c183e319a6331c06985550ef20b0c15e854d19ae33142cd88e52212046a0a3c14f19761b8c05b8cc3023a333c1d98ccb028e0b0416382cf198e331466b808b03c2464a0a3c4d9028e0a341238cd6828f053c65d8147028a0ecc665811d199e01940568eb10e8e0afc05b8cc300d632f405688fb072a331215fc43300fe4afa0a3c3b31996053c65d84d90292335405680fb004600a42418147057e335c14684a9269a1c1c7b88e97058a32fc9ab926f04be03e21d9c11d199e053c65d84d9016e330c03280ad06860afc66b828d1d621d1c75f82c508662164318932919810b1605680b71092330a15fc147016e330c08e8ccf015a166c4248247823a333c05b8cc30b3618440a48cd500d632f401880230052120c045808d11da331466884a10a3a11ac06a8a3b0bee3bda0a3c0b71986052466a806b197a047466780310906034c0a3808b011a331466882c90a3a11ac66b85530bee166c77b88ec828f02dc661814f197601940568eb11d7e051c66b82c91dde33120a3c11d199e02b42cd822a816f052466a80b7058a33141668cd7011602b415f8cc72706053c65d80650596332c0dc875d0fc6046c3fd877f0eb61f0c758876901a603ec2418cbf07b6051c3ea882924de091c61c4147837213642a986ef03aa05141d9411b80d632f408e8ccf0a3a20d466840b7829233540358cbd023604640a78cbb015a03ec0118029005e120c5c083e3016e051c66b845f051a12a411c80d5067e3aec0dc8ccb0e0e473c0cc8a3a828f13441258c39023a1df466740b789a2047466780b70b86335a05bc14f197616dc0a18145029233541f18065015a03ec14680b71c66051a2dbd37b023a333c0a78cbb09a2052466a83e3015a03ec01785bf0b6e1b8e0d68cbe8b7f052466a806b197a00c40468cd10b7b12842ddc51d08c916de0328e970eba3b5c19f87db000e08e42c9881c89a3052466a83e300d632f40a78cbb015a00c401180290906334c24d8cbf01aa06b407a8c3902d2134426c85550a9a1474668808d1dae00fc01e8ccd1f0a3302268c14919aa01ac65e811d199e053c65d80ad01f61f543ab808d08a23344666851d04350f8e01180290906035c74580d50936334a0a4c14904b34c846614149997e0524663811d199e0f8c66b859b029e) (ReplayFast.packedGroup 6 0x30e427a84f1199e33542298485036201fc0388163056e33241208cca8013001c0358cc7029e330c155800709b2051c3a187d11d1200240c381b7044e004c21d4187a62203e40024009828e1d0c663814f19860aac00384d9262230e42298cd3036e13c40048cd4828f331c0a78cc3000e13640a384f119a9051e1558491028e01c600280d7262230e40318077036e334c2298070829f008c241931d26760562038cefb000207da004c4910fa2001406b93111872018c21f800d028e1fea003c0230906086a002c007199e001400484a5051900260038ccf211e4c846618005029e32ec0dc8ccb090606cc65e809100e206ec66a8f7119ae00246698661208633141559383030e1d2c3d682e319920954660414f829e00246698007199e423c9908cc30556008c2418161067e061c3a18e890456164c2268f3f260a33320c3c14f0012334c0038ccf262230e40a48fc91999053e0028007199e053c65d81bb26cd053e003806b89ea333a002c00919a601ac0038ccf211e4c8466182ab262230e49c18005199a00fc22a8eed1cfa02342c99384800b053c66280930012334c0358007199e01c4847932119860aac9888c392706018c2418403000a3ac40468cd1093e410c06a8ccb0592061c1b68e2c830f001c667808d19a2127c70d4005829e3314049800919a6001c6678071211e120c0028447208603542228ccb05920db2002cebf0012334c0358007199e423c9908cc32706129c24f8cd719a2198404681870892164c002932b1995061e9888c3900c6423c9c1806b2642330c1558007199e127c668808d0eaa1ddc2528cd520d61e940048cd3094e335c33082e507b2034c0a78cc509060784665822d0dde0f5c19f8395044a32f40078186845b423c9908cc305564e0c9888c3900c601ac0038ccf093e3344046875d0f8a002466984a719ae1984737827b01a6053c6628b810c6a176427484f320f10786847932119860aac9c193111872018c0038ccf093e33442528cd520d61e940048cd3094e335c330883d197d053e0048cd300d6001c667908f2642330c155931118724e0c031808b03c223ec83a8eb10b261e6c3a38149199a100c80890e919a2335c2ed8268829300fc22a933e801300240038ccf0292164c825814f051a13fc8ac41498292334466b8007199e12642418071029e08b48218cc50bb64c84661806b211e0aac47b87930f8a3c0c319414f829233440468007199e12640358071211e4c8466182ab2706120c0a788fb000a1e5a0a7d08f2642330c15593830292334404693111872018c0358007199e164c70e904b199a00fc27a93891d1d0016035908f2642330c155931118724e0c0318023090621344248005067e0d0c747814f197508b666581af197d05260038ccf2022164c9908007199e423c0a48ccb00d6330c15593831c5a136411684f5197505260038ccf081612640358071211e4c8466193830906410c6628f592022164c87084f5254a32ec0dd8cd480d7052465d8007199e01c484793111872120c9bf8cd7048e3354243848d19a6334474f806b197d091e9bf8cd7000e3a64667423b8b5a417a0a4c007199e008c241931d09ea056a003c0230906001c05981490476136410dd31d02b5001e0118483048e001c19f821b19760584278828d828e335210dc6e3048d050619f80230906058c0a0935e800f091c0038cd3262230e484793832642330c15581b70012335c3958451199a08ac3c987c5051a086c7568cd1092e451425e85d91f05086e0b18023090613640a1821a851b4c84661800719a606dc9888c39211e0aac12393830e5611446668f931982146c65f4247a642330c0038cd3036e423c155931118724e0c0118483029208ec26c816102b60cfc0b19336836f166c0db423b848e124411d8cd4848f001c669908f2642330c1559383074206da11dc00719a6126c9888c3904764d5425d423b800e334c847932119860aac9888c39270632940db4149800e334c0a481b78012335a0a4c1490b264c4461c908f2642330c65d800719a60aac9c18483194a124c1d0806111f6136426f8cc519aa155424d8e250aa2410c3de41499976423c9908cc305564c4461c938300c6052466b859b09260e84476884d10921fec002814510e90526003800919a5001e216908f2642330c155931118724e0c241932f0292114c2428cd70e56164c0038cc501260b2406a806d197606dc42e80630ff63ac47768efb0e863afc002807f028a08920dbc1b9048e332a003d32119864c4461c908f055612149c184530e56164c9978cd7085a05240038ccb059e08ec1238cbb1f1602440db4247970206ec66a8f5b0ce219ac376423ba642330c0f0808b090a4c4461c8453211e0aac9c180630046120c3fd8eb11df61d0c75f84d900fe08940b181450435001e9908cc303c2022c24293111872114c84782ab2706018c0118483000e1fec7588efb0e863afc26c807f044a058c1a1821b82b632ea003c485262230e4229908f2642330c15593830046120c0dc8cbb043608943c98e890e8648fc03f800702c6056c26c8fa4843706e465d833f264d07de229933e82df4d8465f414f82c605620a6c2af1d6105266678cc3029a33040a48cd7265e4afa0a6c2ab00d23a2c240802309064cd466b84a30952334466a808d07f616e40a3875b0ff6))) (q (q (ReplayFast.packedGroup 6 0x1ffc3d892cf0b01139e2af8687212a17ea181c4f123fd0186941883c802f12a416781c90346024400b81a7021a01842e183030d56139c1788d210c623f4c07c817d24d118c638381c90346064c76244e786061bac03085c3034e0b3c38381a3095218c42738655072a3dba318c707032628ea273c6eb0d561c1c16784a90a5e0e547b7863108c90c0e03085c303921c1c0d18017034e043404884a903260e4c2a988f309ce430436786330edd01be20e8ac280db0bfc1f840618e0e01b41d1861100c101b635391010b9e139a00bc1c90e0e068c25487f10326063c0d385530606005c0369105026901b638381c90346064c254855306061fc4369806d063601bc1be836a80c3018446a8e1111ad139e38384a91eb60db48f9430383921c1c0d1819311e612a42a981a7072a0c0c7ad91f30e42404c30186ab0d26141c2ff8fb508c90c0e2e187f10e0e12a40e481a30326154c36981a7031e0c6c04883030dd618cc27386a48c6721047d9804f0cda19bc07c44e78e0e07240d181930952139c2a9430383921c1c0d1819311e61fc42548553034e0e5418185710c6617fa31bc4851f7118d60d681ce8c6747d423290390c63141c7da4303859e072438381a3032623cc2e184a90aa6069c0c78091250a40147e986ab0a0e49a418180f88b8741ec7b845c182d6492a2dfc6c90a7a1944384442780ba3ed421345bb812e09fc67145b9881a11122dbc01d005e04c228dc12f024e2102280c61522c913fe24884df087d13f6364870c89f307dc242912a89d3068c02a81a089a3016c02b81a48907018c1558e8e822304447d1445f84e24b8c48d906e88773c7c8f9839887cb181c6d143e38712406a1d9c10d03350e86206844886eb1354269820686db1c8480943538a6a063219cc17b25e50b961c3910285c7181c13882a2858b2d147d68b3e842b04bc10a42bf825e008a15ec63b0e150ac631f8f68851b0c4c1ba812d067109365768241849a090475186b30d6a297c3568717079a1c2a126c6af15f10906120824d0d5e1ac42e68b48849b1abc5a6824d168a1abc308868721ae2b3a126c6af0d6217245a442478412476a10ac21500450906123824d0c82090457687170d661ad41468b2714e214e4863428d8c221a1c36f8839107e204439d85dd050b11bc331424d848e1acc3588b33164a1c5c29c8f87059e093412cc657093a1572126c6b10d6a29bc3598b250a721c5c7c383d5121624347f692b2848f1ac43238af0848325ac59b422d83864742114c72507d908962b8856b0bad086e38f912f048a0faa0f0c60b097906de2b090a8830f0a14797832682df184c331414f8c1a16420a6c6112485051e0738e6e8283181c955829f0c2242ba07dce610301032e7fd8e15240a4642059c60704e217fa038c6a10d320d9a035c1630266383a015c0e70299004e1a1882f0ed64a32005c0a3003e4322004c0e91f1d001e02c91f8800b0ff432d84a30bfd000e12c8cc900060aac12d8cc6800700249888071000a03e40058cd1197e01ac6678007197630e40098cc300061d0c3b28e891c5a404426c859326b220a2005c00719764c44247848d0055000e65f80131986001c65d9311187205a4038800501f2032c004806b199e035c03c800b0006333470e87df0b2613649128e331051004e9ad800719764c4461c816900e2331c00280d71db61d0c3ca80b300263312059c0cb001201ac66785b51c0501c606580090166001c65d800501ae02fc9888c39090603dc1a98cd3197e335c243807102d233546618cc926c634c466540cb80120cfc0658cc301f6121c66a806b199e13b49a540fb800e32ec00293111872334c07b8cbf103e331a065c33f00d6333c05980071976001406b931118724c94660807119a632fc0b48edb0e861d940a584d91da101c60358ccf090e122466a8cd70b8240c2035c00719764c4424284930922334c015ccd700563352011c315067500260048258802707748244009a62230e40358cc103b6001406b800900e21d0c744822501961e540098cc72092331411380071976008c1ca9123036632f2065c06b1982076c03887431d120894004800501ae4c4461c80630282008c3fd407180d633049888c39007a001c65d800501ae4e5403c406b84aa3322009c0090026008e04580892671004e0038cbb000a32fc0d680f719a6035c06093111872018c3fd8e8f0e86000c01f807f0faa3334229872e80174c4461c803f000a035c9888c390046120c0b78078801309640038cbb199606e400280d72622310c61c4007800a035c9888c3900c6008c241800709b2002407b8cd3197e004c3e880cb00164d8407d8cc919860d5427a8ccb199e06bc15b84531895002e06580131d12001400480f719a6001c06b80c1017e4c4461c8b8100d60cfc369807119860bd47778cc50636002c15c82b719ae332c65b83cd0d4a08a427d8cce801701c466180131d1201ac19f8eef198a001400480070da6032c65f80d7262230e40318f93044a3304005824d0ff6314c0d593148197001400480f719a6001c242848726ba333a038d33b00d70024280800700d6004c3e88005001232fc07b8cd3000e136406b93111872008c22984851a46492421e8cd719a2164c9488cc505621d5c0d880ca802700242808743000a002465f80f719a6001c26c80d72622) (ReplayFast.packedGroup 6 0x232c7cc4fa391963fca2a7c8cb0a9d3c4e4658f1284e7232c13942e991960ba27cbc8cb24a9190e46586429f27232c8d74f8f919647e2319c8cb0c653dd64658f749387232c4e14f8591964722402c8cb10093e0e46591609ee7232c8f14f71919645f27b4c8cb23093d96465904285d7232c1754d2f919634ba7aec8cb1ee13d3e4658f7285e3232c17842079196081a06ac8cb01a900d646580349e9309443424f418ab60db40124f33879a3e1a371c8cb0e2a14cc7ea819713850f8e55d8979150e3d247d38ac3157a0f8c5098f3324d63d044e68a4703f20b6c1858f5722420e8c3718abe9e673ccc55c43e39f4e0f8c3078f3f15713d2655e88cf158a3d248db8a132306273455c8533032613a47484f499572466c2894f438aee46e27a0c3cd22b617ac3b94f3fa01214cc77e4f338a66328c8c48cae87c70c541f14369a3fe0da2797c315070e406a768ced51fc131d62998fd5032646046518ed118e93cae299925b20a2148a1e3c543078d3c861c585129ce738b42e248d58c761c5473987090d361a64290839511a917a67f88ec68a1318ec2998ec71dda39cc34d88d5072a496a1e3c509099a3ff41e3908b22221b0c6ad8e531b4605642f490ad0a05387693b855c8fc31c5470e43c387861f8278fc8cb0e2a4c047e98f429e2f03bc0d14f15822a3b0a786c7171ec61844795855c9e0f09c48a480b29e0748ec70a4eff870e38ba77ec8cb0326442c7fd812f1c253bee41188e09deb1dcc2f5839c825b04b428b4eef9196335c92680349ddb14cc34f86990a3e17c47634dfd994637f42f78c7a9dab232c7994ed189a6330c7634ec1824a3b02766c64724793b1e299903a9d8b08547484ec19196468a75dc8cb0402478c2bb8cd898d30f848e288e08cbb026c662414d84c6053227ed1710d221a6c38c83bd09fa1c3c32e8c688273144c365813923f642e2756c64721893a9e1c583e89d4b181c3764e91919631ec7fd826d19ad3a3e465812f23993a2e085815a9d0f47740ad4e81870a38ba6dfc4511b7d36762b38d9c842f094471741d7842e0a920e8c72507e1029e0eb80a703a1363e2288d8e9cff184c4704e7d9d121d0c91f4e61890a10da72ac255004538e635886130f5938ae3068fa69c4b1c5c8df465d8cba147a711c1b1039d34de18a8a3c98b7316c2288d369c3b182c83f4e138d46335c6edc277073d375602e91a48dff181c1388fff073a1a5c350831b03921bb437f8fe0872f0e5c35243c5878a033269fc38b00d934e611f92d49a6346f41ee44ad8c2e12b43314d258dce0fc224fc49f253238b2691c17724cd337613e8cdc95af4bec0068ad69a4302447098cd90765297e3598a5e988b2cb4907454d988a153266cc6a519af13542698034988b154c38b870a8fa731143e94cd5891219842594ae58dd20f348ad8ae50e15334e36d883910221eb413e85de99a31ffc40890bf08e642d2667c0b309463f82666c08101f1332e25b8684999306149058078998f155425c4cc584e23b023b7c1670edd330e251923898df024c6374cc181123a9265fc0e300c60abc2498e8e997b02f406884c09977398c7ec9186989745f45644357a2c20d5a621c0c708c2148c2928f710d3e180203cc03b01c205ac03c477b81160aa475847798ef61de261cc719220d2e061b98e5896bf3a9c6ae4b57841a053a5a4c561216d2d163668533118d2cce2dc85c4964f111c2814b258c8e3efa56dc4a308c91fde3fb83de826f00c400f813680bf017c7ae47ab83fe082c01a42e181ce0b843d581d4959f390497f42b3856e0acc6d442cd9c0608e4166924294df434c28f4a69822a4dca52fc6b50d5e29a227fc1ab09fd1d5e35b87568b8306ac2e0496b83924d320a8c2b702a1243604592968c7b180c31e4875805e21d2012c57d004920a634988288edb03dc3b6490b890a4e6215ec715057923ee0bd921e91ef0e1c97248f38e0e4a4a472c0d924f1235e2518d3e91ab180c9204021805a008242ec6d710b916fe38b85be916f0c7c8f448b18d66447243cc0e71f7921d600d91f090d7466c8f240218032008242ec6af1161065e2a48196820f041c8fb422d8a3a08b23edc05b1ca913fe06d81ce836706cc93f422380ce1f6c27f82231d1d1f6e3ed874d00f1216613f9280908f01642028424907b0704821483587ce1bb2419c2c90bea3f723b3c2b90ecd20be34d8ada905744cc6f748298d321a841d047f79d9a395a3f1c2d70c3a19923f0c37701991f163549098846b08d411b86568f7b1b348af831b079a3b523d6d04d0db51ea625486588f27113c3c947a58c361adc39741438c361cba09fc143027e3a123cbc6a922491e5630590c08f2715842cf406181ce01823c5c6411c060e623bec1f922411dee3bd8b590c462d723bdc6150c362d5a3bccb5b16c2184c5af47779b06353c0b48ca08edf021c03180d922ad1db624e938c8297036401c80790e861d943e8808700c606ec248878909be3a3c008814b044610fa3b5c78b0ea21e423b3c4930b363a423abc5670c4616823a9c1b1035e212a3a5c5ff0bf20b2432d472fa136198a0dbc61b036d1cae13b81ee8dc7191c3b9467180ba390409a466f8326454232acd691a7a05a463e465184c2190616582388c7f07041eb463386263752318c61b22d502de30280b68b87150c85e455f83f2)) (q (ReplayFast.packedGroup 6 0x2ca24c0c3130da20dcc11b836706d607148048e2f208225a618986d106e608dc1b586ab02ae477c7b9464ba16e192c52f8969135e27e48d886d9155e26044c74aaf933a140457f49f9862a46d47d949af94be0e1c18a8e2f236a07c436c88390ffe26bc8428b0e92d3192c80944e58de21392325d0b720122a3c880864b14a6009487c89688c97395c357864b0a02395c42187cd107e1cec54d89e121fa3812325ce5710861f3488289f90c962aba880cb0f004a265287cd101137d42de85b90f91fe5428e42187cd107e1cec16d90a311c142de8839009216d441e87c929aa20b354c54b5101948a45b452e50fda31e19846a850f98d56183c79b4fb392ce263c4b88d53132932be1198fb281f70e2c07d45bf8b7e14cc65743c58e320f1287ac31121f543ae0c98ac89fcb24947ed892098cf0e040e882f318cd06460c891189d830e1c76091fc9f6709b40f74f6985e62a2a680cf871fca3a8a532c6b30d6a29924a7c94f126a0e9c49c483184da3eca32cc49d0cb109d648c8d01031609d406a4273838e07143864105820a20c20cac031003609cc7b4826b032a0352874d2051591298e3588a629feb0c548164fdd8c121aa47fa4f139fba083c1008f12947b3dc451e4fdd866a0cf40978f8486773a3c19d4f139d1e3e1419b463f862a38bc789863f1c7d3c4e18a8e2f1fba0e6218bc3171e25439e3118d5094c71acc35a8a6294df1a6453750e18a66438251dca3b0ab943861c988c685cb084417250d58d5e1bd2862cacb0a2542f63d787b91c8518ae1d38d510c56212a18cc3870d5646d4095831905c918ae31581479c12210c3e68d51092a3f0c8c781b1028d42e6728900302ca3f0a85bc3870d560c5471791fd0402083c0928841159542be71991f6a153042c9a3509ba3fe4842537c69f0a6629bc76350999e36069a84ac0c1060d423e05181a2a11743bc098464580ae016c0d343d387a6191491850898a72157283fc2f303a141ee18d902ca0f3084c1018034a0eb149c93a41d78c1a075a839c10d073541be7478b808c671aa42b5910e82a7054c1e58364840f081c2b68632a0db45cc7ae4e4b9c9643ba1eac6cd07aa14fc386506b8c2248c2828c2f703f9413e2888577188941361db911aa09302f48e5504387920f2c06a504186260d540ad810b066d40f66a5816919390da618d8369073540ee87a80d4a07304a40c050358aa61572809c6d70a253fce36b850c9fe30edc1f64fb98636457c1e68f03a3fe0dba76ec3cd0b0d38ee8ce851e9beb0e8c2c34add876e0ddc6e04ad18d9a0f346fa87bc851b083c1464a8f870247f418a8e3b0402083c50a86ab02222b2c594851b0ae204945474acb8222450a4c0c725146925fe131929492a7133c59447b392fe3ef43d98abd11a626044ae913712a5260655d8ab91302064c27481a31dba3a4c07781d08a0320dc7068839102214048dd9016951f0c5471d8381041e38fc8fe89c7821a04c24bfcabb0f66234c4bf89789303271c55c497f8702074417f8ab903263e224bdcfaf0a251ece5478981151e0f8c7de8fb9107e1cec41c8811157a234c3d98ad112fd1ece41f873b0c0e25ec39290c10f662b2a568c6af0f451ece91e86110cca1ecc7084acb84e21a5c3498399199e3f841dc865a951f3ef455e86af11a62b2c5688a8f15ba01bc82a4acb91a63ef455d8725146a2b04547d07d0c0e09c486090930d2e1a4c1cc8ccf1ee92a361c5851695170e2c0e84a15862a0e0480d49c7a196144a4bec6112401234e469896f148e234c7de89811cae210c3e683a71c22184430d8615231e0b6c4e6897d247a25fa469cff1157a3ef452383e311a6064c35a8e571072204450a8a8f141a44dc4e38a8b07463c0c1ce845d04c609c47e88a8c9517395c41b8e0d1c22357480b8611151648f45464a15906e383441c88110f62064c0108d090a4e3fec63d8ca30d46098c22e8a3d15923f4437184e9023e232c7288a2691a72a2472b88370f72383435a83a71f3a342424a8acb142a234c62c8e5d0e72400c1a487f705be06b489f48fd82ca23f27f8cabd07c6008418a8ab903263fc210ac315042a3ffc0c78ed09fe334dc7e98ac903923bf40124fd383260c5469b8ec503922b2218cc3191fa53fb622e8fae9fb3118c2fc4fd3834e156c74a8f1b23d6375a7e7c2630c1643f27dfc72507dd3ef61f18ac69f731b6c72b86b51495192e16d918e8c93192432580d49ce739cc7df4fb78d624162385d2890e150f1669f83c49beb3aec8a94de585ce0bd406a47118d92191c38842e983160ba2572c6cd15c933b676a860099d337d4676847108da33a2676cde508f633b26faccef1bea11d46f34fb3846643e27d6c25701f52cce34f86a316653c3e2ae8f0f01a91b8e0e081a087c70f8c3718f21871a45ea371cabb0dc60f8a789c5b70675384e97388cf85fe3c4a371d14b077a3c8411444fd8a6613f21f1cabb07c6233c4bc86e31571232e4658e1298df232c6374d21919634821e2c8cb078933664658cd899af232c66b4c45919631123edc8cb0fb51eae46587aa9887232c621435791960d5a625c8cb189520f6465883c85df232c177437591960dd2088c8cb0221210646588409653232c594451b9196146a158c8cb05613a7e4658e9e800f232c0034fa9919640f27d2c8cb1f6d02ae46580aa9f33) (q (ReplayFast.packedGroup 6 0x29fe87c8a58935314e46808f0d14b123ae0128a52902b152c288462b8ba201bc652854b8dae0e3c03786df107e20342a586270c561aa4106860d0b923cdc5a982d114b2463459991ad14fd18ae037854b14a61b7c41c87ff1dca1eca313c06f14a1152e36f88390ffe1b5c2e8862703e2421452943478c2a46b46c2906123da198a037c34700de263a1a3c62b0396404c1a3806f0a961ad436c88371c1a2bfc6808b1919aa2c42315c6b500de1b6441c87b1144e394408f90130c56432c579462ba2162cd227cc3f509f1152e037898f0ba2404c3158815004a152a40ac62b0d6a01bc36c88390f62289c4c789e121fe2c24354860905f1200e72581308c5701bc31586ab0ab62bfa315c6b500de1b6441c87b10dae289c86d81f10c4f17343154347953601be35a9013068e2cac0e588030db220fc39d806f19a62052037c8031656072c1a3806f0c1a189c47589a91aa62c5c65d8ccb1c71189e13d86b510061b6441b8e0d107e1cec4068b2b03960d1c03788eb0c4d393e7f68ee896570d1c0379013102a2cac40185c90d6a1b6441f873b19a739c44c88d01133e2bb47298ee896571b5c1a3806f041a1724315864b11d718343548f37131120564b8834780de1ad480988030db220fc39d881511d6072c1a38b2b1c9e200c40a88eb03962cac6a643478dae334c6a68d53062a0d1a475c815100601bc4758b2b0b921ad436c883f0e7639c66a68e4f9aa6279c73f8b169a9b2c848738b1296571ad440186d9107e1cec809929b1d4618448cd8b2b0956198c57a48eb8dae0e3c40a86b510061b6442187cd107e2034037820d0c1a17245a982d111d61ad48c78b1716662c82475c6d719a5205635a88030db220dc7068839102201bc80988eb039620546a68aa11fea2a626a6c5111a033a8c680849d1655205635a86d9106e383441f873b101a1b5c13d8cd30c4f1ad45508a9d1182230c54c91ad1b0a41841d78627102a05ba669c60d0d523cdc28b48eb900601bc4758cd30b921ad436c88371c1a20fc39d88390f622a844e48a9d1182283c54c91ad1b0a41841d782dd06160c9c65d816f090e39c2669c8eb0d6a200c36c883f0e7620e43d89013152a3a8c29c89c9153a283c308830b064e334c7868567153123ae36b838f0d6a200c36c883f101a01bc10685c9153a2ccc54c48038ba201ba3c9c6d70bad18ae1c78d4c80df404c727806f0a970c542a5406fa026393c0e5806f0c56382442187cd1072204435a86d720b200943c9899521ce26323c9c5171f0e3a8c1d1861107ba459413e89548c572a5c012897080df393c0e586b51d363a44704883f101a1cec4c590551d8201bc31589911aa61e4c58b462b9c1220e44088fdb107e09ec32f82f70c16200c4ca862311d618aa037c6b520aa1cec406806f0f262632037c7e100dd3a6e72781cb20263a447608ec5160e3a6c8738b0e9d8b382441c87ff1dc93b0655f90e71f793a6e8cd8aee9d231ad454b86d910721ffc7728a86935326cc87389a89ca711747294e4fa026393c4c58aef21962bea727c4d90d6a1b6441c87ff210a42fc41b87b910221ec45aa8d9d80963f6c2b186b5061639440fa8731069a0fe408184cb0029353617b860b16a5335662c8b1c99970b4413192dc994b28145299183137d319e2b38e7f0c26273488e89d696ab3b9450945bf94aa18542df8a5c8c4b1aac80242858c260a1485a44358ace189421a859e8c4f159c3138d4c96a70a7c1528e0324bd06260ae818902bd2cce2b38cbb0c2638e413185a105a20a7410f925e8f27184c3c9816e832b0c5476040298052065251ed2f114792cae38b9088863333f418c47b38dae1eca10ad00904292ca68508e9095ab428477e4acba1423b12558c72119952abe0758cd490b3036442c4a158d3e28520e9c0e903a518de07086368ea71a743a94a698e3e4aa243ac03110e91cce1f18ad487ab1c5c1ea437b86ba29a2111c491044504fe032813e8213042492e421b86f6086a033c0670e652a0e9098f968907038c241411d894e047253cc313261113e622984f88b770b442dd4a6581ce4d4a004c1b1001128562098e9a934f181c96f457f857232920e9c1b103a5159635e8d9c883310642b2857e934712bc702498184a207424a6c69b1665072e0e5894d0b9a26041c3901b11ee1a744c48753130d26060e5894d11ee26047b489889303072c123894d11ee192a4a6c1cb0412008c18a90090d561b5c4a682bf1063049c28d88310a2525360e585c90b9a091c50a894c83df08cc0f74831959620c4594494d862a1b5c3d9864b2026152c4c48991131e3a8c2b1861121ad21ae97b913c88871b3c35084431f091d4e35190e124b5072e2e481ca8c973ecc4c84629881248620e5c5cd0395152e4c5886b15dd0d1e4ca886b15f1072e1a381cb19fa192c4c843c58a960f121a3c1cb070e192c7938a650db220e43ff83151c5e46d40f88aaf134d072e4c0864b0b2642dc79381cb18ce268a0e5ca830db220e44088fe510861f3441b87b9132200945aa8b5314f22ac44a68b2b1aa23f0c1d3918f028a18a43a981cb1c9e43d41a34a8fa0122a3a793c64b13462644865802516812abe8428b18934714444d149f98ae646e2325d0b70c961b44189823706e60d9c1d189f919fa26546c2898e93f326043254443888617124d7cf27099a) (ReplayFast.packedGroup 6 0x268e231841491ef107458644cf841e419a220c06f0ef22d6c5598f9d14f904c610b83151c5e083c22092051c5e083c8fe813121a2261a220c31523fa271c56443eb80de264a1e0c06f13490efe069909487073e7c2814381959203449028b2686e3268c636433d819e02f4183419b83362b2219bd1fb1e320e6a178c3a3131626444c68eb513290b0684b8c4483cf15dc66981e70cb5085e6de8216852f0144041804f0679085e1c08989042e0a5c09588f721310a5e8048f13003e00c470b8217070643b404180bf05fe0fc41f486e90e3238bc0d182090a222a3c1ca8ed50009085e1c183811aa6085c1608229077e0f040e8907d06e2049c189922f0d56430410382f1052e3c4c5998b2d01aa15dc29b8c8324550b0610b8d53245e33f428b82511949085e6a98383042e0e0411481d10e4a41f435582f1070a354c1c0821703a208a416083830a0e41f47898b33066e00c426780d51cce056429b844118ad0cde6a98381042e074411482c10706141c83e8f13166600c426780d502b214dc220922b0a063a7c34c8421223d085e80482171aa623dc10b8d5307023c4c10482f300660faa10bd1b30702085c19b872307e10cde6a98381062a0cdc0978127066a40241c186ab1b8e1b146d18d2f099e1a942bb860e9b8f1aac2eb89531e250fae1f585169a9b3db46a64dc58b6a0982221c1750a0504b609684428cfb1b3c42085c485e319f4178922a8a77240425c42f18a7614dc1784d598b4e4c1a088c6cf02620444845810b0b4e140a6a6c5711b8e254c01a474ba1ca1d2a4c0c45508a6374a33cc67912010e0e1c1898104ba32924c0c3810706354c28681d1049e440c2894385839238721c1cd4d07060e144c08e808707354c6a6871f0706143a6a6cd530a1a1c94289838382560e0a676d27719d931868ff836498bf16bc13048739c5a3562430cd4d18f9194662f865110c23182436c87310d936fe05b85d69b7b085c1c081d0842f0e0410b4d9d905625e21f5c71f0b9e0faa6a9cd53070238ba676c4bd093a3a7c0638cec9ab3417c3004d53870209440e889889a9b36cc2298db6800b00142fd4cd599a63884002857703cd334e2fd85fd012a3b52652c3850e3e0fc21c1c383194a0fb2665c0d901c2336a4d1c9a31afd323e6e88dcf08a23232640cc8f190132ae018801f026116e62d885b8990b1aac804831519b1320e307890099033214640844f1905329619b837b0301323e647845508a636f2647cdbf1b89319e01d80390005297e647844f192121ce4398a5e96a703840ea4b35991232c42ed8caa8ca311542288d5887d719441f54b338e4a01b24d4c6150e5d20ae41589a9229e3272595c1db0ed64b02570d02f20be444256cc5d307c5297e56c8ae0935344b42278c96934711546bc48eb866a0cdc02d8e2690db21b456f464ba2521b6a313c1931c2a13a466b4619879a2d122dfc6cd1d8d132662390751bfd0b961f18a1a80df01bc1728a5680df132403785070b7d185e0f8828a8b7f0b944b386170ba20b942648617148a293c30c8a4d14b226fc35982db1c7216fc3d646198d5218342ad8f3714be297436d883f0e7629643138a468c2f185c1728a528c2f01bc264850705ca29343599055083a291a264ca5105cb185c172806f131e04ac264461785ca289c18586b51cbe047c4c784c9a2162bca263c093011e0a8a150c60b0126023c94582a085cb131c26482e48a03107454344c98a0e01ba263c9890a22262403788f7144213242e88e5d03e2183447542eb9eee0bac95380d485cb131c4d185010c2e1ad4172864b0c322642263c5d10a02131c35a806f131641640f88efe9347131c797806e8a03131c037812b034240cc0d385011e360e1c0c0498584223bfa30bc6170c5714444c446179312140603788f7098f14047f984c70d6a0b9431589910c96185c30cc979130e14cc36d883f0e76319c4c68f630c2239a230bc64b0e2e1e5a280c4c70d6a0b9436d883f0e7614042e886171452284c4d189b88c2f0b942638ff30a021744354860d1e6e28a46a98a2c8a033fcc03784c70d6a0b9436d88390f62058c728811f0ba226144d48b2b0d6a1b6c41b87b906160d3442187cd107e1cec41c879d200e0f8447082db1c0a03a430c86170a021ce2595c6b50db620e43d88e51023e29fe88589d89353442c57a49858d6a1b6c41c87b11ca2047c354860d03423cdc2e48d4d1aa6064c57c48eb8b922c0457e88eb21ee32ea475cafd1c722c0240ac985131a10cc4bc462b8ba2131e037862b12be058c263898a8ec7098c65d462b8c56288c31586b50db620e43ff8b548c5701bc35a86db10721ec4728811f02c6131c8858aee89932bec03781631442131e35a905920aa012c36d883910223f6c2b188370f721ec41858e5103ea1cc41a68d9d098e13243b146278c2a39a200cc019005a108a172c2e512e1152e2998f6285cb01bc74882e50a96442c549454b8d6a1b6c08f88390f6239445074501874a3d1a14fc87503262372037c06f14ae01bc4b3806f2026152c0e586270c560a7c6808a7e853f18ac809854b0c4e072c0378d011c7a20e4408850104121834717825b053e098c52c918714a914066808e3d231a2964529850114b918ae2a586270c5601bc2e888ea8c571aac2ad454b80de404c2a5862b102a1b7c41f873b1352)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4e2173d00913120b9c5598f12870315dc3648647081a08fc77b42e79caa262408886ab20120c5409781271daa2bb4119cfd50326232c352411182560e241198831042e01bc80485b70466082401181110c160bdc1528055106211041e080a122e62ac2119c1110ba2044411982e70a221aac0958389042e3d0431f42e7842e1aac11981110c06401417343178d560db44c44233842e04ac1c38111071209541c083c100460c54655831704660ecc233897a878304ac1c48217070e04441c083c08767454439783b290530e7c97b83b28f8b22e448a84551b1d1cbe067827925ed11062e6811087031aac1b6851685cf21cc5764111936604441088023062a04ac1c48217105201bc1c08ab516c22a045ae83fd0ef22d647ce8567109e2044220917505cd11067ce88570f9a213c40883a716ba27fc2ef826307ba0e7c13e827f1362067466f4381842e20a4037812b07122c8c414821700de04ac1c48381201216dc10b812b071220a44ad8381136601bc3bc84410e5e0e8c1d38d3714e91cbe10b806f07121cba220c06f14fa11044fd83a722190e061c08829042e01bc095838913690e06088821100460c5410b882902560e1c1c489b30702017403789c707360e7c1d18263135635744278811230e26b21c0c829042e01bc095838912b625b40888211004604ac1c38cab1052085c1c489b312b60c543e2825b13a6053c0eb869f0d3201544e383810a25274e037877913561cbe35b8d5d0e5e214c39d88e1095e274a4d5c06f135526ce2e4811092b7085c095882900de0e2454f482982560e244ad8b1f12b6085c41489b310e62d32414c21702560e1c08885e7042215ac18a882912b62b4c4398af495a7008c02e831515aa2b4c7084ad5804601743088cff1c823e3a4adc1110bce084401182170ad60c5441488310b9204ac1c4838712b62c8c10b812b07120e1c08885c90bce084441880230ad60c54414895b15aa2c9c59688e1104238347ce8a5a965b085c0958389022217242f388310422008c2b5831510520e1c4ad8ad5164e274c4fd89c518b2421c4294b2780ba184430d8cff1f1e049c4d54ad5842e04ac1c48387022217242f382111062008c2b583151052256c54f4ad38746271c1cd495b80ba463436d883f10861cec3e68ad31542256c7c78cff0c222384735495b862a049c086839b0746256a569d18d0db620dc706883f0e762b4c56a88e11f3a39a44de4ad5a31a2b4c36d88430f9a017418a86110c3633fc7c7810d07360e8c1ee82db13bd2b4e02e831525c22b4c70883a30736043401a8cab151e2a4a569c61b153125b61d3896c85cf08240118315042e21ac1cf80bf05ce0a7451dc19d1d6d26be976866492b70f7416d895a92a7263430d899090e70c540c990e915a920c618a8217041209c40fe82e710d520a63958277045e21aa3e2d1fb15921e2e0e2839a8dab463436d88371c1a26344c8897118b2259a31fc06f161916de7e98af68aeb15d4657419ba0123a3c2b8819a822304ac1c481110bad14568088f3b0bf10cde414887282230cdc10480230256044419b8209071204bc19783870d56402441843378a2a04440958217066e0e241c38127025e0cbc355806f0a2600944d78b42866f0cdc28ace5502550cde088812b065e0ccc1c48387049204bc2b886ab20121cac86243198d562402119c0d304ea33da0cdc2330e5504460958255004604ac1248319042e0e241c385130b6e0cbc3559009066e356428a819b00360434874811083371b3c31f869f0a064814297819a8c7f1b3c3529063099a48540cd4515865e144c36786ab0ae21a9483184cd0c22264c4b98a4f1aa2265218cc12b07120e1c28b41318af204c214bc5d30841079e018851482633b540f3809319a504ae10b86ab02622c9c095836d0ab618fc355836d017e1c843e28319042e01bc21082970baa3d446eb851309da3d044158ad2829719bc57b412b82560c547178b270422406c0a58c730bad052e18a91fd0262407419b8217164e40247898a8f02962cb4599871d1476254c4fb8275070a12f481a414b826247f471790091e262a3c095831504021e2c80e8337042e2c9c10886ab07460e6c1cc819d165a2ccc38e8fa70daa28ec2f7825118ae052c5add02f209615720a5c421127624dc647882b21560f6c2aa8d8116b631b46bd814b19b5315e5938131062a40748fe871d14760cdc717821108420e8c1cd819d19d2155464f87770de22be25adcc5b1a692cce18a8131203a144a596ce2f02562c9c10885050bad28ee14b92f31475254e1cd819d192a35dc6a2927d19cd04ae4a981310b9e144c0958fad2205254e09886ab20120c5471791fd1e26083c0938952964f04c480483151e26406c2888ab395da2a3e0c984d308c614924d2c395034509d6069903e81f30c54804839b04ea067407c46d5873217ac37646798ac2167c8108580882b10547228e648bcf084405b4307817e030432d41e787fa3b542f985e7018a079a161c2c3060d10565908d9f163904c64c48415062a1aac8048131032a10342d885070a161b5220ac131131210544c28e2f0d56095c21086791b39105609889890a1638bc12b8131130a262479784cf2012065418a82170d56175c2b98421006200cc5478415134a240493b860f08c6066a547ccd7033649dc4d2c4211b39) (ReplayFast.packedGroup 6 0xafe4d3805905c5083e2e485d1041e1b544ca420f841e2622146cb1315d210cc561420f80de02dc20b8991051a3a8c3088c3f041d0a3653186d9107e1f744bc84af102a115a108c28319d5083e73489cd11c225ba104c1790689080672b88371c1a261c4c78e3b1319041e0dd8106824b18142b5812483df3e8c66c419b8c8e490a0ccd2e1025d065624e849b0e1d052e30587050e0e3c7a097c64f0c9a0352096ceef0dfa0bc2088c60b05d503e634f85f8804703e4804831500460dcc3688237222639648ed810b12d204ba011c0f90b9e04440a58315201203e4355851313f204b40ca82090aea3a3c01141958d5603e418a81110296144c4fc9009025a065401182bf0336146c747851103de3e1c29c8717072a423c2ae4195a0120954789414b81f21b2418a90090d560e1c7978195236a133c71791fd006615cc1c08c85076504be0ba91c28257324c4c08a5e824f133483441258332164207cc6ab024a0a3480483151c5e47f4789901b236a0804107812701f204bc09583170a0a413a097c0f9051a04947178211040207c418a90091e261aac2ea82570d863b2c20687130c4e10841f18af515e22bbc41590230956331c3ff87091046486a07cc0f9024a0c5480d8e2f04020a340a5828d024a03e40978af6866b350c32b42e785ce068a199c5d516050c5e363823f23850b9e78d829904c10a364c4828d01f20494717812b05ce264a146c1251c5e083c80482010666335c10891fd062a1aac14690690d96150c19a8803062e15ea19ac5430d96083c18a90090d56434475d428d86660494717820f0422080409685d50d862b8412b842107c63214537828c86670ccc19a81251c5e04b4095898905cf142c1734335824a47f47178201041e0c5480d83b3025a20a410886ab0baa2b8412b842107c60a3436187130a16422c2f686ec866704b42828988865f23844ab42ef91ee2b12173c6c7062623ac5a7428d897220aa123c6cd07aa4c0417780d5096e3332119c3c10069072e1cc88050ab904961b98111071203e40e5812505ce2c0a0e5c1cb06e604441c480f9024a340458141cb84aa0dcc08886ab048e3954197900903960afc0938ed50465091e1c480f915ed075e2fd85fd0aee11920e5c389025b03e44c941258712072a07cc0f903ae42941048335042e091c0378607022204942b886c90c8e420c36b828d048a39cc751812c851b03e41048217048e01bc30381250b92420c08885cd11a6075c19a90a50c8e2c942b886c9054a4b2442380551f0a102c2e2824b1055075e07c8217048e01bc3038111024a191c9558b250ae21b2432382491ce63bdc70f849f0a86329c388412581f2091c08887e10f2603e410481251c5e085c07c824700de179c08886ab04b60cbc0eb8629201e33fc37d8796824b03e4104802281f3049410891db01f107de01e81f681f30494108821700de17442b586050bce044435583151c5e2614011825b0492097c02e872b1c8248847d08f8f1e6e33fc25c864d0e0603e20e5c3870a25066620484d6824b04942e68199051a0ccc0e5812506ce1b4c8a983c9062638bc100872f23fa38fc0868cfd0a221c84402855d1da62d3a1b3c1cb051a0ccc0cc86d323fa38bc1898e3f021a40241078201006a1aac86e83b31f5e26220ccc1cb051a0ccc7178201041e07c4092930b10ba0d9c577885d0db220e441b88111c1a0d9c5838b0f11d2066458443678db220e43ff905920462c4218bc40f08850b9e312866b1d450b06630839a83970ccc14682e703960d9c18b820f04020c4c35586d305820dac2bb815720123dca18bc31720250ac615885fa8783335c4d14317851a33f418b812486cf08fc0e542f199a6024c76a8fd900690b9e092828d06664c2a146c125042e1aac088806f0c761c5430181cb1e92240417341cb866638ba097d009151e3c4a092c3c106260ccc0928cfd066a04bc368823722260d9c0e29041201225a2097c3c106260ccc0928335040207c45c0812f024e33f410b86ab201241bc14682f1004a19bc0e5883f0e762d0454b89ed058a2382178ced5151e311442e86d910722bbc3ff902315e10a3636691e722be0f347a1909a8397395c7318b508333335c264412587820c4c1998125033208dc47591128333066409283c106260ccc71791fd14f207c408682f10735066619983c1024a1ef48af819914f104961e0831306661aac14690091c5e47f40ca8201024a16dc2e586d1217608dc6e081cb1082103469088cb074617143088e111335172e10b833307820a348fe81250b6e38bc10081f12012065418986ab0c7e172c1d982630aee311442e86d910721e744b98957050e266231fc3c1051a40241998e2f23fa04942db81f106261aac31f86d30a0e3aec4cf899d1f6e268231fc85d13161b6441c87ff204626322dbce2f20120c4c3558ad08883186c47043c18222085c03786ab062a4024199863f1e2638bc1c082010782083c22085b715dd18fe10b8111066638bc100806f078240241078441130d0f0610b82e700dd0cce1b9821700de1b5c35582e706da044417383c11e7e395457783c10222085c19985b79526293c57a8e09107e1cec57880bb13b211e47024333a01204bc0938ed506660c5435586c90c8e066c20682491ded110629990d11ddd0f0608882e70e2e0e1c4c385331d5a)) (q (ReplayFast.packedGroup 6 0x25e20a0ce57107e1cec2ec905103fa26440a082d10c610bae8c189c8817726241a080bb00460bac2c9806f1322259c4b8895f130e221435a86db106e210c70687b90f9a103c4ca86470a95103e72e830b1aa2400c8c783a71a12390c30f81bb1d923f9a05dc0270f66107405d898c8767039c47e43418b9a0d04175806f20a2008c175806f004e0ecc28489612306255a1d9d18d05310d06175806f20a217340118e5710721ffc1a09137076627321a0c34112c5103630180cf058e0ac2175c2eb1311101e20e8abe87f3107449d43c5804e262a1e0c61b11610a6614c8ff68767395c41c87ff226e2d244ac434196922572175c02713160bac1e083b306810f061bb8725076e3f5a1a0c2eb245e257a175c02706823da4175898b0767460c4aa4341804e0ecc4c580230dae257c43381f503f6259c4c786b50616158c36d867b20aa20e441b8811105a1ee47ed810307f20d3400a834109950ece013898b05d6460c4aa82f303f904e62998138816f15f405b43af8d7a10d21d6c4a31429088e0dd82228713024481d410980ca04221c3c38b07890e160118f3c870303a43df4373864641ca197c6cd1f710ba6374838485cf428477742e58182310a14cc7ff05ca157c14c42e594822d24172429993fa2d244ea4259883a02ea100c60703fa0b8c6d2808f013a08047ba8ccf0d423b540c78ffe8283263c4c8898d04e20502100c2711e0e0e7491684a305d1001630382711fc24bdc32480048197460c4f340b7883a3ef2013c5c9016e009c06586d715da145c36b85c30a19009e36b80b702de009c2e882010e4e1e5c28842018dae1744302816f016e0a62092c71704b21c2205bc201019602dc2e8871702490afe18d8f030735080619786d70a2605bc01380210402032c15f814f0ade15b41c08373024600d215fc027016e0804065831b02de008417385d1065e217436d883f0fba105c15f8af085cf064c927839f029e09b418b8dd519ad08060b780b7004e032c011831b04020c6c43a8587032619bc1e583c91f02007481b8d8703d2068409a837d05cd0dce306809d09d20a8c152839504b60dca1c0c1a1034e063c04e8fa2865f009c86580cb063602dc100caf90dbe20dc706883910222bc48168af2816f1aa43028f370c0a009c48d856b0ba20cbc05b80231c820804903874b22fe069a197c6050d523cdc283885d004e15ac2e880b70c0a05bc065891b0dbe20fc39d851506fa08045498af115ea2be48008ee70c3612ac3d688e107b6273c1078c40857f2bd455c8e0115c50806547921922150496366831b079a438c38582c90731009e06582cd024a21742e886db107e1cec41c8811004e263c4c88285131904962e88381004f02dc15f8989004e0cbc09280cb131e26344c386df0c3220e441f8837132a20444068e0d0636188c3ab8c470de6384410f845d0a4e0e8c10085230d363c0a013c125004e0e064c4898f132226347278986804f26240928023130e14bc0138fae859b0b344c4432f93120cbc16680ca865f26242e88386824b26240658125079a17441c0816f024a174406583cd063615ac35490c30dbe20fc39d8971132226544a9832e870f141c1c041258196174405b8e410ad61814354831b070e1b347998124870f0e0418d86d321861a943a580d11c160e6a092cb4502490e0642e86d9107e1cec4c88979132a2634257916885831b4c16042cd8c32261a0b7c2cd05e605ba1b9c591048a01c218bc525231614820b7c2cd02de032c8139177206e15bc2c883770dd23fc2166c0cb045f0ddc1db83e8841f05ec84c419595ea2be47738af082df032c096816f259a2bb20b7c989025b181418b40cb819629440658a4f025a1744065819514ae14cc90b84ab0dbe20fc39d8a591e1a05bc52a4195819604b403787250ba2296452e8a3514ad04b60658a5101960dcc52740cb832a2bb4065820f025a01bc3068da50326493c0a78dd50846101c541412d841e246c065c195019617240378fdd0d6a1b6c41c883f10221cec5808aff050a2bf2065c22f019602dc9708605041e1aa481b8e410dda064c6ea812c819718140ca86d70ba2032c14cc7270d521bb2065c6050d5238dc065822f832a2bb2065c20f0ba2065435486050dda02dc9708193151e37547b88a3d1196032c1178d4d1e960f9c16681a31e3609820cac195041e183435490c1123601ba0cac20f0d6a1b6441c87b1070201bc1c38299228e065214cc0230532287a0cac1a10e4a0ef461c818b1c2614f40ca922a870f083c1c0806f0e4a174435a86d900460a6457a838710721ec4728811f15f2068451a8a76870f28e4513429980460e04107806f05320c5a1c0c6a90c0a3cdc1c0422f8ad61cac2e4822e8703181435490c10ba20dcc57a86b50db220dc7068a9315f231642e48af086e7181410786a925c202dc8608193151e3cdc6ea88cb06a6312a14cc51110ea064c46e81a309d20a6488a81d086cf28d450d43458c1a0c5e35490c0841f174410742eb8046257a107c9891322083c17580230dae0c5c4af899512ce263c4bc86af1cae46b46c48d850c2a0c2c41c883f106e0b441d183ad075e204439d87b91d4e0bf42568663069a12c41a091aa862f083c27e8986845f18142b58e03059a08bc00242eb9312181435490c1041d0b8615683db05c1083e03780b7041e) (ReplayFast.packedGroup 6 0x126c0538229097d029e83e8f4e80ff029c03f838b04ba31b2053c07f0716029c12e8c9901cb41f407d40a7814e01fc1bc838b02c60bfc176830107b210f4115927b01ca1f5c3ec87851cf60d7c73b81af04ba3252115c25d1942166c1228c7c81cb072418082ed05fe0e2c1bc80a7087a0fec03f816307b249ec3eb87d90f0a39ec115835f1cee06b412e80e518b90d7e64e8df70486093c6db90f11b3508ae0b1833f045639dc64e8df704861d9c6db422b867e02c40d6822b04ba31741af8c7c887b10f422bcf5d011e005a21ec43d095203341f687a90dd23db43248f6f0386068c274828e887b40947ad80cc81f70e2c17982ff094a10f446740e589e203ea053c07f06f20e2c7cd407f82c60e2c072807f0e921e141ec80a707160de46be838b08ae1b3c238857f0daa12a4467808f19b51b561c58d828aff0e2c22b80e50d9e11c42bf8d7b19b6129404788ce8aff0e2c2bf82451ad103ee7b380fa8d9f0e2c6bf445780e60e2c17982ff087b070c0e3903923a9039607080e51afd0de617982ff012a128446781c31f110d96038851085833dac21e8deb0b3636c20a9c0ab09521572038c3b706ee08a44c492cd078641340a9837715ba0edc1f683e90dd20b441b282c110ba1b6c41f873b048a01c42fc86110cca2cda160c31b06ee0edc16083e886cb086c4c492cd16710b061bc845682a708bc122822f05820ddc18d8d931bf60edc0a942c1a59a3fbc3928aec82a70b041b281531d7211844674457848a0b061db831b0582115a365c1c91ec919ee1ce839b0bde4bba33ac3a314d119ae32e8e5c8ccf083401345dd8abe3bea237c66708de177232ec1f1004d196650181f91379193e10c8205006919362cd849321f5191e1558cf88c7f3e44903463d834e068c08692688c5307147454625819601ba311c0231441182e2e886450b61134626885b183c6008c10e45599ffe1a84059435386a643aa14dce95053615622d3c673197916262298dde89e703743bd44a799b24392113c0eb1e3a39ba08ecd7f01ca076c0118bc9016a360c15c811d0b26169c2d882271d121d0c76d81630b1213d474380d11f9104764fa84f31afe03940f8802300c601cc81890111b0235f4243808d023a129c4fa84f51a6616240dd8e6c894f35fc2368d78823b087c13082a70572360c25386751e76388408e837115b1162607280731792052476d8d7902c6383c213805d0b1249422fec7650fa2137c24892f90f1117b601f807b244e03846b745e7816e1cca2e5c44b089203047d845c398ca358c2298d608b6f018c0348c988b0312542498df08ae70aac2b9457b927a2544219894a8aef13241304575893a196a2b9c76b19f115be017801b0439152e6d984911b71150e10d85128a730aac3ac451b9322265430d898c8a2b47fc0d14335866a44421a3c71f068d091e1e982468a07480c66a44ad8da212b21e5c6b70d722b9a1e4c4eb1ec10ac618d82f70c1633147ef8fff04e2026c1e585030561001618d8fdf099e3ffc1e48503000a0bd432e45038aee063c76a87ab013a0b8a10dc31b076e086a273c31b1fbd135e51081f913b50b0e18382c2899f0c6c1e68fde8993016c10e44ada226042c8e1449f8d5e2a8a232c26f05cd115e1db8c52846300bc18e82312385110e0c7839e886b079401a40cb8046032a173cd5b05cd0d1e179829987160fc2100c4731fa1065617982fa8197032c61c825b22f5032e0658b05086a065417980cb0532395c41b87b91c1a20e43ff86af04f60f141ec8a5106160d3458083470c0e4bac10082710886111e0f883a309ce16021a3ce57106e383441f873b11be0d1c57f44439cae20e43ff8607040209c491681f121260e74811818b0c922bf221ac0cb144106560658194869f064c7fd84e911950656510918313b5032e14c83c501960bcc7df83a31ed20ee40ca852710960d3c14f8af8869f41f430390cf04e21a5c3499093000906561e280cb05e63efc7b483b9053215f43d981d1081a0e8c36b922b09560d3c289829f0cb2065436f8383107e10b43ee841d08ad10360b9865303410e0e36785030d3e0924831434f8c0e433c1388cc50d264b242ff40cb819600941e240cb869e0bfc1e2907d05da3e240c580d5031e0a642be87b308420e0c11483950196141c10780fb025233b491584a51055032e1d183c50dae032c2898e110a6e1844206438384b60d3e5458fbf03a20ee41dd83a3078a41f439286d70196384442585130c22149c829922b081a03040788f0f034605cc7da8395069e1a7c34c85710705103691583b9077641f47ba8f891d3e12641ca91fb196a180214cc6d70532478428b429985320c0417dc3bd1f7d0a6621a83c5081a15f414c82a105f63efc7a083bb07721a5c402878724561734836440d8afa0f1414c82a10dae103421ad1e1253510362e691e10c160bec3918fbf0ab61a5434886930c7a10346d2809b2411103620680d51f161b8c0e48fb5088e140c2894299878a0a6401240cb819628b214cc3c523c21b5c18085cd231a0a6428b8fbf12fa10d214cc57d053110d630190050d263efc2fd8ab1072a3e22166c1f10599103e138886a878b008c05d81f110ce257a05dc0bb07890d0631d8ea2859b3f7c72d81fc82830e8c8a040bb804602ec166895f132a460c72b895510721ffc0a0898f1dca))) (q (q (ReplayFast.packedGroup 6 0x603187e70fca1d1c004800100f5049e70f837100fa36dc06b8be909662abc32f8dbb0b5a434c2268127060d0e1e03e8db71b72121c06b80c1010e0e1c69e806503761d743fc846588f636c429484d91f910e1e1c38d68884b02d46dd4387870e1364212443d88e236d2212c07d1b6e030423d8fc91b610e1e6dc81b1010e01f46db848701ae46ac1b884f511a10dc61b880d701822fa41c38db9084a36c470d84031f92356426c84f51a7a06ec1998d690caa115c683805d0879115e7419228887b02e47b8442580fa36dc22a8c7d07cb03b41e3c47b19c10e1e03e8db706e231ac9528db106f311b46da437180fa36dc4308db301da113c67081ed1b610d966af8d3d02ee0c0a199c07d1b6e03b40f68ce0858305dc69e4267880a330c23384251b5217642c782671b2107b60298471201a36d20abccc31b5101f607880f519c231f403e8f7f01ae35a40ab8dbb00fa3af40d881af035a36e46d78d3d09e225aa07bc1751d1501f607a8c7d00c603c46708039010e35a407b8dab017a02e45f481630caa05ac1158d071d16042c26c84f509e236cc2a58db903620b0403e87430e8e1f4453284f31ed610dc6d78da91b620fcc1e481ed00ba00d2160c0f518fa35a432a80bd02c605ac6838e8b09ea042c15cd0ab0046481a0abc0f518fa03c467080391ad2035c0ab82c11b720ccc85582b900f60d1e0b1865502d613c48548d0685730ccc6d98493058236e407b8dab055e03d463e806301e233840438d6901ae1d0c15c87fb0356357a199c2c11b72055c6d880f119c213b4198ce2d05cf11d46da42c182ae03dc6d582af0c2203d463e806301e2338401c80871ad2035c05e84950362322c7578747058242ac76b80f5018202f40b187a70ca90b0663e8d6911ca058c32a816b1a0e3a2c26c84f5058236ca15cc7450ea21d0c07b8dab01ea31f403180f119c2021c6b482b914ca36bc42c83951b510ae6249848f1b6643646da4157857236cc24980f71b560abc07a8c7d00c603c46708039010e35a406b80bd02ae0b9c64587471dae01e40b186551d16341a173cd69036206bc0d581ad1b7236bc6af8d3d0aaa40cc1e6904882af35a40ab81b1035a36e42788d3c82af0ae46d9849301ee36ac15780f518fa018c0788ce10072021c6b480d7017a02e45f48c8b0eaa1d1c3a88ed700f2058c32a822b0f22341c27584f702ae36440f28fa90662481a15cc0f71b560abc07a8c7d01e2338401c80871ad2035c3ef8c6b09ea36e432a849503623b5a115cd6918fa19540b58ef31a0d063615c8a9515da06344c4802314420d1c528833316020b6c115819305ce2c0c353836520e23d5c58283a30e263bd4376436585ce2c0c011818d04f6135c1bc42e780460b9c51043338666008c510818d2306174457d43478046288415c8a9515da06344c482e71606175458082db068e2bec2af87c71bea0f721a3c02314420d1c173caed031a262436b918305ce2bec41c80270f6207c4196835f823e442a15cc18d04f626241b2802314420ae40658a510cd62bea15cc62305720d1e2e98b0285732bec15c8da316050ae6581818d03f22bb44c4822b0c062c040c9867b07460ef45828eb50b9e2bf2115c18d04f618aa0c6c18d13122bb44ed822b05720f1c1a3850e85732c14115842b16020f9457f86150572294435d871f0f2e2bec1ec8a690746085215cc21b04572c0c5768989259a032c5288afb004e008c0f88e5d144106364c4818d13b62c0c57682b905ce20dc7068edd0b0e09b458283a315fe1abc42590170a4e2c047fd8ca3159608aa173c6df16050ae6576818d1606276c4c4806f04db064c13882b8831b276c576835f031907fe0c9831b12360e7c43a924f04da07bc10c8dd5029d06365808abb0b9e06340ff841515fe2bf42b385d321ae2bea0ffc5cf031a1c4c57f8b0115fa1e5c309856715f6435c1f1418d86e21a9c2e98ea50e26173c4c48387031a103c10581ff05cd103e30382a51e460274232418d9e52008c4c482d1031a131457d8b0114a228845828afd0d760c2c30d85610fd5063628f818d08c237921c3c52715f62c045828afd098639d442787ff08f244d21b8c6a713120dc475287131e5200121bcc5d315f50dc635386c713123de40c9831b073e09b492784e919b10d7e21589da86033d94637854c8333196c0cc865685731bfc63d422ba54631ea10ad01710a61cec6b891d9135e26a2107c377203d07362078fdf059e08520b7c0e11e8d04762c7842081f71afc35b8a8481cb034425d855b24ed03360bd9206814f008c509407f81163df200cc38b05fe0c0403f80a700320944122825d06e231046b38c6d023a35a200cc2f3041e0bfc066845701ca0e2c18082ff00fe029c128882b06f208ac96d80190842174c2c585c902de33fc8608779070e1432066c30105fe0e2c03f80a702c60f640668481094a12a407d806301c20ae40d781cd1d9e1dfc00087fb057608aa15cc0fb019a12941c5830105fe01fc05385891bc103ee1c58c95019a12941ec838b06f212a415c80e902c606bc73b877f0b6e328464d80fb1f950ae61c5830105fe029c64e40fb85720aec1228c7e819b0c0417682ff071601fc05383ed019a08a42a781c3038e1c7c28684d9018603ec0b185c31a224272115cdf71942114c6f9407f87160bfc180807f014f) (ReplayFast.packedGroup 6 0x2440858be91d961f6c717808723fe13640df810b00c60004903800f1b623dac7578eb108f60a9c74f8db6800f0c6c003400f8216481c6d88073215613d41984007800e3384039815702d6341c32a810b02c649647ca84d91b66152c15c800e8023008c09a400f801e01746d8400f87ea3c2c21b400780e6055c6dc81b102d6341c32a810b01c2018c0b18017038a06fc6af800724b23e542a58db309b202246d78055011e003c0f5803507e6004421b8eaf1d620ab48328daa802300045f4886121560394654400f9b6602246d482b3036a4d3c3ad8011001e3abc3cd8265086e09ec4308ca92155001e02a810b000d005e02a86550216058c1158007862604d2000c0b119c203bc6d580ed18fa001c6dc8d69036201f46db848706e2035c00b87830f0a1d1c4868da9000217b4943807b1b62364401b80ac800300040588ce101da02f40b1831b0455005e0588ce1002e03bc6d580ed000e36e46b481b100fa36dc00080d7017a074c0e783db02c636bc1ae822a802f35a407680d71a7a195431a87830e8e07b2003c0071b6201f46db83e5000e36c400081271ad204641b8807d01ae31f41338ebd0bd9001e00081271ad204641b8807d1b6e035c0038c7d01e603b46d58ce1010e31ac6d98069090a02040668d07033e01040d980990e9e07dc3fd8daf055e005c6dd4081800e31f4079812700020dc40b0837b1a7a043c040892882c336ac6b48daf07d23be208cc1af035a36bc1bd8d3c801317046af40079ad2058469e81ad00e6099c031800100fa36dc06b8c6b1b66121400480ef1b5607543a3877b1b5207ac18e808d011236d46af8119000d0c7600080731ad231ac6d9800901de36ac03181611a7a06b403e8db7090a035c13381d50e8e1dec6d4831d072236ba18ec0731ad231ac6d9800901de36ac03e8db7090a099c0318a650e8607b20b0c07304ce018c6b4812700020dc403e8db701ae02f41bd811502c236bc18e83331a0e00ec635807b1b661d0c242800901de001c6d58db5011a2992199c001024e04540ba934684cf049c00086a10d3a02f45f481631d0e19520d9c0010d421a743518be904fe099a093c333036636c4076812719c10cce26c81b31b6201f46db8c7d09da36cc01f84f8836701f46db81b3090a31ac6d94267872e36a20f6cc7d03ab0dc476f41b389b2000403e8db703aa13b42788db31a7a043c1998c7d1a5638cc0d983931abd043e000810f03da35a2087c163000231f40b38d07021e017602e8315026907566b48daf09b200041b880d7035e075463e80f31b560ab427684f11b6634f456b81ed82ca341c066c023021e03320eac07d1b6e13b41338db28003075467080011b62049e03e847b1b6d000600081d519c201f40f68db6800300040ea81271b6635a4004cce118fa01f46db800902ae1e0c23d8db1060f13fc2388d5f22c636d20eac00106e203b463e8d6902ae3b7c03e8db7024e36cc242837101ae1d0c3a687e903aa12ca133c4d909e218dc69e41d58fa2000409380ed02ae07546d88d6901de36ac63e807d1b6e36cc242806906e2197c3308dbb03ee36bc7ad85931de2403c6da41f787460f6c53283e9117d07566b480ef1b5603b463e807d1b6e36cc242806906e2035c06080bf007e3eec03d85930e9a1d1c3f481d50cbe19846dd8f5b0cae36bc0d7934f08da36a42fa8db483ab01f46db848506e2035c25941579ad20d1c63e4127800203045f484ed0b7240ba000c00119c202c603e800d88fa36da004c07306e201f46db80bd01722fa4757874711ca058c32a816b0456341c0858e8b09b21b4c275890b1cc236c41f987db0c7d00060588db300d236e41b8807d1b6e03bc6d58d69000236d404680091b760abc3308380801336d403e8db71b7211b46d88db5011a35a40d880ef1b5603b463e806900fa36dc1b880c1017e00246d482a90e6a0e042c9865f060e195c7af83e2801301646da8d6901de36ac0768c7d00fa36dc004800d015b0a442c785b0801b31f40fb8d9080130fec04681b100d201f46db848706e2035c06080bd017e2fa43a187490e9a1f440568a650f0a1fa477884371b5e12cc2c984d909be197c16b83070cae34f40ea87030be6058c74340019ad206c40778dab00d201f46db848706e2035c5f4800109662abc32f8dbb024e36a4154877b001a3abc0044127998623fc2d58eca801b03bc6d5806901ae030400683f50eaa36c4759805904cd00261b8807d1b6e03bc6d58aaf1b76121c06b84b30cbe35a40d880ed18fa20742c988ff060e36a4377890d0fea14aa000cd6901da31f4034807d1b6e121c1b880d70fce1f94757812700120004660800d02c619546af843709b247fa093c0ef1b5603b463e807d1b6e03045f482ad055e0aa46d78dbb1b5217d423383f31d9620743818593087502c609383871b6a102c0588ce101de055a058cdb9024e0e1c6da840b016231f407981579b560abc15481571b7502c6058837101ae35a42128d0702d63af44724425816201f46db8487018210943a187f308c910960398371017a23940b1865509ea3a2a1c3c07d1b6e11c42368ce11b6203bc6d582af0849049e03e8db71b72121c1b8838719c203b40778dab089a2abc0938dbb1b6a02d42368db0889b31f40318d6900fa36dc243837101ae1f940008cc102c619546af84f523fd)) (q (ReplayFast.packedGroup 6 0x36cc2458069011a056c6af81c302c212a46dd8157055e19841134161811e03a40298db5091601a40468007000203541538f4682b70004008818303423f12083c0012489022600080890936041c25d408980a636d40448db0824f06ac0d68364820f36c40298db50aaa02262368db680bb016c6d980531b6a004468384d909e249240448d3c80b7000402e84ed00b50286276850c80bb12942aa84c10b9a40c2029c05300ba4a946dc405380a633846b480a1001901766b481b100a633840088d0701b6001c71684d909ea115c69e40539ad2001c0ad8db701d2014c250810680a7056c6db8d6900a636c40088d0702c2017426c84ed09e236cc69e8485089e3dac044ce3524510176093816100222fa402e8c7d1e5a3c6c044855703423a9428e84688113017463e8f2d02c2004411681a080bb001c0ad8db700a636c491387490f0a121403481611ad203a404a800100ba035415380891abe14742de85530e6e007c209812f1fc23a4a044c089035605ba0b0cd6902b636dc0748007020f36e40d881cf0efe041c093877f020e058400380531b621e0c3a3922718fa3abc6dc8d691216039405885fd001f003c69e416180a636c4227812682b735a40008be9092e028420592c91ea644c4802410789b2014c6d887d10eca242c6d984ed020e36e20abc25d1b55049e7168db280a7403c0298ce08013004468381bf001235a2087d2cb00f5041e0088d07000e136427a92d31a7902b60798d6880a7041c0298db7014235a2029c0ad00a631f2056c10f015a35a2029c40500a5043e20284ab00a62182083d2a51b7240447168001020e36dc96385c70841041e26c80111a0e001c24384f5020e34f2077c0011ea644ec91b40a19b66125c0008be90142043c63e9247097a12ec6dc80ef19c201342ad8e92821f038406c87490f0a125c00084bb01e7001c2aa81cf036236e206cc01100f2341a050c0111a0e357c07f81ab0142094c3c040a1814231f40708d5f0356001c0e740a19abe004400080d919c201340d080a081df35a4043849100d200446838007000206c406d8f47039e0a9c3c18e9f0ed206fc69e84df23ed03660088d07000e35a406c84fe81cb136426f80b123fe34f206fc00101263d746dc80111a0e001c24e8d69107a039c0d88d5f039e0366939818481af34f407e8788819b001c000804305c2338413d8faa8163137c160405380a6108a02dcdb700b6100c7168db5010311c4211805919c1017600381c71a7a18d46b4405b9b6e36c42368e2d1b6901466d8804911f9004602880111dc236c2008c05b19c20b9c0c68051002238b4283803880b700040088eb680a301446db805b1b6200440008fc524323384202843c80a3063400880511b621084567858b063101460c68d690aaa36e40d8801100a231f4070854b1b6601a40038451007e01ec3a187490e8e1f442fe87851ed634f45a984d9021605d492c815b0c5221a41ea8daf1d620ea449e405b80220202028c17b007100460038001002233840ce8d691abe06ac0288db100b636dc07481cf0f061d1c91388fb18f9016e0288db1002233846b4819d1abe06ac003800117d20ce463e803f01c2073c3c18747016201ea028c01119c235a40ce8d5f035601540c6800100a2033402e800717d203840e787830f0a1d1c02d8d91253a36ac064cd051201016e6548be9052a0a4414d8dab1b52152c4864051802233846b4819d1abe06ac0038db701d2073c3c1874700b6014463e88611dbd016e000805b00bb017463e405b802233846b4819d1abe06ac0038db701d2073c3c2805f00b500460088db1019231f46b480d71b6e02b47708860815b036400388e5015a1d246dc87851c45035e0088db1031a2fa4480858b0841033624c8ee30ba212f2064c0111b620146000805c808b36ec1578daa8023004406f80d91b6e0ce463e40118002004469e88fb008a105c003800118fa11ec6db8d69035a18d469d87830e8e23948558499097a344c0288daa8023105c003800117d2042c0ba8ed31b72004463e847b1b6e35a40d881cf0f061d1c47280b1a15612642ce40ad800e23943a48785060d0046085804f02e2004204cc00100560ab46dd8f5d1b5d0206000847b1d6e338203ec30b217a394202ec17b0191016e3a480e1000e3b6c6c8405184f609fc1418da90c163642003c0071ad1005e0859206800f005c69e816302ca341c0038c7d009e00040414017800e31f40b180171b6e00040648db121da0f1a00bc0170122001c63e81630002095c876825d1b2233846d5808701b6010c3c88daf0e9e342c1818f351b6636e42a58dbb00d206c433f4017800e31f40b1800f800249947698db9000203246d88d5f17d201448768d9119c2036c23a8db504ba36ac02187911b5e1d3c0e2815902b643cc1e48db30a960eb40348cc1055e36ea003c16300e605ac32a8d070216001c00784f51f2a056c25680d10895003e00380730caa003c3c580168073008c099401780e6055c2a58db302d6341c32a810b01c2058c0ad84d90046481c6d890ab007e3f047b5400f80e6055c2a580071b7206c40b58d070caa03840b18001147633848ff84eb23f636cc08580730072003c6da8017240e11d46d8401789b21b4c0488db317d238bc0f2805b040e3ea41c28db1215609ec3e98f6a801f47fc27591fb0da6) (q (ReplayFast.packedGroup 6 0x4de30985670b4220244058811104a0a12098c695129904be35a834a815f045405740998d620262093c2090a2d049601e8ed6823314fc0a5410f8d5207ba083c5710261014e18d805308bd03ee5238abd0ba603ec052831b0d5225e46c98107021e2b340c983170d3607fa087c31b206e19bc5664107863625e401386670406041a052cabd148e03ec2e9810f014a08340138982814b17442e483fd10da260c0138255014a37ac23f8cf0821f2af40878203004e2b12087c10f0cce2b12087c31b020f19bc55c4101807a39f432340fb8ba62b14013820d0426080c01381f125c215ac354831b188a17445618ab70d6601c44e680ef150d03ce1d1838d045103be36d8839107e1e7439d80e5850e053447040df8d52449a06bc2f3045d02a63728d1a80730c2c7188e50801b31d401c85330e2e003475684fd0c320faa01cc5cf001b4234299921701de035c05486c31ffa350c006866d0cee12dc7cc81c101bd003605486e5015214cc6a19217211a03bc19a927709fa12ac01c8505001a035407a85d30a161a9c3618e870e2e383c0118f0f1d4a24dc498898b132225541fc858481531c5c0cb80d7242e423405480e5242e03cc283803901de040434d86cd24b640cc90e818104aa03ea080c00d01ca1d4c846853321a2175c35486a509a641e407dc0bb1325003690b80ef0d323bb400640f38c3204e206bc039221614cc88887170e1e16fc27e8ec70d36496c1ca81c10d3a0f3c0e58da701ae18141f540ef8a66125c24e85e88073039401c850b00460394077853311aa4a3c56788c51b7d003600686571d8d03be072921701e63b1c24e80ef1e5503ce90b85330d36147c0118137219103be29987170e1a003476381c10712195a072cfd503261c5c90b8ec7093a003429980df1bfa049206fc5091e55036e4c980d9878a262a06bd1110bad03360978ed0819314140c640b380e2032a058c0b118e2039c64840b181c603846ba40af86a20572056c979131a10cc49640a9896e190a04cc6b70d7a2cba044c02715ed02061dd83ee802f05d400b407f8dda1a5c1cc407b837a0ec2039c6150429017692c818880b7192491e4009834613a4078800880b343b431e40538ad602cc102821925c6118c01a405184d60ee41ce404d80e2289a022c6b10c961682008c033003e0872007d233194100362998ec7059e231a003c6b101f500066b480111a0e001c02c81b1000236dc07481cf0f061da40078db3001a035a007c0011b6e01146d880531b6a100c040400d800200346708db3001e216c430400f80a636d41fd87471d5e00046db80e90022341c0038e61001e47bc63e404989ea459a022c0011b6e014c1bc402d893200243e78f5280130784051400180b636c40298db517d2002423a8ce1000203840738c7d1b560134064400180a636d402d8db108ea33840168d3d10b600040298db500b212340d8808d000e31f4031816e805b0044683805b00a1002625c8be91ea100060048c7d00ba000426c800f1b663d6400f82a7093200b406a80531b6a2fa40228d5f08ee07046708daf055a0aec6d58dbb01921db2022c00918fa017400084d9001e36cc7ac801f010605dc69e80a90022341c0c287750efe03cc077400f80b2039426f80b1001d0026039805b000200248558499008a12f2004c05b015200446838db100920164003800100f61d243c280091b66126405684ba8013001c0088d07009202a403d8743054e014c6da848d00023eec2fe85931a7a01fc6d580090112127433b857503320f8a044cdbb0c3a0114561405d81520044683805b1b6201240298db5000e017469e808918fa02646d990ab021d02661538001093213d47ac844b005a3e2c6d785ad057636ea044c05d1a7a055c03fc001055a0aa41578daf1b5236ec0498f3480bb02bc0298db500b636c41fb80111a0e012402c81b1011a001c07e92291eaa017463e847719c2022403f8daa811301341278d9103ba058203fc2ad05520abc6d78da901be36ea02ece330e920362022c6810ce6011202dc05d1a7a0044683805900b648a43b48783000e01fc054863480ff016402e8d3d00b6004468380fd00a636d424681b1011a001c5f487d5027a036c0708dab19c231f40268ca91a0a0bdc29d405b89b2137c02d405d9c3231f402e8d5f037e024407080111a0e00ec0298db500b212340d8808d000e000403c8ed70e920a9c3c280d501e612746dd84b9055e1a046d5405d98fa00446648d0680b71f7c6d940599b72014c6da808d0022341c003805b1b6601a424583fb00b201746db800d10c203a42278ce1024e36c4876825d04ae05dc6d58d911a7a011c07e80cd1b5e217c6dd82af0cc23a5c09e8e850d8210cc26e831103be2064848405d820e36e202ccdb90002491400380111a0e36e40ad8c7d0076038403d87430eea1d1c044805b1b660034670805900ba34f40d6807f038606146af405d9b7202240068ce100b2023c02e8ab700b636cc0298db509160fec00380111a0e056c63e803b01c201ec3a187d108721af43a38069011a00045f481c700fe06ac08c81af1abe36bc08990331eba0d8c6dd84090b2a00d40ec87290202040c34784e080ff023c0298db5091601a404680010ff60a9c04c80d51b5612a46dd807f02c30a3c6d4415b820e00346708db70112049c0298db500b6) (ReplayFast.packedGroup 6 0x5c200dc6e707de3ce2005c4910a4e12042468049010e015c0bc800b0d360d6c27b931703ce0572005c527090212442468049010e015c13d8033001602bc0bc86730dca006c1d685a5262e194c1fe815b0a2d006e04a80b3005e006c018811519b211aa059c67302f23b0c08d9215118e169a057cb8d17f209fc6014033859217d413c80331985015e13d8dd100ae17d4419800b0422366202bcdd104f6372c8a6827d1d2a3662024c0491bda13d411d40498092015c089810b1aca34a46868d8c80af01246ec8c2702f209ec7618df90166015c8ff80af02ba35946c6833f06b20d6c6e18f010f1a34a46e68cb70d4a148c714405780923764613827b09d613dc06f8dcd04fe09f46798da1011e015c21a40df89ee13ac0bc8ec30092309c65b8397123235946c68d0d1a52237409940b380660124613827b016613ac27b80df1b9a32dc1648279023617ac05e886281bf007c613827b04fe09f46798da1195206141c240b3803e05e476191ff1aca36347808d29123204d2024c17909ea01240188d2d011b1a9c289408b8b5a175a043c40b1f19021634686f681033e7c07a8fb080ff0eec0c580810342068c832839c80a70e8c1b4404d81e63aa4026805300fe03cc04284cf1cae23e2042c05301e61b7407986b5116501363ce8023010a008c3ce804d010e022c44b88a5051207e447885d111cd02160e180530f6203cc703889280a702343d8879d00fe03cc04288e7004e07c40e188970046229486d80531165023641b8e0d0f3a01340798087011602cc1e2818d116602347ce86ef0c22037c44b8c630369037e03f804d07b2181c138922d04da06fa059c07f009a0f64042808701160c6c46d888504da2a3c0c9910b112e0e7c08f8e4904ee3a3c452408d91f2003446d407f91de01fc07980b31fb501fe046891f00fe1744492407f81e6023448f8027009a01fc4938e5710721e74043808b0512083444f408d81e60234059c83b1025023603f80b311da02340d985c91245023605988ed011a171c473408d81e601341ec806f016623b4042808d0116248401381f10bc61a2c487831b0ad20dd475588ae8167023404580de80ff02cc354807f11da061c41c88110f3a03cc0268087011606741448cbb18aa3cdc48b419d8ba20234045892501bf159c2f140b380fe23b40c38839102203cc02683d900de0234045891f1976159c1e6892120d6179203fc187107203cc02683d900de172448f83cd10220bf43088e250319013607986df118620e4408804d00fe037c0ce881111ce3f6c07980cb259a02cc446419d81e64134065890681bf03cc49080b31fc901fe011883910221ec403f8fdd01e622bc0e588bc80ff01c482688af124a06ac0f8808d01164174193404d9072230c079804d019607040e2819d01be1c6413d8c55123e0ef4138807e833b20e40e081c501e6032c41b8e0d038e22ec48f89230d6a09c40e683a3033a244a0e6c6f51aba184495588ec8397197486d41c781e6199c0e041c581e6032c408808d011617848c382fd11da18440e389230f2e1c9448e41c181e6032c41c8811011a022c0e085e1230e0bf44768611038a071c49141c581e6009c0f8881105fa1844045918711da02342f081c51142071e38c86c918a107163ce81c3810e022c14541c181e6032c0e0889d18aa1aa4860889a8383070c01181c0838703cc06588390f3a021c045828b03e2070c3ce808b010e0a2c0f880f301961ec405d802711760d7c72841c381e6009c48341c181e6032c41c879d010e022c45686170357009c079404d81e620e440888c303563f6c0e09183004601320e0c8c3107206ac4088fdb01ae03cc059889e835720e40e081c3107207043548071035631548608916835720e43ce80f3010e022c0d541c381e6022c65d85c911d907064088071123e06cc17e8c4f124506ce079808d0116355472b41ab8cba0a2a0c3c6df01e706ac011887d036621ec47a81c30356061c43f808701e622040d9887b011623d42ea888f05120dfc0e287a10f960f741d18dc111da1e7c4009023038107160d580f3110206cc43d88f505b6175444741878356008c43e80f3110206cc43d80870116061c0e28f3121b5071616d888f03f217444454187835606cc43d802310fa0c2c47a80870116061c0e1c1f90383174c44541b3836606ac44341bf84ea075a0d9c1b3035622440068888837300340c641b5804622920d9c1b30c0e23d40d58fa7111106ce0d581b3111a23d40d5861511121c743cb888b0ac6435c44141b391ea06ac215888e835723d40d5818c83133ffc1388323073a0f44066405b81360274136818b031e09c40fe805b0312041c28141ab8366008c7d3850b114a225c46d819303562374473860510e903ce0c688f501e6225c0d9d26b1c56233447788e71fb6107480c40f3910a085c28288d9114a023404588db001a23e435c81ab11ce04b42e888ef11e203cc6b941ab810e022c1af8e48833b433c34b8fde8333008c50740ed862a0732049c093012a031406392e88107020c07681a2831300cc303857904de06220cbc0351ee24a7a0c4c5fb15b617fa0c2c56d223d060e5ce86ec82eb3dd41cd4171873e3c541ce4161934a0a720a8c2b703720d0c792815082b71b34463415795ca3cda0a6cd57196205a46c5414b8046289209cc023071d))))) (q (q (q (ReplayFast.packedGroup 6 0x9c4303808f0546082c66282f501220332047c08f013602740c480cd831e062c06640f38232087408886d701e5087608c87170f2e044436b82191d9a175a079c21d0232044479980f2843b0df438b87972542175a0f6c1b9001a090436d87172306428c5534119801a04644ec41d7833627ba08cc1190dbe1c5c00681b903da428c54941198222003457a4111843a07b40eb86df1072088c1e983d503da4c042e8802302220a844e180d502321914986809b06e6091c09a41d7a6021c5c0068219068218ec15e86030e12075c29f839506023c5c55842238ba20034011821f943e2bbc2af89d8843b00344c34219837201ba0f6c18d0d8607b40c682190d9a1a440dc806f0c0a3cda10cc18d001a1b0c57b818d001a2bbc36681b90d5a1b7441c806f031a1c5c00686c90d22008c75283e30432157c50f421984b2277a10ac18d001a2bba019cce30066337467241b98372063401386a90b1a3cda108c0fd0279081e12a8206837306e41e1820981962bba00cc0190531081e12883e8840b076c0d341ff8186031c2a841e39f3a342424a83a706161f343db873f07ba0f7c86d8e4301ce06c40e64045808a2a642e4819992e2063454b810f153e1b7c41f873b107220440f18a9d03322a4435981ff153641543d180b683ff021c1368a928333432c549410f808a173c54c4087808a2a642e78087152e272454f91830331021e02285c9153101161028a9703fe078c54e8207139201140118a0f040a2a5c3098a9b021e021a103c205152e081c3338a9e808b01141038a9e835703ac24381aa808b01145508087067e078c54e88c10dbe384441f83a30e760c6c10489c91fbe0e643b18a9a841335ac0de863122d20ab416e8487014a0ec2022c1e3153a021c1038a9f0046283c1028a97008a159c54d8667021e2722103c2050ba62a5a022c205152e011410f865d010e1b7c41c87b10046283c3668327031a0c241e68f331e0a0cba102c087067e078c54e85610046283c1038a9f0dbe203c8c1883f0e76081402286650cc603ac32382ab1d1908161028aa10046283c0f18a9d010e081c54f91831392184c2678a9a840f08145508087040e18441e68772840f078c54e856121ae2a1a102c205150d070e30d8561067e1b7c0228d6b0c62203c708883f0c8e203439d8ebf197245a424280eb038508162b081e3153a07de30d90d6810f06340438a9903ee2a5c54381e3153a107425781b71542003454941f783ee07fe2e98a9e83ef2a1c0438a99148a1afc36d88390ffe2d240ff8a96810f2a1c2e78a9f040a2a5c20e80871392402c0cc408783c62a741028a97150e173c54f8a450d6a12bc33482d1083a415c0f883c5010e2a8403781f70a4e103c54942058332173c54f866b1489021e04385c9152d021e0118a0f0b9e2a7c04382ea83ff009c0f880231cba283a0fbc4310c2248f20f1ca870baa2a7c2e88a970b9a096454c419b846e160c8ff92ac822f29fc4aa410f80f6009a052c7c3035501ee0f881f3104a1e7c072807b0336078c366856b25c21aa410980a520f23e0c3528117079a4842052c0710d9a4b84018831b021e2a4a03dc1f103e61e7c41280e5230601ec131828b08fa01c410982030c0a4b8435481f103e6209433186110b9233fc0fb907905e202944808aa483ef025c0f988250c66127c36d88390f620cb408f81f722d241144bb41f7a08a25d203dc1f103e61e7c41292430c22198c03d847d051501ee0f881f30f3e2094072807123063d7c92186110cc612ac052866505aa01ec4b840a5867e102c202825504ae20ac052407b80e24b842ec81f103e6214419f90790c66127c36d88390f620c9c196830d023e09a43cc87c103ee435403d843083ef442c57c419b83e207cc41292430c22198c25588e11ebe066c36684a30ad64b843548203042601c40fb901104aa08fc12b88b7105608cc54441f79f4a0c7c25341f3860a416a0f7c18d03db003457b41bf837e0ffa0b7c6930d524b52026c04d02dd07ae026864c824b01340924147809a051a0f3c04d1e8d07960268cbe83c30134764413f809a04fa0efc04d04450766026848283ab0134532402b809a00aa0e9c04d1dad073e02691aa821301340844067809a019a0e6c04d227d04f6026813c8397013462441c7809a437a0e2c04d21f5070e0268d268383013443c4015809a00520dfc04d0e5906d6026875c8367013475841ab809a1d6a0d3c04d109906760268848830f01344224185883a284a0b8c5550319056e37785d515ea05c455c815b083a061a0adcaf9031a1414571815b15721c4c3fe8807033a2bcc2b28184833b1a9c7524187a26a06162e78af082b72be40118a1f02b627620b8ca931e422be20adc2db0abe17743e38d30823717445774113946e27cc8c18b4081e71c5c36683cd099e431c15f90e30a7a08d206fc04d0d6a0b6c8c189051cba1ce445486db0f5a19a40f982bb074a047c41c884309121e743e683e101d21d6c3cd82690512025c0d3899681670b6c12687ac815f008c50f40879d9a01ba02bc50b0319012627591c08067338c2dd82811b29002e2468491090209ec2938049010e00cc0058bf9180602bc13e8e9517bd002e248852709021234024808700ae02cc1a88179001617c48d0837f0a2502ce248852709021234024808700ae09ec019931702f2) (ReplayFast.packedGroup 6 0x2ac35486a70bae022c2d780b1180611442108c008163164c03986a90432038c29386910dce1c2424e80f31db202ac37582a501620a0c5c38b83171a0aac0ed81b10922069a058c6a713c901de005801b023a02c405f807702e203c2090c6910d4e09240b740f180e61aa434886e70e12022c069cc2b08a2108461140bf8016047405586a90d4e02fc06982cf058e0b2c26085550bae2f8c6048bf5186e2fec2c98b2b265a2e3c2ed92c9186102c608e80ab0d4e0cfc96b826106fa0d5428b855518122f445fa881f177501de05586a90d4e01dc0588be318122f442eb82490b262fd49618e890e864a7403c8169174e05cc5dd40b18d4e07242aa8a8d07ad01de0558d25182a07241eb401b801604745b4801b0aaa2df400981b10d521a9c2eb8593023a2dac0558b6f16da2cac0f08b63091a4b245bc401b96d21aa435385d70b262dac0558b6f0a2e14340b184d900362d9c0d6801304c22db40be92c316ca42bc3c7401b81561a44373817902aa13c4692826118be1c2416584588017002c08e8b6b16e602ac5b781c10b262da40d7801316da2cac0f08b63090203c496484c116f215542468b7c802709245b8400b824207042c9811d0156002c00d84b90aaa004c0c08dc50085004e05586e707de1a4434b824906de3ce40b181bf0026038c94e87430e923a243c292c317ea2f145f581bd1e21004e0558bff178e2f9c0098bb08037047c05586910d2e01dc2da8dc506de06fc00d4077815601cc021816302fa317c03b8451181d01de03b92b5183901de055807717fe2f1c6058bb109260aec0c3407780c64a743a192b518322f2c612849303a9010e35385170a2615543a0400b8d521a9c03981210382164c05586ab03ca144c27a800b084e042c09988170346488c96b804308a2082c60040438156300c60d8bcd00862e32005c6a703ca144c27a85170aaa01cc09080ab0d2201dc2288c031836303c0588bcd174630ac1568249035e0f6c0b582e102de002c09240778d4e079428984f509b2145c2aa81c10b2602ac95e8249256a307460c8c011796308c5f682ad01c606bc248807683cb01cc090803d03820474055816302f2371462f92b5181e114460c8c01184a2f2c0d781e48243070408e86a917b601cc090821997be11442108bdc824302ac5eb80e30b6a37145ea8213175a04840b48bc284271a9c0bc938084172fb45958b8a83831aa435385d6837f058c055817d02f22d945cd8b99173e1cf45c9411d84aa06fc08e8c0c837f2dc401f81bf182e02ac5fe86a7047e00040e0820b1c5a14342898c110aaa058c2478c15179206c40ec420b96e202ac5fe8c1709da13d460a8bb3092a06ec09b81d883831aa434986910d4e34e20dfc08b16e2303c0b6c45100e5022e35486a7011502ae0b686a90842096c60680730156344c12d8455182502ae12d8c0f04b601cc2298c13256e1a0496d9277015505b612d825d16e104de5d98b7102d22f22080c507031903ee5b68b770b362dfa053cc1308a6303a039c07301f63e9c0c64073814e03ec109857d07c62b1c07d821900e6040407d85cf139a2afc087c61b0bb901ce0398a86820306341058607158203ec2158ac3021e1b1c19f86070afa0f8c03986a70c2a04041848689061a0c3c1bf85cf0a0a0ff41d084211bd637cc280841f0836101c0348cd1026e208c3f181be820303ec2158ac30c2a043c285893b067e181c2be83e300e60dfc2e7850507fa298455b84211bd6140420f841b080e23248908cd1026e07d43b887c71012208c4278e47075e1f8c33286f5027e0704080816c821f03ec2158ac30afa0f8c10d85050a162adc49d8ac700e603ec5238145021e40543dd9002841715f47de407380e6082c10dc6071581082e10e80fb0b9e2afc1118abd07c6082c1138ac301f60e3410b86e90436292c32c90b08437088c55e830b0efa2732039c0730435089e2ea80fa80e701cc7de82238ba603ea039c0fb0426082c111821707b203ec2e78a4914321aec18590a700e619d44e842238afa197c2ec83d901f6088c1d18a690c1d088e35b8072843b085c509421b81f608662ea8ac28427174c55e420b843603ea0c5c09b013a139c18d90431ffe333c0c78ed481f72b140c5802301f62af436f88390ffe082c5aa8a2684172b140c580fb157a082c4339183139a1abc0f88abd0dbe20fc39d883910221ffc56090bf0f4611cc5618fcf1fa1082e55e86df10721ffc1f18adf0bce42fa07dcac501e62b140c5818d041615f433580fa8417008c51385d11586082c0dc872506cd082e0118667136e289c2e88ac3141a0b6c71c85c91431062e562818b04161ecc038818b04162b143d9831b0dbe210c3e68023157a0114509918310ce0b344e6420b83162af41f18ac50c06082c065818d078a062434a869706a62ae2105c979158a062c1058023139a0a84158420b8dbe20e40118abd0abe284a0c5c18b067e15f407d80f31589062e2e88ac51586062c52386b50416009c0f880ee841b31640f1420b958a008c523802703e2083472e89b683172b140118a47031620e43d8820b004e07c486d8a168417291c01381f121b604b4506418b958a38245234189a00a063208cc1f91b310446109802681e703cc0c640cd8642376a048c219011f09c4303808f0546331417a820b0122156404a81888123)) (q (ReplayFast.packedGroup 6 0x2ecc60a8c1317fa00041578495037603ac102401f801602ac8768bd917fa00045958b888037092c0b740138026097c0054013831a02ac5fe801b182603ac009800b0d521a9c2eb824b04ae164c2d6800117b2303c1558b2b03b612145c481a721da05dc5e481ad1765006e24e800b01ea12f4009c6730dce004c60785ad20621572009c07318261aa422792ba8017006c5b8801b00261a9c00f8b7700e64ad45ba844f16f6155428684f116ce002c3398b7f092602ac5b782af0a2e058c26c817d16d208445b2401b8036007e00986a7003e13b42aa850c80631a9c050401f8026002c05586e70dd63a64342401b80e6004c00d845508a205c4614401b80e61aa42108013001602ac353801f180230742aa86731796143428b8c2509b213c40b182af09262ed409e8c0d01fa05f45d040138d5210840098031011601cc00d800b01561aac021845100be12d401f8bcd178e084c071867317562f4c0dd82af092a09545e1812502c6059c6598fb5172900fe01f807308a21aa435388f700f212d432f86ab0ce601dc026816302d6095405d806100c6084c6598fb51725018e5db840d183501360d8807308a2018c02640778ce600fc039845100f206c40318169009b01dc61682af092a013203bc03f014e125424680771865029e0d881d9014e0abc1248bf6814f06c407081d280f306c407080ab180619cc1098c0b176212540b481d301564b141248be680bf006c00580130062022c34886a70d2a049c2868517042613640b1817d00be018c0558bc717562e540718673037647dc5e98769055e12540d9405f80621a9c28b817d02c6006c00580130116010c01f80ab01c206c402f8b9b0ce62ea4157849503a5017e04581b10d4e145c0b1850d09b200c434a8691024e084c00d800b0026018c05580790e861d1c3b291f7176219cc02f8bbc8087010c0538495091a309460f90110c7242b2053cbcb0086029c3398c24814f084c5da8169036202ac60080e3055e049412a8bdc80872f2c0d880ab1802038c0318c1d0ce61244612802b055e1da40da87f9014e2ed402184df02d205f48fb8ba0814f2f2c0d886a90d4e05e428984d90a5a1bc406d8c18811701cc018801b0026002c354808b1776084c069408b97a205a40d680ab181219cc61b82af01c601cc95a8c23007e11440e98c2b091e30c403bc5cd202100c6018801b0026002c354807300ee12d42108c0d08a2303c27a85cd089501de03986a90d4e143427a8c0f08a24aea018c01300364af401f800b182a02ac5d98bfd037619cc60b82af092a04dc0558bfd01c6074a00dcb7d0036004c5b3807716ee137c0188b7080ef1a9c354842116ea0bbc03984ab085a1b7c2cc845a80bf1254015401b96fa004c3538b710036144c26c84f500632ddc248806901562dbc00586a908422da45ba81b107ea19cc5bf802b1d5e10fc12480fa803705e45b84013803600c40098b6709ea2ddc5bd92b516ea00f622780728037006c37386a710dd006e055800b0dce1bac3428013006200f427a8179003500f65dc874100e602d422a8bb48027004c018c6e70d4e1574286401f983a30842298b748027002c2e6813b0e8240440098031003e06ec61a846d186100c60558c0708da301200fc6eb0156002c2e6813b0e824044373868500261d7c00f803109b201cc01e8b7b08da2de201ec6ab08aa30d4617848d00ee2fcc0e5816302ce04d45d240138156002c37386eb0d0a04ec3a0875f003e00c405a84d918422dd46008c23090e06ec00981cb17da092460640138d56058c0b381351741002e03986a9007a4abc01e92b9001600f45bd844f16ee1aa435385d70b5a2dfc2448593011603ac0098b6d015609845b58213039a2d9c0d68b68807b022c009800b01561aa435392d1007a2fcc95a8c2108a230a42eb8593182609541098be117724b0c74487431db605a45e7403d80261aa422a803d08422fb201ec45308aa00f412a8c0d00be303a01ec08b05561154009800b01561aa435382610bae029c01e8bdd08064ac405a8c6b042610a45c28be517c62eb45cb848903761dba053c5930556114c22a80ab25a21a9c9618e891cf61d0c76d8163256a30f42d68513042630942768bb50912071c611408b8026002c05586a90d4e301c5b78be701161d0c744807308aa114c6008c0300be02d42eb8bd7258a49b2045c0ab02924ad460040778492304a009c1c10026002c2da8249003500f696c8be08037029c039400b8d521a9c2eb808b016201dc293800b003604740558593017e34941308bd917922ff46e28c1725ae0b2c01e80e103620abc2c08459026e074a05fc0ab0242092410980bf17ae2f1c6058be7176212549628186817f018c07180bf17862f945ea8bad0362125401581c502d23baa05fc0bf092a12345fb8c3316564b245c840bf81c602fc5e28bab0376073205fc0e3036207345fb8baf055e061a045c0b100ee002c00d811d015612747a28c5f093a3d1429386a90d221a9c34a808b0b5e049c05f80f102f2036e20680da81e312747a28593059e02ac34b804302c62a2c1eb886b072a06a446b80f1020a2f7c5e68bef184e12340f0410581c612440828bad039a2eba082c49109be072c5f88105177d03c60558c0317622f040828c04817f0df41aa8042816301dc29386910dce1c2400d8073023a) (q (ReplayFast.packedGroup 6 0x3f0c6a883a7109642040f1918f1c86125415781b10b2e088407381b302121cc202fc02b00be01860118a2280bf03cc02d88370f7220e43d8805f00c209ec0318a5321720112031c05b10861f3441b87b91c1a24d4438894f127234241068349231e0aac0a3406180be24fc079805b10861f3441b87b910721ec40438a53200642cc0b28e5080bf03cc587402b80560824065898b14a60d7c454405b9cae29ea026c38b0451010e8858004807f002c2ad40318016433a015c2170196288a00dc82b00e50056303827109ce062c22382a2800b00142e7801b002a00ac00285d515e900ae57880730ac207da00dc00515f2056c00ac0050ba62bba002caf700562bdc00a8005226e02ba002c11b0009005600a800b0036176457b86df10721ffc002898705f21824018401b95e6002c00286030311005600580050ab60632002caf7002a199c57b80f315ea00145798aef15ee2be435786df107e1cec41c88110f450056002801b007e010c00a89f115ee1b7c41c87ff006327b42b18aac802b2bdc00a86df10861f3441f873b23062a9c59f91791cfe0b6c05983a3167a46b430880311661010e57b80430056001400d8af700b601348d6405b95ee005403786df10861f3441c879d155227c48bc8287063640aa026caf70d5e0054002806f0dbe20e43d8803f003620dc7068811009a0b6c5548327202e0c6c34583a312fe0e62026caf70d5e005403786df106e383441f873b107220444e5889913e20b5c16f9017233e418418d83a30756121c0e7902d073613640eb40438cba2bda01fc01b15ee005400286df10861f3441f873b0046284451389bb031a45e473f82db11c20e8c51991ad0c2200c67128af88037006c0118a36803700144c3851115ee0c94089865d0016005457b8005169601bc36f88371c1a20e440887b1064e1a2c184801b168e40b40ab8af880372bdc19285c90225001657b8023007e006c089801b1222261c002800b0c0e2bdc00a801b1556244401f8b4114e6063435a8f370062203c009c1f1002500c6005801b15ee063400a86071e6e2be45398aab168e48f43088d50803700fc00a819915ee006c018918300b6395c41b8e0d107e1cec421804d03f607d41068043138222640e189ef0636017c7088663086219941d183a9075603ac243839b039e13640cd405f801615c4368831b0d4a131411b8e5710721ffc35786110c3e18842e2842d00e6106403083a310961ce416f805e80c30c6c368823706de0e6c27d819a80bf395c41b87ed0d5e1bc47f481b1039e079c09f84e28087010c4c38607098e001457b805b0086181c26386af0dde0054009c1fd0282004a018caf700b6395c41b8e0d00460054508805f00c2281c6a88c590c2200c2030c05b00be008c4538005130d017e00580150046284457b8e5710861f3441f873b0d5e26ec16d8441233223848c78a33074618445038571046e0c6c36886a50b8a3c141b784fb057d016e57b802b81e62be200dc03f00562be40118a31002a2a9c2ec8af7130e023c4f680df14da1b340f6801a805700fc4848af7130e395c41b88431c1a016c002802a80b7002c57b8e5710861f3441f873b0dde005455389ed05b645e41f080b3088238148c783a307520eac37886110c3e2cf40748a6d1b8215c40ce86d1046e0c6c12d8dad0d4a17149028864809b2bdc01f89871cba219c4848a6d0dbe07cc41c879f0f921ec41938309000a27b4143902b22f1010e0f8803f00462bdc50f886715dd00fe00a8a9315ea2bdc0798089040607c457b803f00862be435780ef00162bdc2b5811125c2199c4e086df10721ec4193831b0d1631142e489e913de0f0403940438cce008c4dd86df107220fc3ce873b0cba039201fcaf70cce008c35a802703e200fc0778e5d137500fe57b866b146d00c691e8a328057261c5368015154e2bdc0488af901da31640f18a30802b2bdc0268015007e035c0654015802a01c402140158056008c57b81b915f21abc0188e5706120c6c41c883f106e032c3d88811101a38344828a6d14622cf41628b3f0ace465c6238dff1e12394472e859f03ba040c200804709b6132c00a404380862bda026caf715ba010e065803f80562bba018c02b15ee06e457c89870a22395c3928839106e3fbc4088e0d01962cf48168b3e805700ac096818c805700c457b8023005617443928a371fde19ac5394031831a2bdc0dc8af90e4a28d40118a271fde19ac538402b95ee261c3338510803f12bc039401b95721b7c42187cd107e1cec19f8e0511c20f848bc848909620aec0d783b512060292009c06f04e2181c1ce82e300b602ea005c0130016006c12b825f02ee02341258c17000213d400f859b181d006e018802b002602ac37386eb003605c4342401b8026002c34886a7003500c60158013001602ac35486930d221a5c35386eb006231ac95284ed00e617e4289817f03a2092c1b5806f11ee3032015c00b007e010c015808d01021d02015c00b04ae097c026802b17b101360bd800a8057002c95a816304be013400986e70dd6305c5d98c15181a060c5e480650376125402580fd0ec200aa026c0ab17f9010e2c9800b04ae004c055825f04962f6460b8bb3182a2ff40008495037607845e4403f8026002c05586a90dce1a9c37586850bae097c12582570b26004c0558bd9182e) (ReplayFast.packedGroup 6 0x41f4005805903a208a4036808f0a860ba402e80f50c1e1084467818f072a176419b848101e216dc00e8d171af2325c6a391551bd6372440b81ad199600b200ec023013e04d48238817003a00dc32080010152321c0078c7718760a0440d40a982da35ec43b8d48813f31340b68d1880d314142e7838d0046010c39283d90266108468b8139015215548258d1d203e33ec68c8491036201a40b68c4d013e097412b824b0006343c6818539000104e601e812b1a32172c626404380861c9409c838d0b9e00344ca898d0d6e3fe41f883ed0a36264416883a3104e1bd209cc04301b502160a280851c99010e08f804280c7018c6eb41379a9605946bf4073885e01ca097c45300e504ae22a807280eb01d40394127886601ca002c52300090496292800482471184002412188c6001208ec5310009046e29a8004822f152400241138a8e0012088c541000904262a28004820f14bc002410583260012081c4d3000903f626a800481f7133400240f181a203c207ac00b1f1103ce10a8b0e81e3031c0a940efa52a40ac80b40ed8f6a3942075c41d00e503a6006818c81cf0c8c221401380262c32072c01303dd038e009894481bf004c58a40db8026264a06cc0130ef1035e0098a6681a7004c51740cb80262a7a05fc013141502ee0098a2a8167004c58d40ab8026296a049c01313c902460098a00810f004c5b0407b80262cba03bc013164501be0098a4280cb004c4e24061802627aa02fc01312c9016e0098b1e80633fac06a402b8a420012013cd5b0009005618d802a8027004c3338026802703cc00a8b0f031a0364013803f1cae00c400a8b0b0026011441b88431c1a0834529805b0746161c577405b8dbe20dc70680f3002a2c3c3578027202e38447738b090c2248f45834027831a00c4079805f13ce016c2e88b21004e080c030807b063626543378af880c3016c01381f101e6017c0188e5d14b9017e02d805f008a04b402d85c900be011402d85d101e6105470883a3040e009a02fc05b0ba2017c02d85c91cae20dc7068839102203cc1ec806f082a018470883ab075210c472b883f0e76203441c881107b201bc19f86af11c21eb4331889513be27840d585670eae1a0c2ef4061962641ec58c405f80b6174402d802703e200c435786df10721ec4002832d023e045c077910b1321016e01880f3002a277458788e300262a5c02f805b14a5017e0c6801513161b7c42187cd002a004c54b89dd11c603cc587802300be384442583dd0fee45e424a82d905a606c458581e7011a058c14f800480bf1b7c41c80230746161c10f4013831a427c0094031804603cc516818d0046017c33389b9006228a40308a270c2a46b470882d105b60e8c7df804480c3008c0188a2900be199c4dc812d010e0b6c31885c90295017e0118015144500c600a85d100c1005600a83c5006218940c6803f01e6181c04980b3000900561e28015006203cc00281930b0e0e8c02f8b1d1096149c2748b2880bf0c6c0c9839f04c61b7c41c88110ffe080485f401580623de407986df106e383441c87ff002a02cc57c40318062032c1bb818d076e08a2018c18d078a03cc0108025006215f4002831b0326161c1a78a8f019a0e7c0d0862709d2068c74785190bee419478d802b01220d842bb4031878a03cc0108025000a064c1a7853515920c8c0c98a8f019a02d2016c2b503cd002e1a2907f1ed20bcc7df840d071a1c941078023006241f41ec807300be108402c894505de02ac038806505d206540b0809b013a0a4c0059285097a03540a6922b05961de428984ed09de32042c990630cfa04ac32887c50d4205a40c880770059002e1c685130a6e48ac005849d0706175a05ac4e9006902ce0c9827104da0e747e682e51ee902c630a83dd22de1f1c3e5868710221cec23740af8b5216cc015406580ca4822016cc89166a4cb463c400d801a0012005c00b005902ae0058794814f002c75240a580160e82050c00b1e8102460058356811f002c41a408d80160db2045c00b1e6d022600590048103002c8774079801641da03bc00b1d4101c600590c080cb002c7a6406380163d42023c00b0dd900ae00586a48027008c005804700e21abc01580f300be0634037806300ca281445a855b0025018e00586d700e6011c03180711cae20dc3dc88390f621084015813901e6017c0c683c5074e01dc20e8ddd04ea27dc7a08a29097a12bc6f34077874e1abc86d8e5103f6400c39c83b31fd101c6023802b01e60f140378a2d230601dc4f3406380be011c0b18063023e01c4040807900c9020672b8837108638343e68065231e22a46b683a71f3a0abc4dc88a307be125416c81b103cd01c600580f3005601bc02383c500be018c0948607024606342ad8107023e020472b88371c1a01c47ce86111fc10206023802b00e201e607986b50db620e43d88e51145901de13680048027004c433407180de0f141368a4e80cb03cc5028a5d226e26fa031c0430789017e015804480b7382418583a7107220dc42187b11c1a1ee43e681e31f3a3424097918f07be18b4317832903760b640f340478056017c0118a9702c603cc02388ab141228fc1d38e091fce212c7088843036212543e6918f01ce0abc0f3404782c603cc02d8837108638343dc8a5301e62c3c4548e5d008e0c2c35a834d0f9a)))) (q (q (ReplayFast.packedGroup 6 0xb401b805b0046352403580ac8043016c016801712ce26340068995007a00dc0198001009600842cd8d451a9e017c0038f44809700b402d804b1a9100ce8768e03047a090c019829d12a9012e6bd8165125500864c680ad024e166c0b28a6b009d005e01e802300b600b40998037001a345467a805f0896346467d81ad002e43b412b825d0496000c0038d031a1e000406e8f4503b607ac68f40178046016c0168133007a34540068cfb006e017c2258d1919ea00840128c4d1c1e005c07089310af615547e38d1d18ce137c0278ae7126601f403981de807b0034016899512ce0e9c02e402d807a002401b802d006301645ad402d800e009c004806500b6006c25585550062383c0168066806300240328027000e006c2aa84ab006e016c00680590046474c0338069193e01b405384c90062012c0548c9918ba137c0278ae715d60f2c1468a4d074e050a036c00d07fa10543bb406980b600b2033c03700b600348aa8d471bc637a426f857b15ce251c0db894880cb016c87680230c79018e01b818c803b00741614061803a0cf202fc01d04e9017600e8970800b49ac002405b8a16001202cc71d0009015e363800480a31b14002404f803a2a42022c01d008901363728004808f1b840024041803a0efa01fc0570009005e0028057000a0a5c00b8004807b0a5c00240179bce005c2e9802c802f35fc011803d193a058c0b5903d1a36005c00d84f501ee03447da8444807b008c01e81371a36013c0b1926902660434041403d800a0324002802302c600e468d91ff1ac603fc876850f24ce33bc0cf800d067e175402089951322173c12582570b9626340008d9b1bde01cc03387a48073042c93440378a0a001201ac9f52096345c0958d1a806336646cb816d18ed009e2e98004803b0634002850b00390086626812f1a31006625c801a801727d48258ddd02563782004c5cf0009001e2ea800581b6002c004865f031a1c940038a8b009a006469f855d05da01c41748e9f0009002e06d80e500ee009c065800900620b6c005831b004202ca004c00900b500c6004805b01d2002c059802700ee011459d80aa8013036c2e88008805700ac64b812f1bc500ae01e812b1931009604f8d168027208c41088111c1a03ba005c0090c0a002a004c013001204140058037019a00946c9839f0bde1344092833b01fa068401a812911b9009608280cd006e1a8c1918125012a02d2009c01300120092013c0090125008605883a3020a0e6a005c1050062002c04a80b9018603140638021000a01c42a7400b808e009c00580cd006e00ac07e80b48057155c015400b8012002c34f86a10d3201e2005c027007e02240048039000a0494351839b073e38fc8a888f3001207a413183a3020e022401880510262002a028d0370b2100e6013807100620024028802b034613a465691a900710146013803f0206119a01fc009023a00ac00286a30246471c1cf40278062002428880270246001409284a901f1009e0048511006e03340d084e91f263dc401a839f004e03f43659049024a17dc2778080806f040c09081248063022c0c6400981d20414004400b8166004c06f80d9013235c403b4009834606340058021013a026c01f811d0012046c0184009831a002c010809d007e047404d81c9006e410c0048c4a807f009c0158103032d00de22e818d0016008401b803f00261bfc08e919511e6072405990ad20861b2c20980d50ac62b2402882cb0d3a021c2e280d91d3a11e438d4051874602cc082839f0d461a74350831b024a00ac22e90ad00721fc473c82cb0b8a037a021c0fb008600aa01cc39f073a07248144037807217440288021020a00dc3cb87270236047427481a30136035413580e7073e3e8c3518321024a3e3c5ab40518072002c082803700a23f343cb804303fe016425081250d46040c07e839b0c9e065c1f3809d02c1016601b800b020a01447e6804303fe03540ba8f751ef61a8c350832306420e742748291024a3e3c0a74043821204442a74039804602ec48d80b3020a1e5c01b8113022e1c04973839d0736098c13586a306121a8406a8125013611748c581a50b92053c08f80df03e20cac2b390cc806f041400280270056025434f84110c1a065c3278dd50b21001608280048013040c0924007806e00e4038922b000e03040828008800f1c9403f8039245641f402c8fbf0772001c046801d01ea3dd474f8395093a0894300400780b230e401c922b00b23efc02e801d0086017c02d83a3095607441bb80b30b92037c00389a900ed017e012801280bb00e40314043803a010a01cc01d0072010e00580da8073007402e83770072017c2e880130086173406f85611fc6019407580ec80bf007401c85d10026028400e802300bd00e600e80230176018402e837700b200740718039187201a408380d680d33efc09683a30a4e010c72887af1c1a01a4083807a80d31aec37c85c901b100e67df83a3008600e4055406180b20bec011801d00ba0ddc29380e300d20e8c030806f017e041c04280d280c300dc03483a300ba0ddc293801d01c6010c08381050342068c274809700da0244032808500c101b60098e4904c62152034c0591f7d01760e88059803a0bfc06d810501e900de00e80da805b0fe449f401d8ba6175428285cf071a008c021872500d2) (ReplayFast.packedGroup 4 0x2a403340118046016c876825d04ae092c000801500720062006c18d004e002401b805b00520044876825d04ae172c006828d161604644f1400d823e0114004803700b600840b2800d05b635046e891ff033e2052006c11f006e016c4aa89df13ae067c09391ff001900460c68009006e003c4ef89d70062049c64c400f831a00440228027001200dc16d8c8d04a20914020801d18ee112c00781f9160d00460138009006e008c1468b0b13c632640fc8449002231da014c03700120f2c022802702d6059c010828d16262c2c4f18ae903f2157c3e387ef0cf213941ef4021808a009c00480210c362c1c4ef855f23ad008601b800b008a016c02b8c6913be014c5af401980160cfc68780030ae6340a00bcd030506343a00ac00b00ae48d441780148017001c013800b0042040427a8037002e00a40ac9271003100a6023800b004204048fd803700a2033c05e82730085008601f800b0092057c0ae80cf005e045401080af04710086005815f01a2057492b80bd002e008401480608043002c0ae925702be034405e80290046009c2b78260802f018c691800a801b35246bd81651a31002e0c68009007a00dc02d800d002e172c225805f0016325200bc05b005a005c01b80210066012c0568c99007621dc6bd404b804600b403540338042)) (q (ReplayFast.packedGroup 3 0x2bac59080f313ce2c5c09386bd05b615842af877d0f8e1fbc404868d061a0f742d1815109c500060c68045004e002402d80011282250c49f810f125d00060c68027001200dc006800113be27744f189d70ac2049c65c88090ffe03ac89a4001831a009c00480370022003c03a8001000600d421080248007002401b805b004619c402a80310146006a000c18d0022003c00b8027001200dc001824500820074000844b002a340c68f8d1903f2166c58340178016016c01b80570462009c00480230992494c01a8024800700440138009002a005c0014015801600dc02b831b014a016c01181330ce200ac00d85150aaa) (q (ReplayFast.packedGroup 2 0x6340138009006e008c0008a23145228b40a58a1d0ac2049c65c88090ffe061489a40018002063401b800b0012000c1e58027000a0ff420a84211bd603ac5858b071612007c2b386630636004a001c18d004e002401b8aeb01e62c5c093800507fa10546f989f5016e37aa000c18d008a009c00480370002) (ReplayFast.packedGroup 0 0x2680e9000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32350 : (runProg 6 (evenMask 217) (s32350,get4 s32350 0) p32350).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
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
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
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
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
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
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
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
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h38 h46 h64 h80 h84 h93 h94 h100 h102 h106 h108 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u45 := (R u62 (R u46 (R u38 Z2356 38) 46) 62)
  have u48 := (R u62 (R u46 (R u38 Z2362 38) 46) 62)
  have u42 := (R u62 (R u46 (R u38 Z2365 38) 46) 62)
  have u14 := (R u62 (R u46 (R u38 Z2368 38) 46) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s32350 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3778,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z892 84),Z5312,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u1 Z1677 1),Z6502,(R u1 Z1677 1),(R u1 Z1677 1)⟩,(R Z2771 u125 125)⟩,⟨⟨(R u84 Z184 84),(R Z4071 u14 14),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1082,Z5506,Z1082,Z1082⟩,⟨Z1977,Z6810,Z1977,Z1977⟩,(R u116 Z2923 116)⟩,⟨⟨(R u1 Z395 1),Z4618,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u84 Z1226 84),(R (R (R Z5771 u42 42) u48 48) u106 106),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2234,(R Z7077 u80 80),Z2234,Z2234⟩,Z3247⟩,⟨⟨(R Z593 u80 80),(R (R Z4999 u14 14) u100 100),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R u84 Z1431 84),Z6030,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z7450 u28 28) u80 80),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3826,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z932,(R (R (R Z5375 u42 42) u48 48) u106 106),Z932,Z932⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),Z6610,(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,Z2834⟩,⟨⟨(R Z295 u102 102),Z4251,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1126 u94 94),(R (R Z5616 u42 42) u106 106),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2018 71),(R Z6847 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2962 121)⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4683,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5787 u42 42) u106 106),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7140,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,(R u126 Z3304 126)⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R (R Z5038 u14 14) u48 48),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6138,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2635 u52 52),Z7546,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3863,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1001 84),Z5411,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1802,Z6731,Z1802,Z1802⟩,Z2856⟩,⟨⟨(R u71 Z322 71),(R (R Z4429 u42 42) u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z5668 u42 42) u100 100) u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2081 u100 100),Z6887,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u57 Z3034 57)⟩,⟨⟨Z499,(R (R Z4863 u42 42) u106 106),Z499,Z499⟩,⟨Z1355,(R Z5825 u45 45),Z1355,Z1355⟩,⟨Z2438,(R Z7238 u28 28),Z2438,Z2438⟩,Z3341⟩,⟨⟨(R u71 Z745 71),(R Z5214 u45 45),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1585,Z6250,Z1585,Z1585⟩,⟨Z2658,Z7609,Z2658,Z2658⟩,Z3610⟩⟩,⟨⟨⟨Z88,Z3939,Z88,Z88⟩,⟨(R u84 Z1017 84),(R Z5474 u48 48),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1911,Z6757,Z1911,Z1911⟩,Z2888⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4564 u42 42) u48 48) u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1203 u20 20),(R Z5706 u100 100),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2212 u44 44),(R Z6961 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u116 (R u108 Z3114 108) 116)⟩,⟨⟨Z545,(R (R Z4944 u14 14) u45 45),Z545,Z545⟩,⟨Z1385,Z5872,Z1385,Z1385⟩,⟨(R u57 Z2509 57),(R Z7355 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3415⟩,⟨⟨(R u1 Z823 1),(R (R Z5273 u42 42) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6382,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7736 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3786,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z901 84),Z5321,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1695 65),Z6522,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u126 Z2809 126)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4095 u14 14) u48 48),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5590 u45 45) u100 100),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1987 7),Z6821,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u1 Z402 1),(R Z4628 u45 45),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1235,(R (R Z5775 u42 42) u106 106),Z1235,Z1235⟩,⟨(R u108 Z2278 108),Z7099,(R u108 Z2278 108),(R u108 Z2278 108)⟩,(R Z3258 u125 125)⟩,⟨⟨Z626,(R (R (R (R Z5014 u14 14) u42 42) u48 48) u106 106),Z626,Z626⟩,⟨(R u84 Z1435 84),(R Z6062 u28 28),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u116 Z2589 116),(R Z7465 u80 80),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3830,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z941 u20 20),(R (R Z5379 u42 42) u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z1763 u102 102) u106 106),Z6634,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,Z2839⟩,⟨⟨(R u7 Z305 7),(R Z4286 u48 48),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1132 7),(R Z5628 u45 45),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2023 71),Z6856,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z477,(R (R Z4739 u14 14) u100 100),Z477,Z477⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5801 u48 48),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2423 u45 45) u48 48),Z7152,(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,Z3317⟩,⟨⟨Z705,(R Z5048 u14 14),Z705,Z705⟩,⟨Z1562,Z6166,Z1562,Z1562⟩,⟨(R u116 Z2643 116),(R Z7568 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3875,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5449 u100 100),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R Z1815 u100 100),Z6735,(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2863⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4473 u42 42) u100 100) u106 106),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1171 71),(R Z5675 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2099 57),(R Z6891 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u121 Z3055 121)⟩,⟨⟨Z515,Z4873,Z515,Z515⟩,⟨(R Z1363 u28 28),(R Z5831 u45 45),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2443,(R Z7250 u28 28),Z2443,Z2443⟩,Z3355⟩,⟨⟨(R u71 Z751 71),(R (R Z5237 u42 42) u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u93 Z1590 93),(R (R Z6310 u28 28) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z7644 u28 28),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z3616⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4003 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1049 u29 29),Z5480,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R Z1921 u102 102),Z6772,(R Z1921 u102 102),(R Z1921 u102 102)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨(R u7 Z343 7),(R (R Z4568 u42 42) u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1210,(R (R Z5758 u42 42) u106 106),Z1210,Z1210⟩,⟨(R u108 Z2217 108),(R Z6993 u28 28),(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u126 Z3201 126)⟩,⟨⟨Z551,(R Z4962 u14 14),Z551,Z551⟩,⟨Z1390,(R Z5970 u80 80),Z1390,Z1390⟩,⟨(R u121 Z2535 121),(R (R Z7413 u28 28) u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3425⟩,⟨⟨(R u65 Z849 65),(R Z5277 u45 45),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z6410 u28 28),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2748,(R Z7745 u28 28),Z2748,Z2748⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3803,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z905 84),(R Z5344 u45 45),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u65 Z1703 65),(R Z6546 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2825⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4119 u14 14),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1108,(R (R Z5608 u42 42) u106 106),Z1108,Z1108⟩,⟨(R u7 Z1995 7),Z6832,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u65 Z422 65),(R Z4640 u45 45),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1250 57),(R (R Z5779 u42 42) u106 106),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u108 (R Z2291 u106 106) 108),Z7120,(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,(R Z3263 u125 125)⟩,⟨⟨Z632,(R (R (R Z5018 u14 14) u42 42) u106 106),Z632,Z632⟩,⟨(R u93 Z1484 93),Z6098,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2611,(R Z7491 u28 28),Z2611,Z2611⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3839,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z945 84),(R Z5391 u45 45),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1770,Z6662,Z1770,Z1770⟩,Z2847⟩,⟨⟨(R u7 Z314 7),(R (R Z4330 u42 42) u106 106),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1141 7),Z5640,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2049,Z6862,Z2049,Z2049⟩,(R u57 Z3020 57)⟩,⟨⟨(R Z488 u106 106),(R (R Z4789 u42 42) u106 106),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨Z1322,(R (R Z5817 u45 45) u48 48),Z1322,Z1322⟩,⟨Z2429,Z7166,Z2429,Z2429⟩,Z3323⟩,⟨⟨(R u7 Z714 7),(R Z5054 u14 14),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1574 u29 29),Z6190,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u116 Z2647 116),(R Z7589 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3883,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R (R Z5466 u42 42) u48 48) u106 106),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1822,Z6740,Z1822,Z1822⟩,Z2868⟩,⟨⟨(R u71 Z331 71),(R Z4477 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1182,(R (R Z5690 u48 48) u100 100),Z1182,Z1182⟩,⟨(R u121 Z2125 121),Z6895,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z3059 121)⟩,⟨⟨Z523,Z4897,Z523,Z523⟩,⟨Z1370,Z5856,Z1370,Z1370⟩,⟨Z2452,Z7265,Z2452,Z2452⟩,Z3373⟩,⟨⟨(R (R Z781 u14 14) u48 48),(R Z5253 u100 100),(R (R Z781 u14 14) u48 48),(R (R Z781 u14 14) u48 48)⟩,⟨(R u93 Z1595 93),(R Z6338 u80 80),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z7690 u28 28),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,Z3642⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4025,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u93 Z1058 93),(R Z5484 u45 45),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u38 Z1928 38),(R Z6786 u80 80),(R u38 Z1928 38),(R u38 Z1928 38)⟩,(R u116 Z2909 116)⟩,⟨⟨(R u71 Z364 71),(R (R Z4579 u42 42) u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1217,(R (R (R Z5763 u42 42) u45 45) u106 106),Z1217,Z1217⟩,⟨(R u108 Z2222 108),(R Z7000 u28 28),(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3231⟩,⟨⟨Z574,(R (R (R Z4981 u14 14) u42 42) u106 106),Z574,Z574⟩,⟨Z1421,(R Z5990 u28 28),Z1421,Z1421⟩,⟨(R u121 Z2544 121),(R (R Z7434 u28 28) u80 80),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3433⟩,⟨⟨Z864,(R Z5288 u45 45),Z864,Z864⟩,⟨(R (R Z1658 u80 80) u94 94),Z6426,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2757,(R Z7751 u28 28),Z2757,Z2757⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3818,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z909,(R Z5358 u100 100),Z909,Z909⟩,⟨Z1715,Z6570,Z1715,Z1715⟩,Z2829⟩,⟨⟨(R Z268 u14 14),(R Z4221 u45 45),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1118,(R (R Z5612 u42 42) u106 106),Z1118,Z1118⟩,⟨(R u71 Z2010 71),(R Z6841 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u65 Z430 65),(R Z4662 u48 48),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1271 121),(R (R Z5783 u42 42) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2332,(R Z7130 u28 28),Z2332,Z2332⟩,(R u126 Z3294 126)⟩,⟨⟨(R u93 Z644 93),(R (R Z5033 u14 14) u45 45),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z6118,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2629,(R Z7524 u28 28),Z2629,Z2629⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3859,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z969,(R Z5396 u45 45),Z969,Z969⟩,⟨Z1788,Z6713,Z1788,Z1788⟩,Z2852⟩,⟨⟨(R u71 Z318 71),(R Z4342 u48 48),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1148 7),(R (R (R (R Z5664 u42 42) u45 45) u100 100) u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2077 u100 100) u102 102),Z6875,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,(R u57 Z3030 57)⟩,⟨⟨(R Z492 u106 106),Z4832,(R Z492 u106 106),(R Z492 u106 106)⟩,⟨Z1338,(R (R Z5821 u45 45) u48 48),Z1338,Z1338⟩,⟨Z2433,(R Z7197 u80 80),Z2433,Z2433⟩,Z3333⟩,⟨⟨(R u7 Z722 7),(R (R Z5198 u42 42) u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u93 Z1581 93),Z6214,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2652,(R Z7594 u28 28),Z2652,Z2652⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3895,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1013 84),(R (R Z5470 u42 42) u106 106),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1842 u44 44) u52 52),Z6747,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,Z2875⟩,⟨⟨(R u7 Z335 7),(R (R Z4555 u42 42) u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1196,(R Z5699 u100 100),Z1196,Z1196⟩,⟨Z2189,Z6912,Z2189,Z2189⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z540,(R Z4932 u14 14),Z540,Z540⟩,⟨Z1375,Z5866,Z1375,Z1375⟩,⟨Z2488,Z7273,Z2488,Z2488⟩,Z3386⟩,⟨⟨Z811,(R (R (R Z5269 u42 42) u45 45) u106 106),Z811,Z811⟩,⟨Z1606,(R Z6362 u28 28),Z1606,Z1606⟩,⟨Z2719,Z7712,Z2719,Z2719⟩,Z3649⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4046,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1072,Z5496,Z1072,Z1072⟩,⟨(R u46 (R u38 Z1935 38) 46),Z6798,(R u46 (R u38 Z1935 38) 46),(R u46 (R u38 Z1935 38) 46)⟩,(R u116 Z2916 116)⟩,⟨⟨(R Z386 u80 80),(R (R Z4587 u42 42) u106 106),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1222,(R (R (R Z5767 u42 42) u45 45) u106 106),Z1222,Z1222⟩,⟨Z2226,Z7048,Z2226,Z2226⟩,(R Z3237 u61 61)⟩,⟨⟨(R u108 Z582 108),(R (R (R (R Z4992 u14 14) u42 42) u100 100) u106 106),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1426,Z6006,Z1426,Z1426⟩,⟨(R u121 Z2551 121),(R (R Z7445 u28 28) u80 80),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3445⟩,⟨⟨Z882,Z5299,Z882,Z882⟩,⟨(R u1 Z1668 1),Z6466,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2766 u125 125),Z7776,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3780,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z894 84),(R Z5315 u100 100),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1689 65),Z6506,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u126 Z2800 126)⟩,⟨⟨(R Z189 u100 100),(R (R Z4075 u14 14) u100 100),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1088,Z5507,Z1088,Z1088⟩,⟨(R u7 Z1981 7),Z6811,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2924⟩,⟨⟨(R u1 Z396 1),(R (R Z4621 u45 45) u48 48),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u84 Z1227 84),(R (R (R Z5772 u42 42) u48 48) u106 106),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2241,(R Z7085 u28 28),Z2241,Z2241⟩,Z3255⟩,⟨⟨Z599,(R (R Z5000 u14 14) u100 100),Z599,Z599⟩,⟨Z1432,(R Z6042 u80 80),Z1432,Z1432⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z7452 u28 28) u80 80),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3827,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z935,(R (R Z5376 u42 42) u106 106),Z935,Z935⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),Z6618,(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,Z2836⟩,⟨⟨(R Z296 u102 102),(R (R Z4273 u42 42) u106 106),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1127 u94 94),Z5624,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2019 71),Z6848,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2963 121)⟩,⟨⟨Z467,Z4691,Z467,Z467⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5788 u42 42) u106 106),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7145,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,(R u126 Z3305 126)⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R (R Z5039 u14 14) u48 48),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1553,Z6142,Z1553,Z1553⟩,⟨(R Z2637 u52 52),Z7547,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3534⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3864,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1002 84),Z5417,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1805,Z6732,Z1805,Z1805⟩,Z2859⟩,⟨⟨(R u71 Z324 71),(R (R Z4431 u42 42) u106 106),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z5669 u42 42) u100 100) u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2082 u100 100) u102 102),Z6888,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,(R u121 Z3045 121)⟩,⟨⟨Z500,(R (R Z4865 u42 42) u106 106),Z500,Z500⟩,⟨Z1358,(R Z5826 u45 45),Z1358,Z1358⟩,⟨Z2439,Z7243,Z2439,Z2439⟩,Z3351⟩,⟨⟨(R u71 Z746 71),(R Z5215 u48 48),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1586,(R Z6294 u80 80),Z1586,Z1586⟩,⟨Z2659,Z7612,Z2659,Z2659⟩,Z3611⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3947 u48 48),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1023,Z5476,Z1023,Z1023⟩,⟨Z1914,Z6759,Z1914,Z1914⟩,(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨⟨(R u7 Z340 7),(R (R Z4565 u42 42) u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1205 u20 20),(R (R (R Z5753 u42 42) u45 45) u106 106),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2213 u44 44),(R Z6972 u28 28),(R Z2213 u44 44),(R Z2213 u44 44)⟩,(R u108 Z3116 108)⟩,⟨⟨Z546,(R Z4947 u14 14),Z546,Z546⟩,⟨Z1386,Z5954,Z1386,Z1386⟩,⟨(R u57 Z2512 57),(R Z7357 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3417⟩,⟨⟨(R u65 Z843 65),(R (R Z5274 u42 42) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1637,Z6390,Z1637,Z1637⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7741 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3787,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z902 84),Z5325,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u65 Z1698 65),Z6530,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u126 Z2813 126)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4099 u14 14),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5593 u100 100),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),Z6824,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u65 Z415 65),(R Z4630 u45 45),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1239 57),(R (R Z5776 u42 42) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2287 108),Z7102,(R u108 Z2287 108),(R u108 Z2287 108)⟩,(R Z3259 u125 125)⟩,⟨⟨(R u93 Z628 93),(R (R (R Z5015 u14 14) u42 42) u106 106),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u84 Z1437 84),Z6070,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u116 Z2598 116),(R Z7467 u80 80),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3833,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z942 u20 20),(R (R Z5380 u42 42) u106 106),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R (R Z1764 u100 100) u102 102) u106 106),Z6642,(R (R (R Z1764 u100 100) u102 102) u106 106),(R (R (R Z1764 u100 100) u102 102) u106 106)⟩,Z2840⟩,⟨⟨(R u7 Z306 7),Z4289,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1135 7),(R Z5629 u45 45),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2030,Z6857,Z2030,Z2030⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z478,(R (R (R Z4741 u14 14) u42 42) u106 106),Z478,Z478⟩,⟨(R (R Z1312 u28 28) u58 58),Z5804,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2425 u45 45) u48 48),Z7153,(R (R Z2425 u45 45) u48 48),(R (R Z2425 u45 45) u48 48)⟩,Z3318⟩,⟨⟨(R u7 Z707 7),(R Z5049 u14 14),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1563,(R Z6174 u80 80),Z1563,Z1563⟩,⟨(R u116 Z2644 116),(R Z7578 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3548⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3880,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5453 u100 100),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R Z1816 u100 100),Z6737,(R Z1816 u100 100),(R Z1816 u100 100)⟩,Z2864⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4474 u42 42) u100 100) u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1172 71),(R (R Z5684 u45 45) u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2105 u42 42) u45 45),Z6892,(R (R Z2105 u42 42) u45 45),(R (R Z2105 u42 42) u45 45)⟩,(R u121 Z3056 121)⟩,⟨⟨Z518,Z4875,Z518,Z518⟩,⟨(R Z1364 u28 28),(R Z5832 u45 45),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2444,(R Z7252 u28 28),Z2444,Z2444⟩,Z3357⟩,⟨⟨Z775,(R Z5239 u45 45),Z775,Z775⟩,⟨(R u93 Z1591 93),(R Z6318 u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u116 Z2697 116),(R Z7645 u28 28),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3617⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4010 u42 42) u106 106),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u93 Z1051 93),(R (R Z5481 u45 45) u48 48),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1923,Z6774,Z1923,Z1923⟩,(R u116 Z2905 116)⟩,⟨⟨(R u7 Z344 7),(R (R Z4569 u42 42) u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1212,(R (R Z5760 u42 42) u106 106),Z1212,Z1212⟩,⟨(R u108 Z2219 108),(R Z6994 u28 28),(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R u126 Z3204 126)⟩,⟨⟨Z557,(R Z4963 u14 14),Z557,Z557⟩,⟨Z1391,Z5974,Z1391,Z1391⟩,⟨(R u121 Z2538 121),(R Z7415 u80 80),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3427⟩,⟨⟨(R u65 Z854 65),Z5283,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1654 u94 94),Z6414,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2749,(R Z7747 u28 28),Z2749,Z2749⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3805,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z906 84),(R (R (R Z5353 u42 42) u100 100) u106 106),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u65 Z1704 65),(R Z6550 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2826⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4191,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1112,(R (R (R Z5609 u42 42) u45 45) u106 106),Z1112,Z1112⟩,⟨(R u7 Z1996 7),Z6834,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u65 Z424 65),(R Z4651 u48 48),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1265 121),(R (R Z5780 u42 42) u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 (R (R Z2292 u100 100) u106 106) 108),Z7123,(R u108 (R (R Z2292 u100 100) u106 106) 108),(R u108 (R (R Z2292 u100 100) u106 106) 108)⟩,(R u126 Z3291 126)⟩,⟨⟨(R u93 Z635 93),(R (R (R Z5019 u14 14) u42 42) u106 106),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u93 Z1485 93),Z6102,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2613,(R Z7502 u28 28),Z2613,Z2613⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3840,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z947 84),(R Z5392 u45 45),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1773,Z6670,Z1773,Z1773⟩,Z2848⟩,⟨⟨(R u7 Z315 7),(R (R Z4331 u42 42) u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1143 7),Z5645,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2055 u48 48),Z6864,(R Z2055 u48 48),(R Z2055 u48 48)⟩,(R u57 Z3021 57)⟩,⟨⟨(R Z489 u106 106),Z4804,(R Z489 u106 106),(R Z489 u106 106)⟩,⟨Z1328,(R (R Z5818 u45 45) u48 48),Z1328,Z1328⟩,⟨Z2430,(R (R Z7192 u28 28) u80 80),Z2430,Z2430⟩,Z3325⟩,⟨⟨(R u7 Z716 7),(R Z5055 u14 14),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1578,(R Z6194 u28 28),Z1578,Z1578⟩,⟨(R u116 Z2648 116),(R Z7590 u28 28),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3884,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1010 84),(R (R Z5467 u42 42) u106 106),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1825,Z6741,Z1825,Z1825⟩,Z2872⟩,⟨⟨(R u71 Z332 71),(R (R Z4483 u45 45) u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1184,(R Z5696 u100 100),Z1184,Z1184⟩,⟨(R u121 Z2126 121),Z6896,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z3060 121)⟩,⟨⟨Z525,(R (R Z4925 u14 14) u100 100),Z525,Z525⟩,⟨Z1372,Z5857,Z1372,Z1372⟩,⟨Z2453,Z7267,Z2453,Z2453⟩,Z3382⟩,⟨⟨(R (R Z782 u14 14) u48 48),(R Z5256 u100 100),(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨Z1597,(R Z6346 u80 80),Z1597,Z1597⟩,⟨(R u116 (R u84 Z2707 84) 116),Z7705,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,Z3644⟩⟩,⟨⟨⟨Z141,Z4030,Z141,Z141⟩,⟨(R u93 Z1060 93),(R Z5485 u45 45),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u46 (R u38 Z1929 38) 46),(R Z6788 u80 80),(R u46 (R u38 Z1929 38) 46),(R u46 (R u38 Z1929 38) 46)⟩,(R u116 Z2910 116)⟩,⟨⟨(R u71 Z366 71),(R (R Z4582 u42 42) u106 106),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1219 84),(R (R (R Z5764 u42 42) u45 45) u106 106),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 Z2223 108),Z7016,(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z575,(R (R Z4983 u14 14) u45 45),Z575,Z575⟩,⟨(R u84 Z1422 84),Z5994,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u121 Z2547 121),(R Z7436 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3437⟩,⟨⟨Z869,(R Z5289 u45 45),Z869,Z869⟩,⟨Z1659,Z6430,Z1659,Z1659⟩,⟨Z2758,(R Z7753 u28 28),Z2758,Z2758⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z910,(R Z5362 u100 100),Z910,Z910⟩,⟨(R u38 Z1718 38),Z6574,(R u38 Z1718 38),(R u38 Z1718 38)⟩,Z2830⟩,⟨⟨Z287,(R Z4227 u48 48),Z287,Z287⟩,⟨Z1121,(R (R Z5613 u42 42) u106 106),Z1121,Z1121⟩,⟨(R u71 Z2012 71),(R Z6842 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u65 Z431 65),(R Z4666 u48 48),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z5784 u42 42) u106 106),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2334,(R Z7132 u28 28),Z2334,Z2334⟩,(R u126 Z3301 126)⟩,⟨⟨Z647,(R (R Z5035 u14 14) u45 45),Z647,Z647⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z6126,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2632,(R Z7526 u28 28),Z2632,Z2632⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3860,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z998 84),(R Z5399 u48 48),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1789,(R Z6721 u28 28),Z1789,Z1789⟩,Z2853⟩,⟨⟨(R u71 Z319 71),Z4347,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1149 7),(R (R (R (R Z5665 u42 42) u48 48) u100 100) u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2078 u100 100) u102 102),Z6884,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,(R u57 Z3031 57)⟩,⟨⟨Z493,(R (R (R Z4839 u42 42) u100 100) u106 106),Z493,Z493⟩,⟨(R Z1339 u94 94),(R (R Z5822 u45 45) u48 48),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2434,Z7210,Z2434,Z2434⟩,Z3335⟩,⟨⟨(R u7 Z723 7),(R Z5200 u45 45),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u93 Z1582 93),Z6222,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2655,(R Z7596 u28 28),Z2655,Z2655⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3923,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5471 u42 42) u106 106),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z6749 u80 80),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,Z2876⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4559 u42 42) u45 45) u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1197,(R Z5701 u100 100),Z1197,Z1197⟩,⟨Z2200,(R (R Z6936 u28 28) u80 80),Z2200,Z2200⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨Z541,(R Z4936 u14 14),Z541,Z541⟩,⟨Z1377,Z5868,Z1377,Z1377⟩,⟨(R u108 Z2497 108),Z7275,(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3388⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5270 u42 42) u48 48) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1614,Z6366,Z1614,Z1614⟩,⟨Z2735,Z7713,Z2735,Z2735⟩,Z3651⟩⟩,⟨⟨⟨Z163,(R Z4055 u14 14),Z163,Z163⟩,⟨Z1076,Z5498,Z1076,Z1076⟩,⟨(R u38 Z1937 38),Z6799,(R u38 Z1937 38),(R u38 Z1937 38)⟩,(R u116 Z2917 116)⟩,⟨⟨Z387,Z4602,Z387,Z387⟩,⟨Z1223,(R (R (R Z5768 u42 42) u48 48) u106 106),Z1223,Z1223⟩,⟨Z2230,(R (R Z7072 u28 28) u80 80),Z2230,Z2230⟩,Z3242⟩,⟨⟨(R u108 Z587 108),(R (R (R Z4995 u14 14) u48 48) u100 100),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1427,Z6010,Z1427,Z1427⟩,⟨Z2556,(R (R Z7446 u28 28) u80 80),Z2556,Z2556⟩,Z3446⟩,⟨⟨Z884,Z5305,Z884,Z884⟩,⟨(R u1 Z1672 1),Z6482,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2767 u125 125),Z7777,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3783,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z897,(R (R Z5317 u42 42) u106 106),Z897,Z897⟩,⟨(R u65 Z1692 65),Z6510,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u126 Z2803 126)⟩,⟨⟨Z194,(R (R (R Z4083 u14 14) u42 42) u106 106),Z194,Z194⟩,⟨(R Z1097 u30 30),Z5508,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1984 7),Z6813,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2928⟩,⟨⟨(R u1 Z398 1),(R Z4625 u45 45),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1228,(R (R (R Z5773 u42 42) u48 48) u106 106),Z1228,Z1228⟩,⟨(R u108 Z2274 108),Z7090,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3256⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R (R Z5012 u14 14) u42 42) u106 106),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1433,Z6046,Z1433,Z1433⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7461 u80 80),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3828,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z938 u20 20),(R (R Z5377 u42 42) u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1761 u100 100) u102 102),Z6626,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,Z2837⟩,⟨⟨(R Z298 u102 102),(R (R Z4275 u42 42) u106 106),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1128 u94 94),(R (R Z5625 u45 45) u48 48),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2021 71),Z6849,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z469,Z4711,Z469,Z469⟩,⟨Z1288,(R Z5791 u45 45),Z1288,Z1288⟩,⟨(R (R Z2346 u110 110) u125 125),Z7147,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,(R u126 Z3306 126)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5040 u14 14) u48 48),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1559,Z6150,Z1559,Z1559⟩,⟨(R u116 Z2640 116),Z7549,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3866,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5433 u42 42) u106 106),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R Z1813 u100 100),(R Z6733 u80 80),(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2860⟩,⟨⟨(R u71 Z325 71),Z4434,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5670 u42 42) u100 100) u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2083,Z6889,Z2083,Z2083⟩,(R u121 Z3047 121)⟩,⟨⟨Z503,(R (R Z4866 u42 42) u106 106),Z503,Z503⟩,⟨Z1361,(R Z5827 u45 45),Z1361,Z1361⟩,⟨Z2440,(R Z7248 u28 28),Z2440,Z2440⟩,Z3352⟩,⟨⟨(R u71 Z748 71),Z5220,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1588,(R Z6298 u80 80),Z1588,Z1588⟩,⟨Z2665,Z7613,Z2665,Z2665⟩,Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3998,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1044 u29 29),Z5478,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z1919 u102 102),(R Z6769 u28 28),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨(R u7 Z341 7),(R (R Z4566 u42 42) u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1207 u20 20),(R (R (R Z5754 u42 42) u48 48) u106 106),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2214 u44 44),(R Z6982 u28 28),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u116 (R u108 Z3117 108) 116)⟩,⟨⟨Z547,(R Z4950 u14 14),Z547,Z547⟩,⟨Z1388,Z5958,Z1388,Z1388⟩,⟨(R u57 Z2515 57),Z7377,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3422⟩,⟨⟨(R u65 Z845 65),(R (R Z5275 u42 42) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1639,Z6398,Z1639,Z1639⟩,⟨(R Z2745 u61 61),(R Z7742 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3789,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z903 84),(R Z5340 u100 100),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u65 Z1700 65),(R Z6538 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u126 Z2816 126)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4107 u14 14),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1103,(R Z5594 u100 100),Z1103,Z1103⟩,⟨(R u7 Z1992 7),(R Z6829 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u65 Z418 65),(R Z4632 u45 45),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1244 57),(R (R Z5777 u42 42) u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 (R (R Z2289 u100 100) u106 106) 108),Z7106,(R u108 (R (R Z2289 u100 100) u106 106) 108),(R u108 (R (R Z2289 u100 100) u106 106) 108)⟩,(R Z3260 u125 125)⟩,⟨⟨Z629,(R (R (R Z5016 u14 14) u42 42) u106 106),Z629,Z629⟩,⟨(R u84 Z1438 84),Z6074,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u116 Z2599 116),(R Z7468 u80 80),(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3835,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z943,(R (R Z5381 u42 42) u106 106),Z943,Z943⟩,⟨Z1765,Z6650,Z1765,Z1765⟩,Z2842⟩,⟨⟨(R u7 Z309 7),Z4291,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1137 7),(R Z5631 u45 45),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2036,Z6858,Z2036,Z2036⟩,Z3018⟩,⟨⟨Z480,(R Z4742 u14 14),Z480,Z480⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5810,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2426 u48 48),Z7155,(R Z2426 u48 48),(R Z2426 u48 48)⟩,Z3319⟩,⟨⟨(R u7 Z710 7),(R Z5052 u14 14),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1571,Z6178,Z1571,Z1571⟩,⟨(R u116 Z2645 116),Z7585,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1007 84),(R (R Z5464 u42 42) u106 106),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1817,(R Z6738 u28 28),Z1817,Z1817⟩,Z2865⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4475 u42 42) u100 100) u106 106),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1174 71),(R (R Z5685 u45 45) u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2121 121),Z6893,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z3057 121)⟩,⟨⟨Z519,Z4891,Z519,Z519⟩,⟨(R Z1365 u28 28),(R Z5836 u45 45),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2449,(R Z7254 u28 28),Z2449,Z2449⟩,Z3359⟩,⟨⟨(R Z779 u14 14),(R (R (R Z5248 u42 42) u100 100) u106 106),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u93 Z1592 93),(R Z6322 u80 80),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z7667,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,Z3619⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4014,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u93 Z1054 93),(R Z5482 u45 45),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u38 Z1925 38),(R (R Z6783 u28 28) u80 80),(R u38 Z1925 38),(R u38 Z1925 38)⟩,Z2907⟩,⟨⟨(R u71 Z361 71),(R (R Z4571 u42 42) u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1213 84),(R (R (R (R Z5761 u42 42) u45 45) u48 48) u106 106),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u108 Z2220 108),(R Z6995 u28 28),(R u108 Z2220 108),(R u108 Z2220 108)⟩,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4964 u14 14),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1392,Z5978,Z1392,Z1392⟩,⟨(R u121 Z2541 121),(R Z7416 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3428⟩,⟨⟨(R u65 Z856 65),(R Z5286 u45 45),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1655 u80 80) u94 94),Z6418,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2752,(R Z7748 u28 28),Z2752,Z2752⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3806,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z907,(R (R Z5355 u45 45) u100 100),Z907,Z907⟩,⟨Z1706,(R Z6558 u28 28),Z1706,Z1706⟩,Z2827⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4213 u42 42) u106 106),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1114,(R (R (R Z5610 u42 42) u48 48) u106 106),Z1114,Z1114⟩,⟨(R u7 Z1997 7),(R Z6839 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u65 Z427 65),(R Z4654 u48 48),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R (R Z5781 u42 42) u106 106),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u108 (R Z2293 u100 100) 108),(R Z7128 u28 28),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,(R u126 Z3292 126)⟩,⟨⟨(R u93 Z637 93),(R (R (R Z5020 u14 14) u42 42) u106 106),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u93 Z1487 93),(R Z6110 u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2625,(R Z7512 u28 28),Z2625,Z2625⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3854,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z948 84),(R Z5393 u45 45),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1782,Z6678,Z1782,Z1782⟩,Z2849⟩,⟨⟨(R u7 Z316 7),(R (R Z4332 u42 42) u106 106),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1145 7),Z5650,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2064,Z6866,Z2064,Z2064⟩,(R u57 Z3022 57)⟩,⟨⟨(R Z490 u106 106),Z4807,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1336 u94 94),(R (R Z5819 u45 45) u48 48),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2431,(R Z7194 u80 80),Z2431,Z2431⟩,Z3326⟩,⟨⟨(R u7 Z719 7),(R Z5056 u14 14),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1579 u29 29),Z6202,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u116 Z2649 116),(R Z7591 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3885,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R Z5468 u42 42) u106 106),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1831,Z6743,Z1831,Z1831⟩,Z2873⟩,⟨⟨(R u71 Z333 71),(R Z4506 u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1186,(R Z5697 u100 100),Z1186,Z1186⟩,⟨(R u121 Z2128 121),Z6898,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3069⟩,⟨⟨Z529,(R (R (R Z4927 u14 14) u42 42) u106 106),Z529,Z529⟩,⟨Z1373,Z5861,Z1373,Z1373⟩,⟨(R u108 Z2485 108),Z7269,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3384⟩,⟨⟨(R Z783 u48 48),(R Z5257 u100 100),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1598,Z6350,Z1598,Z1598⟩,⟨(R u116 (R u84 Z2710 84) 116),Z7707,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,Z3645⟩⟩,⟨⟨⟨Z156,Z4038,Z156,Z156⟩,⟨(R u93 Z1064 93),(R Z5486 u45 45),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u38 Z1931 38),(R Z6790 u80 80),(R u38 Z1931 38),(R u38 Z1931 38)⟩,(R u116 Z2911 116)⟩,⟨⟨(R u71 Z367 71),(R (R Z4583 u42 42) u106 106),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u84 Z1220 84),(R (R (R Z5765 u42 42) u45 45) u106 106),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u108 Z2224 108),(R Z7043 u28 28),(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u108 Z576 108),(R Z4986 u14 14),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1423,Z5998,Z1423,Z1423⟩,⟨(R u121 Z2548 121),(R Z7437 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3441⟩,⟨⟨Z873,(R Z5294 u48 48),Z873,Z873⟩,⟨(R u1 Z1663 1),Z6438,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2761,(R Z7754 u28 28),Z2761,Z2761⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3824,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z915,(R (R Z5373 u42 42) u106 106),Z915,Z915⟩,⟨(R u38 Z1724 38),Z6602,(R u38 Z1724 38),(R u38 Z1724 38)⟩,Z2832⟩,⟨⟨Z290,Z4231,Z290,Z290⟩,⟨(R Z1123 u94 94),(R (R Z5614 u42 42) u106 106),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2013 71),(R Z6843 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z2957 121)⟩,⟨⟨Z436,(R Z4671 u48 48),Z436,Z436⟩,⟨(R u121 Z1276 121),(R (R Z5785 u42 42) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2336,(R Z7134 u28 28),Z2336,Z2336⟩,(R u126 Z3302 126)⟩,⟨⟨Z683,(R (R Z5036 u14 14) u48 48),Z683,Z683⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z6130 u28 28),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2633,Z7539,Z2633,Z2633⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3861,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z999 84),(R Z5402 u48 48),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1790,Z6723,Z1790,Z1790⟩,Z2854⟩,⟨⟨(R u71 Z320 71),Z4359,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z5666 u42 42) u100 100) u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2079 u100 100) u102 102),Z6885,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,(R u57 Z3032 57)⟩,⟨⟨Z496,(R Z4848 u100 100),Z496,Z496⟩,⟨(R Z1340 u94 94),(R Z5823 u45 45),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2435,(R Z7217 u28 28),Z2435,Z2435⟩,Z3337⟩,⟨⟨(R u7 Z725 7),(R Z5210 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u93 Z1583 93),Z6230,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2656,Z7605,Z2656,Z2656⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3927 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5472 u42 42) u106 106),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1871,(R Z6754 u28 28),Z1871,Z1871⟩,Z2877⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4562 u42 42) u48 48) u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1198,(R Z5702 u100 100),Z1198,Z1198⟩,⟨Z2204,(R Z6949 u28 28),Z2204,Z2204⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z543,(R (R Z4940 u14 14) u100 100),Z543,Z543⟩,⟨Z1379,Z5869,Z1379,Z1379⟩,⟨(R (R Z2504 u80 80) u110 110),Z7284,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,Z3390⟩,⟨⟨(R u1 Z817 1),(R (R Z5271 u42 42) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6370,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7733 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3656⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4059 u14 14),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1077,Z5501,Z1077,Z1077⟩,⟨(R u46 (R u38 Z1939 38) 46),(R Z6808 u28 28),(R u46 (R u38 Z1939 38) 46),(R u46 (R u38 Z1939 38) 46)⟩,Z2920⟩,⟨⟨(R u1 Z389 1),Z4610,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1224,(R (R (R Z5769 u42 42) u48 48) u106 106),Z1224,Z1224⟩,⟨Z2232,(R Z7074 u80 80),Z2232,Z2232⟩,Z3245⟩,⟨⟨(R u108 Z588 108),(R (R Z4997 u14 14) u100 100),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u84 Z1428 84),Z6018,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2560,(R (R Z7447 u28 28) u80 80),Z2560,Z2560⟩,Z3449⟩,⟨⟨(R Z887 u20 20),Z5306,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u1 Z1674 1),(R Z6494 u28 28),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2769 u125 125),Z7798,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3784,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z899,(R Z5319 u45 45),Z899,Z899⟩,⟨(R u65 Z1694 65),Z6514,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u126 Z2807 126)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4091 u14 14) u45 45),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z5588 u42 42) u100 100) u106 106),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1986 7),(R Z6819 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u1 Z401 1),(R Z4627 u45 45),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1232,(R (R Z5774 u42 42) u106 106),Z1232,Z1232⟩,⟨(R u108 Z2275 108),(R Z7097 u28 28),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3257⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R (R (R (R Z5013 u14 14) u42 42) u45 45) u106 106),(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨(R u84 Z1434 84),Z6050,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u116 Z2587 116),(R Z7463 u80 80),(R u116 Z2587 116),(R u116 Z2587 116)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3829,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z940 u20 20),(R (R Z5378 u42 42) u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1762 u100 100) u106 106),Z6630,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,Z2838⟩,⟨⟨(R u7 Z304 7),(R Z4284 u45 45),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1129,(R Z5626 u45 45),Z1129,Z1129⟩,⟨(R u71 Z2022 71),Z6851,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z472,Z4719,Z472,Z472⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5792 u45 45),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2401,Z7149,Z2401,Z2401⟩,Z3315⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R Z5044 u14 14),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨Z1560,Z6158,Z1560,Z1560⟩,⟨(R u116 Z2642 116),Z7558,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3868,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1004 84),(R (R (R Z5444 u42 42) u100 100) u106 106),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1814 u100 100),Z6734,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2862⟩,⟨⟨(R u71 Z326 71),(R Z4442 u48 48),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z5671 u42 42) u100 100) u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2097 57),Z6890,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u121 Z3048 121)⟩,⟨⟨Z514,Z4870,Z514,Z514⟩,⟨(R Z1362 u28 28),(R Z5829 u45 45),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2441,(R Z7249 u28 28),Z2441,Z2441⟩,Z3353⟩,⟨⟨(R u71 Z749 71),(R Z5235 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1589,(R Z6306 u80 80),Z1589,Z1589⟩,⟨(R u116 Z2693 116),(R Z7633 u28 28),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3615⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4002 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1046,Z5479,Z1046,Z1046⟩,⟨(R Z1920 u102 102),Z6771,(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨(R u7 Z342 7),(R (R Z4567 u42 42) u106 106),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1209 84),(R (R Z5756 u42 42) u106 106),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u108 Z2216 108),(R Z6992 u28 28),(R u108 Z2216 108),(R u108 Z2216 108)⟩,(R u126 Z3200 126)⟩,⟨⟨Z548,(R (R (R Z4956 u14 14) u42 42) u106 106),Z548,Z548⟩,⟨Z1389,Z5962,Z1389,Z1389⟩,⟨(R u57 Z2518 57),(R (R Z7401 u28 28) u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3424⟩,⟨⟨(R u65 Z847 65),(R (R Z5276 u42 42) u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1641,Z6406,Z1641,Z1641⟩,⟨Z2746,(R Z7743 u28 28),Z2746,Z2746⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3801,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z904 84),(R (R Z5342 u42 42) u106 106),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u65 Z1701 65),(R Z6542 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2821 u102 102)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4111 u14 14),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1105,(R Z5595 u100 100),Z1105,Z1105⟩,⟨(R u7 Z1993 7),Z6831,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u65 Z421 65),(R Z4639 u45 45),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1245 57),(R (R Z5778 u42 42) u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 (R (R Z2290 u100 100) u106 106) 108),(R Z7118 u28 28),(R u108 (R (R Z2290 u100 100) u106 106) 108),(R u108 (R (R Z2290 u100 100) u106 106) 108)⟩,(R Z3261 u125 125)⟩,⟨⟨(R u93 Z631 93),(R (R (R Z5017 u14 14) u42 42) u106 106),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1443,Z6090,Z1443,Z1443⟩,⟨(R u116 Z2602 116),(R Z7469 u80 80),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3837,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z944 84),Z5388,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1768,Z6654,Z1768,Z1768⟩,Z2843⟩,⟨⟨(R u7 Z312 7),Z4303,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1139 7),Z5639,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u38 Z2042 38),Z6860,(R u38 Z2042 38),(R u38 Z2042 38)⟩,(R u57 Z3019 57)⟩,⟨⟨Z483,(R (R Z4774 u42 42) u106 106),Z483,Z483⟩,⟨Z1317,Z5816,Z1317,Z1317⟩,⟨Z2428,Z7164,Z2428,Z2428⟩,Z3321⟩,⟨⟨(R u7 Z713 7),(R Z5053 u14 14),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1572,Z6182,Z1572,Z1572⟩,⟨(R u116 Z2646 116),(R Z7588 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3882,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1008 84),(R (R (R Z5465 u42 42) u45 45) u106 106),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1819,Z6739,Z1819,Z1819⟩,Z2866⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4476 u42 42) u100 100) u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1175 71),(R (R Z5686 u45 45) u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2123 121),Z6894,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z3058 121)⟩,⟨⟨Z522,Z4893,Z522,Z522⟩,⟨(R Z1366 u28 28),(R Z5848 u48 48),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2451,(R Z7256 u28 28),Z2451,Z2451⟩,Z3372⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R (R Z5250 u45 45) u100 100),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R u93 Z1594 93),(R Z6330 u80 80),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z7689 u28 28),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z3620⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4022 u48 48),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1056,(R Z5483 u45 45),Z1056,Z1056⟩,⟨(R u46 (R u38 Z1926 38) 46),(R Z6785 u80 80),(R u46 (R u38 Z1926 38) 46),(R u46 (R u38 Z1926 38) 46)⟩,Z2908⟩,⟨⟨(R u71 Z363 71),(R (R Z4575 u42 42) u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1215 84),(R (R (R Z5762 u42 42) u45 45) u106 106),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u108 Z2221 108),(R Z6996 u28 28),(R u108 Z2221 108),(R u108 Z2221 108)⟩,Z3211⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z4979 u14 14) u100 100),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1393,Z5986,Z1393,Z1393⟩,⟨(R u121 Z2542 121),(R Z7418 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3430⟩,⟨⟨Z859,(R Z5287 u45 45),Z859,Z859⟩,⟨(R (R Z1656 u80 80) u94 94),Z6422,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2755,(R Z7749 u28 28),Z2755,Z2755⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3809,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z908,(R (R Z5356 u48 48) u100 100),Z908,Z908⟩,⟨Z1712,(R Z6566 u28 28),Z1712,Z1712⟩,Z2828⟩,⟨⟨Z247,(R (R Z4215 u42 42) u106 106),Z247,Z247⟩,⟨Z1115,(R (R Z5611 u42 42) u106 106),Z1115,Z1115⟩,⟨(R u71 Z2007 71),(R Z6840 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u65 Z428 65),(R Z4659 u48 48),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1270 121),(R (R Z5782 u42 42) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 (R (R Z2294 u100 100) u106 106) 108),(R Z7129 u28 28),(R u108 (R (R Z2294 u100 100) u106 106) 108),(R u108 (R (R Z2294 u100 100) u106 106) 108)⟩,(R u126 Z3293 126)⟩,⟨⟨(R u93 Z641 93),(R (R Z5030 u14 14) u45 45),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u93 Z1490 93),Z6114,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2626,(R Z7523 u28 28),Z2626,Z2626⟩,Z3519⟩⟩,⟨⟨⟨Z35,Z3858,Z35,Z35⟩,⟨(R u84 Z952 84),(R Z5394 u45 45),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1787,Z6706,Z1787,Z1787⟩,Z2850⟩,⟨⟨(R u7 Z317 7),Z4334,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1146 7),(R (R (R Z5663 u42 42) u100 100) u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2076,Z6868,Z2076,Z2076⟩,(R u57 Z3029 57)⟩,⟨⟨(R Z491 u106 106),(R (R Z4828 u42 42) u106 106),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R Z1337 u94 94),(R (R Z5820 u45 45) u48 48),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2432,(R Z7195 u80 80),Z2432,Z2432⟩,Z3328⟩,⟨⟨(R u7 Z720 7),(R Z5196 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u93 Z1580 93),Z6206,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2651,(R Z7592 u28 28),Z2651,Z2651⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3886,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5469 u42 42) u106 106),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R (R Z1839 u44 44) u52 52),Z6745,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,Z2874⟩,⟨⟨Z334,(R Z4510 u100 100),Z334,Z334⟩,⟨Z1191,(R Z5698 u100 100),Z1191,Z1191⟩,⟨(R Z2131 u106 106),Z6900,(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3071⟩,⟨⟨Z535,(R (R Z4929 u14 14) u45 45),Z535,Z535⟩,⟨Z1374,Z5864,Z1374,Z1374⟩,⟨(R u108 Z2486 108),Z7271,(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3385⟩,⟨⟨(R (R Z784 u14 14) u48 48),(R (R Z5268 u42 42) u106 106),(R (R Z784 u14 14) u48 48),(R (R Z784 u14 14) u48 48)⟩,⟨Z1604,Z6358,Z1604,Z1604⟩,⟨(R u116 (R Z2713 u100 100) 116),Z7709,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,Z3647⟩⟩,⟨⟨⟨Z159,Z4042,Z159,Z159⟩,⟨(R u93 Z1067 93),(R Z5490 u48 48),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u46 (R u38 Z1933 38) 46),(R Z6796 u28 28),(R u46 (R u38 Z1933 38) 46),(R u46 (R u38 Z1933 38) 46)⟩,Z2914⟩,⟨⟨(R u71 Z370 71),(R (R Z4586 u42 42) u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1221 84),(R (R (R Z5766 u42 42) u45 45) u106 106),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u108 Z2225 108),Z7045,(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u108 Z581 108),(R Z4990 u14 14),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u84 Z1425 84),Z6002,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u121 Z2550 121),(R (R Z7444 u28 28) u80 80),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3443⟩,⟨⟨Z881,(R Z5297 u48 48),Z881,Z881⟩,⟨(R u1 Z1666 1),Z6446,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2764,(R Z7762 u28 28),Z2764,Z2764⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3825,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z917,(R (R (R Z5374 u42 42) u45 45) u106 106),Z917,Z917⟩,⟨(R u38 Z1731 38),Z6606,(R u38 Z1731 38),(R u38 Z1731 38)⟩,Z2833⟩,⟨⟨Z294,Z4239,Z294,Z294⟩,⟨(R Z1124 u94 94),(R (R Z5615 u42 42) u106 106),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2016 71),(R Z6845 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2961 121)⟩,⟨⟨Z440,Z4679,Z440,Z440⟩,⟨(R u121 Z1277 121),(R (R Z5786 u42 42) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7136 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,(R u126 Z3303 126)⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R (R Z5037 u14 14) u48 48),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z6134,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R Z2634 u52 52),Z7541,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3530⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3862,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5407,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1791,Z6724,Z1791,Z1791⟩,Z2855⟩,⟨⟨(R u71 Z321 71),(R Z4423 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z5667 u42 42) u100 100) u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2080 u102 102),(R Z6886 u80 80),(R Z2080 u102 102),(R Z2080 u102 102)⟩,(R u57 Z3033 57)⟩,⟨⟨Z497,(R (R Z4862 u42 42) u106 106),Z497,Z497⟩,⟨Z1341,(R Z5824 u45 45),Z1341,Z1341⟩,⟨Z2437,Z7222,Z2437,Z2437⟩,Z3339⟩,⟨⟨(R u71 Z742 71),(R (R Z5212 u42 42) u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1584,Z6242,Z1584,Z1584⟩,⟨Z2657,Z7607,Z2657,Z2657⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3935 u42 42) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5473 u45 45),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R Z1897 u45 45),Z6756,(R Z1897 u45 45),(R Z1897 u45 45)⟩,Z2878⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4563 u42 42) u48 48) u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1202,(R Z5704 u100 100),Z1202,Z1202⟩,⟨Z2207,Z6958,Z2207,Z2207⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z544,(R (R (R Z4942 u14 14) u42 42) u106 106),Z544,Z544⟩,⟨Z1384,Z5871,Z1384,Z1384⟩,⟨Z2507,(R Z7322 u28 28),Z2507,Z2507⟩,Z3413⟩,⟨⟨(R u1 Z821 1),(R (R Z5272 u42 42) u106 106),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6374,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7734 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3658⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4063 u14 14),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1079,Z5502,Z1079,Z1079⟩,⟨(R u46 (R u38 Z1942 38) 46),Z6809,(R u46 (R u38 Z1942 38) 46),(R u46 (R u38 Z1942 38) 46)⟩,(R u116 Z2921 116)⟩,⟨⟨(R u1 Z392 1),Z4614,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1225 84),(R (R (R Z5770 u42 42) u48 48) u106 106),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2233,(R Z7075 u80 80),Z2233,Z2233⟩,Z3246⟩,⟨⟨(R u108 Z592 108),(R (R Z4998 u14 14) u100 100),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R u84 Z1429 84),Z6026,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z7448 u28 28) u80 80),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3469⟩,⟨⟨(R u84 Z891 84),Z5310,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u1 Z1675 1),Z6498,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2770 u125 125),Z7809,(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3776⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32350 ok32350)
