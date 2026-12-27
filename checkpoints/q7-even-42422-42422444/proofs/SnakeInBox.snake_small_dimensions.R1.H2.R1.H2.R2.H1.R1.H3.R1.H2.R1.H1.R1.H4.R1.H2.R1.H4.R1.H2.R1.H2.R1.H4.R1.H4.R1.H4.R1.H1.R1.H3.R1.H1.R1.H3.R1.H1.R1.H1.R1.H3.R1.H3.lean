import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s26489 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 774704904928591900) (lf 155655) (lf 155655)) (node (lf 101716973740197) (lf 1035944470984310868) (lf 101716973740197) (lf 101716973740197)) (node (lf 9224371956933029675210) (lf 7969885227341442498568) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244351) (lf 1071978764487688286) (lf 3244351) (lf 3244351))) (node (node (lf 3422740499) (lf 8043744281021662281772) (lf 3422740499) (lf 3422740499)) (node (lf 106115691372703) (lf 1130525561656688652) (lf 106115691372703) (lf 106115691372703)) (node (lf 1071983720075411622) (lf 675621310113693716) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3539321)) (node (node (lf 14966579351) (lf 7822284278442500816950) (lf 14966579351) (lf 14966579351)) (node (lf 14564270217) (lf 1103483074916057126) (lf 14564270217) (lf 14564270217)) (node (lf 1666396739890462770) (lf 6493992586751244533782) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 119857237147676)) (node (node (lf 26941055131685) (lf 8855392024062220468288) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107603027) (lf 7969624018563054534664) (lf 6107603027) (lf 6107603027)) (node (lf 3260675) (lf 7305739406784581795878) (lf 3260675) (lf 3260675)) (lf 12885770304))) (node (node (node (lf 1613989) (lf 864776898818342940) (lf 1613989) (lf 1613989)) (node (lf 9076653869361651925158) (lf 8486529214475047567450) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12913148743045081579550) (lf 6789068428839538032652) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3457357)) (node (node (lf 118209782210711) (lf 7527091336166825705524) (lf 118209782210711) (lf 118209782210711)) (node (lf 4765294659) (lf 1130493676490096662) (lf 4765294659) (lf 4765294659)) (node (lf 8121098345) (lf 738671705165398036) (lf 8121098345) (lf 8121098345)) (lf 918828887084204043)) (node (node (lf 12148121765) (lf 8043744286519220420662) (lf 12148121765) (lf 12148121765)) (node (lf 14631403723) (lf 138000118644778) (lf 14631403723) (lf 14631403723)) (node (lf 2040053) (lf 6789149501329412243482) (lf 2040053) (lf 2040053)) (lf 126455380754476)) (node (node (lf 130304007577765) (lf 1080969472141819968) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510330671253) (lf 6051207670890045292552) (lf 121510330671253) (lf 121510330671253)) (node (lf 3293455) (lf 7010555475006696325162) (lf 3293455) (lf 3293455)) (lf 119860458373196))) (node (node (node (lf 9887797112474236461066) (lf 9150666010240467468316) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 136901614297269) (lf 136347898544234) (lf 136901614297269) (lf 136901614297269)) (node (lf 6913040483) (lf 738667307118886924) (lf 6913040483) (lf 6913040483)) (lf 3211615)) (node (node (lf 102265185861787) (lf 900818889976905780) (lf 102265185861787) (lf 102265185861787)) (node (lf 1026937276964864197) (lf 1130504671874973722) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 62129856929895) (lf 7969741118750436147220) (lf 62129856929895) (lf 62129856929895)) (lf 1116994970222805003)) (node (node (lf 3825606695) (lf 1116992771602710582) (lf 3825606695) (lf 3825606695)) (node (lf 8707854107422429315212) (lf 138001058168888) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577781975) (lf 6494001601647080685604) (lf 16577781975) (lf 16577781975)) (lf 12080627764)) (node (node (lf 7449468967) (lf 8855464086054305038408) (lf 7449468967) (lf 7449468967)) (node (lf 118211661586583) (lf 7305649318299359805448) (lf 118211661586583) (lf 118211661586583)) (node (lf 3244321) (lf 972874283515314224) (lf 3244321) (lf 3244321)) (lf 125358687682646))) (node (node (node (lf 1140957193) (lf 7379562415175108132908) (lf 1140957193) (lf 1140957193)) (node (lf 1126004372998078634) (lf 1130522262853320712) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1099008066820260004) (lf 7453250294686092181516) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3441003)) (node (node (lf 120956816359564) (lf 1026919679543509044) (lf 120956816359564) (lf 120956816359564)) (node (lf 48933166964805) (lf 138003608223776) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040902862) (lf 882786897804951572) (lf 16040902862) (lf 16040902862)) (lf 1117018059967332363)) (node (node (lf 10920940896786848202788) (lf 981886980462428218) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 16040714439) (lf 1130522267282505802) (lf 16040714439) (lf 16040714439)) (node (lf 137455329968348) (lf 7231952429390097743908) (lf 137455329968348) (lf 137455329968348)) (lf 116560715481146)) (node (node (lf 131953275011216) (lf 8043744298613848326220) (lf 131953275011216) (lf 131953275011216)) (node (lf 14564384969) (lf 7305703361494888349704) (lf 14564384969) (lf 14564384969)) (node (lf 3522861) (lf 8191246189211708604484) (lf 3522861) (lf 3522861)) (lf 15301853284)))) (node (node (node (node (lf 548883) (lf 8486313007608072929308) (lf 548883) (lf 548883)) (node (lf 9002839869819446395028) (lf 1080980467258097748) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1810651) (lf 8191327221019652587528) (lf 1810651) (lf 1810651)) (lf 3195205)) (node (node (lf 1243039678521843730) (lf 981879285223211052) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 105565935550622) (lf 1130488178797658132) (lf 105565935550622) (lf 105565935550622)) (node (lf 62129454243941) (lf 7305586274501646270484) (lf 62129454243941) (lf 62129454243941)) (lf 3383707)) (node (node (lf 1297054836638056464) (lf 864791191127326774) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 58829174317131) (lf 1130514568285077542) (lf 58829174317131) (lf 58829174317131)) (node (lf 2007219) (lf 7453250300183650320406) (lf 2007219) (lf 2007219)) (lf 131951865233436)) (node (node (lf 11068262641749675245580) (lf 963875880487796800) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14430150867) (lf 666607513789169672) (lf 14430150867) (lf 14430150867)) (node (lf 3178761) (lf 828753597881057318) (lf 3178761) (lf 3178761)) (lf 112163608428616))) (node (node (node (lf 581639) (lf 9150485866255372320796) (lf 581639) (lf 581639)) (node (lf 1515577) (lf 9150666044325327929434) (lf 1515577) (lf 1515577)) (node (lf 14967070935) (lf 7969660049559096819724) (lf 14967070935) (lf 14967070935)) (lf 3391829)) (node (node (lf 117659959279767) (lf 9150404814656219037748) (lf 117659959279767) (lf 117659959279767)) (node (lf 46734412161093) (lf 1130504671606538262) (lf 46734412161093) (lf 46734412161093)) (node (lf 1630363545429098570) (lf 882786895388737556) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 1116987273641295883)) (node (node (lf 125356406571173) (lf 8412697182392592056374) (lf 125356406571173) (lf 125356406571173)) (node (lf 182524098199620) (lf 1130511270421233712) (lf 182524098199620) (lf 182524098199620)) (node (lf 8523817079) (lf 828753594659684384) (lf 8523817079) (lf 8523817079)) (lf 11543756844)) (node (node (lf 1062946280693907620) (lf 9150503904843137646664) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 9003002017000365523092) (lf 693629111553441800) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3326229) (lf 7305739408983605051434) (lf 3326229) (lf 3326229)) (lf 131955086458956))) (node (node (node (lf 13758734477) (lf 7822230229749414133804) (lf 13758734477) (lf 13758734477)) (node (lf 136351858475188) (lf 1130485978969063432) (lf 136351858475188) (lf 136351858475188)) (node (lf 15436906723) (lf 891789696731185164) (lf 15436906723) (lf 15436906723)) (lf 3375461)) (node (node (lf 119859250970779) (lf 7896161325630509187124) (lf 119859250970779) (lf 119859250970779)) (node (lf 56630687899719) (lf 1130525562596212762) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129856897103) (lf 7453250299084138692628) (lf 62129856897103) (lf 62129856897103)) (lf 112157300195339)) (node (node (lf 7046897703) (lf 7896071256936496496698) (lf 7046897703) (lf 7046897703)) (node (lf 7449731147) (lf 1130514569895690302) (lf 7449731147) (lf 7449731147)) (node (lf 2039929) (lf 747687705076613156) (lf 2039929) (lf 2039929)) (lf 112162400469046)) (node (node (lf 4362477615) (lf 8855473093253559795784) (lf 4362477615) (lf 4362477615)) (node (lf 9076798002144061571222) (lf 6494001586253917896712) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3309863) (lf 8191210153817619808312) (lf 3309863) (lf 3309863)) (lf 136353804124246))) (node (node (node (lf 3288473609) (lf 864785694911365164) (lf 3288473609) (lf 3288473609)) (node (lf 1564735) (lf 1130484879725854732) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 7969786150348663422988) (lf 1892455) (lf 1892455)) (lf 3285391)) (node (node (lf 4228128799) (lf 1080962875072053300) (lf 4228128799) (lf 4228128799)) (node (lf 48933166964745) (lf 1130496975964553252) (lf 48933166964745) (lf 48933166964745)) (node (lf 7584210993) (lf 7969903248337021779988) (lf 7584210993) (lf 7584210993)) (lf 8456585227)) (node (node (lf 32438747504683) (lf 1035930177333149754) (lf 32438747504683) (lf 32438747504683)) (node (lf 1974479) (lf 1130534362850115672) (lf 1974479) (lf 1974479)) (node (lf 69826438225983) (lf 882795693897973796) (lf 69826438225983) (lf 69826438225983)) (lf 126456320278586)) (node (node (lf 3691421747) (lf 8855464088253328293964) (lf 3691421747) (lf 3691421747)) (node (lf 16711885013) (lf 7010591485112017682440) (lf 16711885013) (lf 16711885013)) (node (lf 3424565) (lf 999906876395864132) (lf 3424565) (lf 3424565)) (lf 16107044970)))) (node (node (node (node (lf 1220745) (lf 819740901202378780) (lf 1220745) (lf 1220745)) (node (lf 31339772698647) (lf 8855419057754612645974) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810645) (lf 1071931485487693832) (lf 1810645) (lf 1810645)) (lf 3227975)) (node (node (lf 117110136348821) (lf 8855473077860397006892) (lf 117110136348821) (lf 117110136348821)) (node (lf 35738356162593) (lf 1130500273425743892) (lf 35738356162593) (lf 35738356162593)) (node (lf 7584161895) (lf 6051225691885624573972) (lf 7584161895) (lf 7584161895)) (lf 14227767307)) (node (node (lf 2617548835) (lf 900819989488533558) (lf 2617548835) (lf 2617548835)) (node (lf 58829979607107) (lf 1130534359494672422) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023603) (lf 1071939182069088278) (lf 2023603) (lf 2023603)) (lf 102266124582956)) (node (node (lf 1351104630041640972) (lf 9150566950839874437184) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 48933972254741) (lf 6789068426640514777096) (lf 48933972254741) (lf 48933972254741)) (node (lf 3178765) (lf 882796793409601574) (lf 3178765) (lf 3178765)) (lf 125357748158536))) (node (node (node (lf 13422952585) (lf 9150548916650155622428) (lf 13422952585) (lf 13422952585)) (node (lf 4362543159) (lf 9150621013826612281444) (lf 4362543159) (lf 4362543159)) (node (lf 14967038111) (lf 6051225687487578062860) (lf 14967038111) (lf 14967038111)) (lf 3539285)) (node (node (lf 50031738707987) (lf 7527136372163099492404) (lf 50031738707987) (lf 50031738707987)) (node (lf 11953868503918762827842) (lf 1130525562327777302) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 16175177957) (lf 6125057704176870785044) (lf 16175177957) (lf 16175177957)) (lf 98963160465419)) (node (node (lf 1491111) (lf 9150566945342316298294) (lf 1491111) (lf 1491111)) (node (lf 13758980293) (lf 1130525564072607792) (lf 13758980293) (lf 13758980293)) (node (lf 8523800679) (lf 882806686598234144) (lf 8523800679) (lf 8523800679)) (lf 112162266251316)) (node (node (lf 3288719403) (lf 9150539933640156676168) (lf 3288719403) (lf 3288719403)) (node (lf 52232775720983) (lf 828737101985218568) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293463) (lf 891806191687614506) (lf 3293463) (lf 3293463)) (lf 119860995244116))) (node (node (node (lf 385041) (lf 7822239236948668891180) (lf 385041) (lf 385041)) (node (lf 34638576050203) (lf 1130494775062216712) (lf 34638576050203) (lf 34638576050203)) (node (lf 1603338648727339076) (lf 7231862344203410636812) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3506533)) (node (node (lf 15944730714125) (lf 9150539922645040398388) (lf 15944730714125) (lf 15944730714125)) (node (lf 98531217821735768226848774) (lf 137999849668640) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 69826438324303) (lf 792714905257377812) (lf 69826438324303) (lf 69826438324303)) (lf 1080980466318344203)) (node (node (lf 7046832165) (lf 8855301948771138011194) (lf 7046832165) (lf 7046832165)) (node (lf 1695947) (lf 1130534361105285182) (lf 1695947) (lf 1695947)) (node (lf 1121531563521802424) (lf 7969759141945038684196) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 125356540198966)) (node (node (lf 7583703057) (lf 109959619362888) (lf 7583703057) (lf 7583703057)) (node (lf 48934106603593) (lf 747672311913824264) (lf 48934106603593) (lf 48934106603593)) (node (lf 3195179) (lf 8781532985775163473976) (lf 3195179) (lf 3195179)) (lf 14630600794))) (node (node (node (lf 1187981) (lf 9150503889449974857772) (lf 1187981) (lf 1187981)) (node (lf 69823350956079) (lf 1130493675819008012) (lf 69823350956079) (lf 69823350956079)) (node (lf 61029808136231) (lf 828739304229896204) (lf 61029808136231) (lf 61029808136231)) (lf 3424627)) (node (node (lf 6375596059) (lf 7822257256844736544822) (lf 6375596059) (lf 6375596059)) (node (lf 57729259970569) (lf 1130511269615927332) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175177905) (lf 972858890352525332) (lf 16175177905) (lf 16175177905)) (lf 94568469331996)) (node (node (lf 90068884478223274941366282) (lf 8855337980866691924032) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1679505) (lf 5460866824533992112136) (lf 1679505) (lf 1679505)) (node (lf 991345) (lf 6789167522324991524902) (lf 991345) (lf 991345)) (lf 12483280954)) (node (node (lf 12550840499) (lf 1117004866230616140) (lf 12550840499) (lf 12550840499)) (node (lf 1794139) (lf 8781478916191355863048) (lf 1794139) (lf 1794139)) (node (lf 3359031) (lf 972886378143219782) (lf 3359031) (lf 3359031)) (lf 16107159664)))) (node (node (node (node (lf 1351821) (lf 8043618171436002656284) (lf 1351821) (lf 1351821)) (node (lf 105015777091751) (lf 1026938371241181270) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832803997) (lf 6051198665889813790732) (lf 14832803997) (lf 14832803997)) (lf 3195211)) (node (node (lf 10256632915856606773254) (lf 9150666019036560490540) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115624272048) (lf 1130525562193559572) (lf 106115624272048) (lf 106115624272048)) (node (lf 7584161893) (lf 7305604288900155785236) (lf 7584161893) (lf 7584161893)) (lf 1032203)) (node (node (lf 3557138469) (lf 918834387998048310) (lf 3557138469) (lf 3557138469)) (node (lf 99740291233317385788735498) (lf 1130512369530224682) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1859795) (lf 882790193923620890) (lf 1859795) (lf 1859795)) (lf 116559775957036)) (node (node (lf 130304007577771) (lf 1080969471202246720) (lf 130304007577771) (lf 130304007577771)) (node (lf 1531270608053633044) (lf 7969660047360073564168) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3162383) (lf 972868785957175334) (lf 3162383) (lf 3162383)) (lf 136352864600136))) (node (node (node (lf 614411) (lf 981870489130188828) (lf 614411) (lf 614411)) (node (lf 66524816023605) (lf 9150666050922397696102) (lf 66524816023605) (lf 66524816023605)) (node (lf 1827033) (lf 7231817308207136849932) (lf 1827033) (lf 1827033)) (lf 3440987)) (node (node (lf 85232590957989897410068490) (lf 7822320306140008218676) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14295834821) (lf 1130493676758532122) (lf 14295834821) (lf 14295834821)) (node (lf 15906676909) (lf 7969732111551181389844) (lf 15906676909) (lf 15906676909)) (lf 837769590141796359)) (node (node (lf 3288653861) (lf 8855473083357955145782) (lf 3288653861) (lf 3288653861)) (node (lf 14832738501) (lf 1130512370469748792) (lf 14832738501) (lf 14832738501)) (node (lf 7986667575) (lf 107759119400992) (lf 7986667575) (lf 7986667575)) (lf 126455917625396)) (node (node (lf 3154468903) (lf 8855419050058031251528) (lf 3154468903) (lf 3154468903)) (node (lf 122610110881991) (lf 6125057697579801018376) (lf 122610110881991) (lf 122610110881991)) (node (lf 3277083) (lf 828759095439196208) (lf 3277083) (lf 3277083)) (lf 131955623329876))) (node (node (node (lf 1695889) (lf 819749698637578284) (lf 1695889) (lf 1695889)) (node (lf 1414162721943142426) (lf 1130507969201946632) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1603338648727093284) (lf 6494001588452941152268) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3457383)) (node (node (lf 86321998758028) (lf 981883681927544884) (lf 86321998758028) (lf 86321998758028)) (node (lf 126458200129735) (lf 138001460477984) (lf 126458200129735) (lf 126458200129735)) (node (lf 16108085478) (lf 8191183112428646236180) (lf 16108085478) (lf 16108085478)) (lf 1080983764853276683)) (node (node (lf 3825606665) (lf 918836585679126586) (lf 3825606665) (lf 3825606665)) (node (lf 13893198023) (lf 1130522267014070342) (lf 13893198023) (lf 13893198023)) (node (lf 2056429) (lf 7305703376888051138596) (lf 2056429) (lf 2056429)) (lf 136351656640566)) (node (node (lf 132503030833297) (lf 7896161338824648720460) (lf 132503030833297) (lf 132503030833297)) (node (lf 1549287205854937160) (lf 7453250292487068925960) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3375405) (lf 7305793463174249873470) (lf 3375405) (lf 3375405)) (lf 126459138850916))) (node (node (node (lf 1543675923) (lf 8412670155297269645356) (lf 1543675923) (lf 1543675923)) (node (lf 96114251527134608856825886) (lf 1130504670935449612) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 131407143297191) (lf 8191264172823892541452) (lf 131407143297191) (lf 131407143297191)) (lf 3375481)) (node (node (lf 10671579287) (lf 837769593363054646) (lf 10671579287) (lf 10671579287)) (node (lf 119310502125765) (lf 137999715991588) (lf 119310502125765) (lf 119310502125765)) (node (lf 974899) (lf 7305604289999667413014) (lf 974899) (lf 974899)) (lf 109961632350236)) (node (node (lf 12483657899) (lf 8043699256020504772672) (lf 12483657899) (lf 12483657899)) (node (lf 1974417) (lf 6124949611188743929864) (lf 1974417) (lf 1974417)) (node (lf 3195139) (lf 7969786164642314584102) (lf 3195139) (lf 3195139)) (lf 117660629778496)) (node (node (lf 1387139475112869908) (lf 981901274113589332) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1558297154224209946) (lf 855758702970912776) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3391803) (lf 999910174930747466) (lf 3391803) (lf 3391803)) (lf 7084324429206577840156))))) (node (node (node (node (node (lf 155659) (lf 8855211860285916020764) (lf 155659) (lf 155659)) (node (lf 101716973625493) (lf 1117009263874359380) (lf 101716973625493) (lf 101716973625493)) (node (lf 9224371956933029675162) (lf 891787499989942280) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3277119)) (node (node (lf 1220629) (lf 963864886713696300) (lf 1220629) (lf 1220629)) (node (lf 105015911309471) (lf 137998105378828) (lf 105015911309471) (lf 105015911309471)) (node (lf 1108012517094375590) (lf 6051207677487115059220) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3187075)) (node (node (lf 14966841503) (lf 7896071254737473241142) (lf 14966841503) (lf 14966841503)) (node (lf 972888033719779464) (lf 1130504672680280102) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2023669) (lf 6494001593950499291158) (lf 2023669) (lf 2023669)) (lf 125354795368476)) (node (node (lf 26941055131661) (lf 9150539929242110165056) (lf 26941055131661) (lf 26941055131661)) (node (lf 5704933443) (lf 630578721601978376) (lf 5704933443) (lf 5704933443)) (node (lf 3293443) (lf 7453313359374526644262) (lf 3293443) (lf 3293443)) (lf 131954281152576))) (node (node (node (lf 73735) (lf 7896107269240841109532) (lf 73735) (lf 73735)) (node (lf 9076653869361651925142) (lf 1035947768177016922) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12913288357382577569822) (lf 7010429357724455305228) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3490125)) (node (node (lf 12215107735) (lf 8043600170231632674868) (lf 12215107735) (lf 12215107735)) (node (lf 5033730115) (lf 1130494776001740822) (lf 5033730115) (lf 5033730115)) (node (lf 7584161865) (lf 747678904554356756) (lf 7584161865) (lf 7584161865)) (lf 1026915279751708683)) (node (node (lf 125906229502117) (lf 8855401025763917086774) (lf 125906229502117) (lf 125906229502117)) (node (lf 14631420107) (lf 1130534359763107882) (lf 14631420107) (lf 14631420107)) (node (lf 2007269) (lf 882790196339834906) (lf 2007269) (lf 2007269)) (lf 11543593004)) (node (node (lf 130304007577741) (lf 1116998269160849472) (lf 130304007577741) (lf 130304007577741)) (node (lf 9003002018649834406084) (lf 6124994647185017716744) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3178773) (lf 7969786166841337839658) (lf 3178773) (lf 3178773)) (lf 125358016593996))) (node (node (node (lf 9887797121270329483274) (lf 1080949680932519964) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 136902151184567) (lf 1117024657439916144) (lf 136902151184567) (lf 136902151184567)) (node (lf 7181475939) (lf 747674506507845644) (lf 7181475939) (lf 7181475939)) (lf 3277151)) (node (node (lf 119857371906203) (lf 7822338320538517733428) (lf 119857371906203) (lf 119857371906203)) (node (lf 1630279) (lf 1130507970409906202) (lf 1630279) (lf 1630279)) (node (lf 69826572574827) (lf 8191102047635353419796) (lf 69826572574827) (lf 69826572574827)) (lf 105561572507659)) (node (node (lf 3288653833) (lf 7379562422871689527354) (lf 3288653833) (lf 3288653833)) (node (lf 1695823) (lf 1130534360702631992) (lf 1695823) (lf 1695823)) (node (lf 16577781943) (lf 6789149506826970382372) (lf 16577781943) (lf 16577781943)) (lf 102266795671606)) (node (node (lf 7449600047) (lf 9150611991234194735176) (lf 7449600047) (lf 7449600047)) (node (lf 122609976533143) (lf 7969732104954111623176) (lf 122609976533143) (lf 122609976533143)) (node (lf 3277089) (lf 1071953475720249392) (lf 3277089) (lf 3277089)) (lf 126458199326806))) (node (node (node (lf 2214731789) (lf 7896071249239915102252) (lf 2214731789) (lf 2214731789)) (node (lf 1126004372998078618) (lf 1130525561388253192) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1099004218327990436) (lf 7969759128750899150860) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3457387)) (node (node (lf 1302559) (lf 1035926878798266420) (lf 1302559) (lf 1302559)) (node (lf 57729259987013) (lf 16845176864) (lf 57729259987013) (lf 57729259987013)) (node (lf 1974385) (lf 7453376399873705295892) (lf 1974385) (lf 1974385)) (lf 125352782102539)) (node (node (lf 10920940896786177097736) (lf 981886981804605498) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 16040845519) (lf 1130525565817438282) (lf 16040845519) (lf 16040845519)) (node (lf 8523735135) (lf 7305739405685070168100) (lf 8523735135) (lf 8523735135)) (lf 117660227125306)) (node (node (lf 1080969475564863632) (lf 963882478899740748) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 16711885015) (lf 7969786148149640167432) (lf 16711885015) (lf 16711885015)) (node (lf 3309873) (lf 891820485338775620) (lf 3309873) (lf 3309873)) (lf 131956831289446)))) (node (node (node (node (lf 548899) (lf 810733703289798684) (lf 548899) (lf 548899)) (node (lf 1098977826827436180) (lf 1117009264277127252) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14832853205) (lf 972852293282758664) (lf 14832853205) (lf 14832853205)) (lf 3342661)) (node (node (lf 1243039680132513813) (lf 8855464070661142249516) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 105015844192414) (lf 137998641659924) (lf 105015844192414) (lf 105015844192414)) (node (lf 57731273498697) (lf 7969669061156398088212) (lf 57731273498697) (lf 57731273498697)) (lf 10469212171)) (node (node (lf 10625612834976808796176) (lf 9150449851752004452406) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 50032947060803) (lf 1130522264866586662) (lf 50032947060803) (lf 50032947060803)) (node (lf 2056439) (lf 792716004769005590) (lf 2056439) (lf 2056439)) (lf 136349911810076)) (node (node (lf 1351106279510458404) (lf 963875881829974080) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14698586323) (lf 6051198663690790535176) (lf 14698586323) (lf 14698586323)) (node (lf 3211529) (lf 8781478932684030279718) (lf 3211529) (lf 3211529)) (lf 116561655005256))) (node (node (node (lf 1122313) (lf 900805695837372444) (lf 1122313) (lf 1122313)) (node (lf 35737953558581) (lf 1080983765792981082) (lf 35737953558581) (lf 35737953558581)) (node (lf 14967070927) (lf 8191020978444014092300) (lf 14967070927) (lf 14967070927)) (lf 3424597)) (node (node (lf 1269787) (lf 819754096684089396) (lf 1269787) (lf 1269787)) (node (lf 55530505183301) (lf 1130507970141470742) (lf 55530505183301) (lf 55530505183301)) (node (lf 1630363545429098538) (lf 891794094777696276) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 94566456066059)) (node (node (lf 3691372583) (lf 8486484158687564480566) (lf 3691372583) (lf 3691372583)) (node (lf 182524098199564) (lf 1130512369932877872) (lf 182524098199564) (lf 182524098199564)) (node (lf 8121147495) (lf 91266444738592) (lf 8121147495) (lf 8121147495)) (lf 100067638165556)) (node (node (lf 1062946280693907596) (lf 918844283602698312) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9003002018649834291348) (lf 7969687068957837836296) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3162391) (lf 828755796904312874) (lf 3162391) (lf 3162391)) (lf 136353133035596))) (node (node (node (lf 112711552966797) (lf 9150395803058917769260) (lf 112711552966797) (lf 112711552966797)) (node (lf 136352328261814) (lf 1130488177992351752) (lf 136352328261814) (lf 136352328261814)) (node (lf 1876069) (lf 972854491231813644) (lf 1876069) (lf 1876069)) (lf 3391845)) (node (node (lf 1286173) (lf 8043735278220454035508) (lf 1286173) (lf 1286173)) (node (lf 98530627489893313900199942) (lf 137999044902938) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 69826572574799) (lf 7305703368091958116372) (lf 69826572574799) (lf 69826572574799)) (lf 1080976068271767563)) (node (node (lf 7046750217) (lf 8043645209526441345082) (lf 7046750217) (lf 7046750217)) (node (lf 6375989319) (lf 1130522266477199422) (lf 6375989319) (lf 6375989319)) (node (lf 13872496543862660726840) (lf 8781397866791225835556) (lf 13872496543862660726840) (lf 13872496543862660726840)) (lf 116560447045686)) (node (node (lf 4362477613) (lf 9150620998433449492552) (lf 4362477613) (lf 4362477613)) (node (lf 9076770979996205891734) (lf 6789149491433807593480) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3408169) (lf 855785091249979448) (lf 3408169) (lf 3408169)) (lf 14362329174))) (node (node (node (lf 3288604689) (lf 9150485875051465343020) (lf 3288604689) (lf 3288604689)) (node (lf 35738356244535) (lf 1130485979237498892) (lf 35738356244535) (lf 35738356244535)) (node (lf 61029942616135) (lf 792710507210866700) (lf 61029942616135) (lf 61029942616135)) (lf 3309935)) (node (node (lf 6375612447) (lf 1116991672091082804) (lf 6375612447) (lf 6375612447)) (node (lf 57729259986953) (lf 1130500274499485732) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175194349) (lf 8191264177221939052564) (lf 16175194349) (lf 16175194349)) (lf 1117024657037197323)) (node (node (lf 58827026571307) (lf 102263037968442) (lf 58827026571307) (lf 58827026571307)) (node (lf 1679561) (lf 138003608305758) (lf 1679561) (lf 1679561)) (node (lf 1040505) (lf 891802893152731172) (lf 1040505) (lf 1040505)) (lf 12483117114)) (node (node (lf 3959857203) (lf 8855473095452583051340) (lf 3959857203) (lf 3959857203)) (node (lf 136903762026697) (lf 7453313342881852227592) (lf 136903762026697) (lf 136903762026697)) (node (lf 3473717) (lf 1071964470836527172) (lf 3473717) (lf 3473717)) (lf 16643981418)))) (node (node (node (node (lf 1351817) (lf 819740902544556060) (lf 1351817) (lf 1351817)) (node (lf 34638307581975) (lf 9150566962934502342742) (lf 34638307581975) (lf 34638307581975)) (node (lf 1810637) (lf 5534689831825006821388) (lf 1810637) (lf 1810637)) (lf 3260743)) (node (node (lf 14295670933) (lf 1035922480751755308) (lf 14295670933) (lf 14295670933)) (node (lf 4362592289) (lf 1130507970007253012) (lf 4362592289) (lf 4362592289)) (node (lf 8121032807) (lf 6125012668180596998164) (lf 8121032807) (lf 8121032807)) (lf 14630469643)) (node (node (lf 2885984291) (lf 7822338321638029361206) (lf 2885984291) (lf 2885984291)) (node (lf 99739700883462732043010058) (lf 1130500274902138922) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056419) (lf 738675003700281370) (lf 2056419) (lf 2056419)) (lf 105564659515436)) (node (node (lf 1351106279510409228) (lf 981890280339488832) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1531272257522516036) (lf 7010429355525432049672) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3195149) (lf 7969885243834116915238) (lf 3195149) (lf 3195149)) (lf 126457259802696))) (node (node (node (lf 106507) (lf 8486484144393913319452) (lf 106507) (lf 106507)) (node (lf 66524816023607) (lf 125352782151780) (lf 66524816023607) (lf 66524816023607)) (node (lf 122610245099679) (lf 6125012663782550487052) (lf 122610245099679) (lf 122610245099679)) (lf 3424599)) (node (node (lf 85231410240267290920763402) (lf 8043645206227906461748) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11953940565910847266882) (lf 137998776467478) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16175177933) (lf 7231862348601457147924) (lf 16175177933) (lf 16175177933)) (lf 1080962874132037643)) (node (node (lf 1884327) (lf 981884782781349942) (lf 1884327) (lf 1884327)) (node (lf 13758980237) (lf 138000521297968) (lf 13758980237) (lf 13758980237)) (node (lf 8523800663) (lf 891813885987192864) (lf 8523800663) (lf 8523800663)) (lf 116560312827956)) (node (node (lf 3288719399) (lf 954873080621727816) (lf 3288719399) (lf 3288719399)) (node (lf 48934106488855) (lf 882780298318970888) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162395) (lf 909820590197129258) (lf 3162395) (lf 3162395)) (lf 125358553464916))) (node (node (node (lf 647185) (lf 8412535047308448284716) (lf 647185) (lf 647185)) (node (lf 1414164371814629418) (lf 1130496974085505032) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1603338648727339044) (lf 7453223273088327909388) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3539301)) (node (node (lf 18143888187405) (lf 954862085505450036) (lf 18143888187405) (lf 18143888187405)) (node (lf 98531217821735768159698950) (lf 138000118136864) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 69826438324271) (lf 7010591491709087449108) (lf 69826438324271) (lf 69826438324271)) (lf 1117009263874179083)) (node (node (lf 3825508361) (lf 864793391492759610) (lf 3825508361) (lf 3825508361)) (node (lf 1695943) (lf 1130512371275055172) (lf 1695943) (lf 1695943)) (node (lf 136905573990584) (lf 765702103586127908) (lf 136905573990584) (lf 136905573990584)) (lf 126456051843126)) (node (node (lf 91882494649641645491191824) (lf 9150666034429723279432) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 66526426882133) (lf 8781397851398063046664) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244331) (lf 8191246182614638837816) (lf 3244331) (lf 3244331)) (lf 131956025983066))) (node (node (node (lf 11879456905) (lf 918828890439909420) (lf 11879456905) (lf 11879456905)) (node (lf 69823216705591) (lf 1130494775330652172) (lf 69823216705591) (lf 69823216705591)) (node (lf 108203214782563847118798886) (lf 7453340366678639755276) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3506547)) (node (node (lf 4228112407) (lf 7896044233139708969014) (lf 4228112407) (lf 4228112407)) (node (lf 57730333745161) (lf 1130512369127571492) (lf 57730333745161) (lf 57730333745161)) (node (lf 132507124990128) (lf 8781623037976501747732) (lf 132507124990128) (lf 132507124990128)) (lf 100066027552796)) (node (node (lf 90068884532267570048622602) (lf 9150485886046581620800) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16174915729) (lf 5682227753418909384712) (lf 16174915729) (lf 16174915729)) (node (lf 991297) (lf 7453250308979743342630) (lf 991297) (lf 991297)) (lf 109964048269376)) (node (node (lf 12550856883) (lf 8043744303011894837332) (lf 12550856883) (lf 12550856883)) (node (lf 52232909840411) (lf 7231979435594699227144) (lf 52232909840411) (lf 52232909840411)) (node (lf 3408183) (lf 999907975907491910) (lf 3408183) (lf 3408183)) (lf 16644030584)))) (node (node (node (node (lf 1613965) (lf 837755299711893532) (lf 1613965) (lf 1613965)) (node (lf 105015777091735) (lf 1080981565830152278) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832738461) (lf 6124985642184786214924) (lf 14832738461) (lf 14832738461)) (lf 3244363)) (node (node (lf 10256777031044682629126) (lf 1080958477025542188) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953567416) (lf 1130534358286712852) (lf 12953567416) (lf 12953567416)) (node (lf 66527500738633) (lf 7969687075554907602964) (lf 66527500738633) (lf 66527500738633)) (lf 85769020735495)) (node (node (lf 6778363941) (lf 7896161326730020814902) (lf 6778363941) (lf 6778363941)) (node (lf 119860593524939) (lf 1130514568553513002) (lf 119860593524939) (lf 119860593524939)) (node (lf 1859763) (lf 891797393312579610) (lf 1859763) (lf 1859763)) (lf 117659287601196)) (node (node (lf 130303739125925) (lf 1116998268758081600) (lf 130303739125925) (lf 130303739125925)) (node (lf 1531272257522401300) (lf 8191020976244990836744) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3211535) (lf 999890383721447462) (lf 3211535) (lf 3211535)) (lf 13422805064))) (node (node (node (lf 1155085) (lf 1035913683316555804) (lf 1155085) (lf 1155085)) (node (lf 8120639541) (lf 1117019159881777254) (lf 8120639541) (lf 8120639541)) (node (lf 1810649) (lf 7305604284502109274124) (lf 1810649) (lf 1810649)) (lf 3473755)) (node (node (lf 102815008792731) (lf 8043681235024925491252) (lf 102815008792731) (lf 102815008792731)) (node (lf 15369576645) (lf 1130494776270176282) (lf 15369576645) (lf 15369576645)) (node (lf 15906480301) (lf 738671709728833556) (lf 15906480301) (lf 15906480301)) (lf 1116992771199516683)) (node (node (lf 3825524773) (lf 1035927978309894198) (lf 3825524773) (lf 3825524773)) (node (lf 15906480325) (lf 1130514569493037112) (lf 15906480325) (lf 15906480325)) (node (lf 16712130791) (lf 108858631045152) (lf 16712130791) (lf 16712130791)) (lf 12080463924)) (node (node (lf 4228243499) (lf 9150566955237920948296) (lf 4228243499) (lf 4228243499)) (node (lf 122610110881943) (lf 6493992579054663139336) (lf 122610110881943) (lf 122610110881943)) (node (lf 3490077) (lf 7969876242132420296752) (lf 3490077) (lf 3490077)) (lf 136353669906516))) (node (node (node (lf 1695903) (lf 7084387488397454164012) (lf 1695903) (lf 1695903)) (node (lf 105015911276715) (lf 1130511267736879112) (lf 105015911276715) (lf 105015911276715)) (node (lf 125909316706469) (lf 6789149493632830849036) (lf 125909316706469) (lf 125909316706469)) (lf 3539303)) (node (node (lf 120956816408724) (lf 8855419039062914973748) (lf 120956816408724) (lf 120956816408724)) (node (lf 1035945575865450695) (lf 138001863180320) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 131957436235982) (lf 828743702276407316) (lf 131957436235982) (lf 131957436235982)) (lf 1117012562409111563)) (node (node (lf 7046897713) (lf 954865384040333370) (lf 7046897713) (lf 7046897713)) (node (lf 14966972619) (lf 1130525565549002822) (lf 14966972619) (lf 14966972619)) (node (lf 2056413) (lf 7969786163542802956324) (lf 2056413) (lf 2056413)) (lf 12214845494)) (node (node (lf 132504104607889) (lf 8043735291414593568844) (lf 132504104607889) (lf 132504104607889)) (node (lf 1549304248486510664) (lf 7969759126551875895304) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3440941) (lf 882809987549134910) (lf 3440941) (lf 3440941)) (lf 15301689444))) (node (node (node (lf 1812111379) (lf 8855392013067104190508) (lf 1812111379) (lf 1812111379)) (node (lf 96114251527134608588390430) (lf 1130507969470382092) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 135805189808295) (lf 909804097522712588) (lf 135805189808295) (lf 135805189808295)) (lf 3408249)) (node (node (lf 12819095707) (lf 837769594705231926) (lf 12819095707) (lf 12819095707)) (node (lf 14564270279) (lf 1130534359360454692) (lf 14564270279) (lf 14564270279)) (node (lf 811091) (lf 7969687076654419230742) (lf 811091) (lf 811091)) (lf 112160655638556)) (node (node (lf 12483657899) (lf 918839885556187200) (lf 12483657899) (lf 12483657899)) (node (lf 1080977173958426768) (lf 6493884492663606050824) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 3219847) (lf 792724800862027814) (lf 3219847) (lf 3219847)) (lf 119859653066816)) (node (node (lf 11363446580124630417428) (lf 9150566961834990714964) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1558295504352788506) (lf 7305793433487435923464) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3440955) (lf 1071967769371410506) (lf 3440955) (lf 3440955)) (lf 7895981168451274506268))))) (node (node (node (node (node (lf 548875) (lf 774704906270769180) (lf 548875) (lf 548875)) (node (lf 1098979476296319140) (lf 116556689129556) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9224371956933029609626) (lf 7969903241739952013320) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3350935)) (node (node (lf 46732801187861) (lf 981879283881033772) (lf 46732801187861) (lf 46732801187861)) (node (lf 105565935583414) (lf 1130534357749841932) (lf 105565935583414) (lf 105565935583414)) (node (lf 1108016365720617126) (lf 6493929535256949604372) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3219847)) (node (node (lf 999903581552459926) (lf 8043645207327418089526) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1663051) (lf 1130507971215212582) (lf 1663051) (lf 1663051)) (node (lf 2056437) (lf 6789149499130388987926) (lf 2056437) (lf 2056437)) (lf 126454307012636)) (node (node (lf 24741897609229) (lf 954868682575216704) (lf 24741897609229) (lf 24741897609229)) (node (lf 5704933395) (lf 5534689829625983565832) (lf 5704933395) (lf 5704933395)) (node (lf 3318163) (lf 7969822193439333613606) (lf 3318163) (lf 3318163)) (lf 136352327729216))) (node (node (node (lf 188423) (lf 8043681221830785957916) (lf 188423) (lf 188423)) (node (lf 9076626847213796245654) (lf 1035947769519194202) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12913288357382309134366) (lf 7231790286609372577804) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3539277)) (node (node (lf 14362591383) (lf 8412535051706494795828) (lf 14362591383) (lf 14362591383)) (node (lf 5033746499) (lf 1130496975025029142) (lf 5033746499) (lf 5033746499)) (node (lf 8121032777) (lf 828743699054985236) (lf 8121032777) (lf 8121032777)) (lf 94565113888779)) (node (node (lf 15369347237) (lf 9150548930943806783542) (lf 15369347237) (lf 15369347237)) (node (lf 1679437) (lf 1130504673351368752) (lf 1679437) (lf 1679437)) (node (lf 2007253) (lf 972862188887408666) (lf 2007253) (lf 2007253)) (lf 131952938975276)) (node (node (lf 130303739076749) (lf 8043699260418551283784) (lf 130303739076749) (lf 130303739076749)) (node (lf 9003002018649834406036) (lf 6493929528659879837704) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3195157) (lf 792726999885283370) (lf 3195157) (lf 3195157)) (lf 126457528238156))) (node (node (node (lf 95118293082253) (lf 1116978477951549468) (lf 95118293082253) (lf 95118293082253)) (node (lf 136902151184565) (lf 1130480481410842632) (lf 136902151184565) (lf 136902151184565)) (node (lf 7181492323) (lf 855760899175350284) (lf 7181492323) (lf 7181492323)) (lf 3318163)) (node (node (lf 981886983952629915) (lf 9150503893848021368884) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 56629748359235) (lf 1130512368456482842) (lf 56629748359235) (lf 56629748359235)) (node (lf 62129856929871) (lf 747678908983590932) (lf 62129856929871) (lf 62129856929871)) (lf 1080973869248479243)) (node (node (lf 7046832167) (lf 7527136375461634375738) (lf 7046832167) (lf 7046832167)) (node (lf 5302214727) (lf 1130511271360757822) (lf 5302214727) (lf 5302214727)) (node (lf 16577650871) (lf 7305658340891777351716) (lf 16577650871) (lf 16577650871)) (lf 105565330604086)) (node (node (lf 1450033) (lf 1026930674659786824) (lf 1450033) (lf 1450033)) (node (lf 9076798002144061571270) (lf 738665112659066888) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3227943) (lf 7231979461982978293816) (lf 3227943) (lf 3227943)) (lf 14362165334))) (node (node (node (lf 3288473613) (lf 8043645201829859950636) (lf 3288473613) (lf 3288473613)) (node (lf 1126004372998013082) (lf 137997836943368) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9003074083391570215076) (lf 765688909446594572) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3506539)) (node (node (lf 2214846491) (lf 1116991671688314932) (lf 2214846491) (lf 2214846491)) (node (lf 40136939708425) (lf 138004682096672) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584211049) (lf 8191246162823429537812) (lf 7584211049) (lf 7584211049)) (lf 131948912394251)) (node (node (lf 1400875) (lf 1026922978078392378) (lf 1400875) (lf 1400875)) (node (lf 1695949) (lf 138002266128458) (lf 1695949) (lf 1695949)) (node (lf 8523735103) (lf 828752498369429540) (lf 8523735103) (lf 8523735103)) (lf 119859250413626)) (node (node (lf 131954281685136) (lf 9150566957436944203852) (lf 131954281685136) (lf 131954281685136)) (node (lf 136903762043081) (lf 792708308187611144) (lf 136903762043081) (lf 136903762043081)) (node (lf 3375413) (lf 909834883848290372) (lf 3375413) (lf 3375413)) (lf 136354877866086)))) (node (node (node (node (lf 9518817198302440800262) (lf 6863008536317934354460) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 1098979476296204436) (lf 8412697199984778100822) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14832853197) (lf 8781623031379431981064) (lf 14832853197) (lf 14832853197)) (lf 3162439)) (node (node (lf 12147990677) (lf 1026915281496997932) (lf 12147990677) (lf 12147990677)) (node (lf 1581121) (lf 1130493676355878932) (lf 1581121) (lf 1581121)) (node (lf 7047274597) (lf 8191029990041315360788) (lf 7047274597) (lf 7047274597)) (lf 12885426187)) (node (node (lf 1297071879269629968) (lf 864791192469504054) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 58829979623499) (lf 1130525563401519142) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023651) (lf 7010591492808599076886) (lf 2023651) (lf 2023651)) (lf 10470015004)) (node (node (lf 11068262641749675245580) (lf 981890278997311552) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14698602707) (lf 6124985639985762959368) (lf 14698602707) (lf 14698602707)) (node (lf 3227913) (lf 855775195645329446) (lf 3227913) (lf 3227913)) (lf 117661166649416))) (node (node (node (lf 4899086345) (lf 954848891365916700) (lf 4899086345) (lf 4899086345)) (node (lf 3825655861) (lf 1117012562812010586) (lf 3825655861) (lf 3825655861)) (node (lf 14967070879) (lf 666609717644263436) (lf 14967070879) (lf 14967070879)) (lf 3473749)) (node (node (lf 50031738724379) (lf 9150422829054728552500) (lf 50031738724379) (lf 50031738724379)) (node (lf 55531042054213) (lf 1130512368188047382) (lf 55531042054213) (lf 55531042054213)) (node (lf 1630363545428901930) (lf 972858889278324756) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 918833285130780683)) (node (node (lf 6912663591) (lf 981884781439172662) (lf 6912663591) (lf 6912663591)) (node (lf 1495237412451287052) (lf 1130514568956166192) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 8121147479) (lf 96764002959392) (lf 8121147479) (lf 8121147479)) (lf 105565196386356)) (node (node (lf 1062944631225090188) (lf 7896161336625625464904) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1761367) (lf 747672307484590088) (lf 1761367) (lf 1761367)) (node (lf 3227927) (lf 7453340383171314171946) (lf 3227927) (lf 3227927)) (lf 13691240524))) (node (node (node (lf 918828892453732493) (lf 810742499382820908) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 136352328261812) (lf 137997836353544) (lf 136352328261812) (lf 136352328261812)) (node (lf 57731139264581) (lf 6125057699778824273932) (lf 57731139264581) (lf 57731139264581)) (lf 3424613)) (node (node (lf 18143888236565) (lf 8412670159695316156468) (lf 18143888236565) (lf 18143888236565)) (node (lf 98531217785703672605851654) (lf 1130534358689366042) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69826438324327) (lf 7453277320681902964756) (lf 69826438324327) (lf 69826438324327)) (lf 1117004865827602443)) (node (node (lf 3825606693) (lf 8486367067296275890234) (lf 3825606693) (lf 3825606693)) (node (lf 7449731143) (lf 1130525565012131902) (lf 7449731143) (lf 7449731143)) (node (lf 136905708437720) (lf 7010528450110397169700) (lf 136905708437720) (lf 136905708437720)) (lf 117659958689846)) (node (node (lf 7583703085) (lf 1035937873914544200) (lf 7583703085) (lf 7583703085)) (node (lf 9076798001593970114710) (lf 7305658325498614562824) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3457321) (lf 8191237175415384080440) (lf 3457321) (lf 3457321)) (lf 125358956118106))) (node (node (node (lf 9731940489) (lf 900814491930394668) (lf 9731940489) (lf 9731940489)) (node (lf 69823350956091) (lf 1130488178260787212) (lf 69823350956091) (lf 69823350956091)) (node (lf 61029942616103) (lf 7231952416195958210572) (lf 61029942616103) (lf 61029942616103)) (lf 3482023)) (node (node (lf 2080595991) (lf 7084387493895012302902) (lf 2080595991) (lf 2080595991)) (node (lf 57730333745221) (lf 1130504672546062372) (lf 57730333745221) (lf 57730333745221)) (node (lf 132507192107185) (lf 909808495569223700) (lf 132507192107185) (lf 132507192107185)) (lf 131949851967499)) (node (node (lf 58827831877675) (lf 1080966173606936634) (lf 58827831877675) (lf 58827831877675)) (node (lf 16174915785) (lf 1130534363252768862) (lf 16174915785) (lf 16174915785)) (node (lf 1040497) (lf 972867686445547556) (lf 1040497) (lf 1040497)) (lf 131953878499386)) (node (node (lf 3959873587) (lf 112158642618444) (lf 3959873587) (lf 3959873587)) (node (lf 16711885001) (lf 8191183105831576469512) (lf 16711885001) (lf 16711885001)) (node (lf 3506485) (lf 909835983359918150) (lf 3506485) (lf 3506485)) (lf 1032298)))) (node (node (node (node (lf 1613961) (lf 7379535384781250838556) (lf 1613961) (lf 1613961)) (node (lf 93696104730989123407855654) (lf 981902374967394390) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810589) (lf 5682263784414951669772) (lf 1810589) (lf 1810589)) (lf 3408201)) (node (node (lf 116560313417877) (lf 1080958476085968940) (lf 116560313417877) (lf 116560313417877)) (node (lf 35737953509409) (lf 1130512368053829652) (lf 35737953509409) (lf 35737953509409)) (node (lf 7047274569) (lf 7010456383720266088468) (lf 7047274569) (lf 7047274569)) (lf 15435874315)) (node (node (lf 2886000675) (lf 8855355989767643299894) (lf 2886000675) (lf 2886000675)) (node (lf 99740291179273090748661770) (lf 1130504672948715562) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056403) (lf 747682203089240090) (lf 2056403) (lf 2056403)) (lf 109962706092076)) (node (node (lf 97318390292645) (lf 1026926276613275712) (lf 97318390292645) (lf 97318390292645)) (node (lf 1531272257522515988) (lf 7305577260705321746440) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3244301) (lf 8191246172719034187814) (lf 3244301) (lf 3244301)) (lf 13422641224))) (node (node (node (lf 221195) (lf 981870487788011548) (lf 221195) (lf 221195)) (node (lf 8120639543) (lf 9150666049822886068324) (lf 8120639543) (lf 8120639543)) (node (lf 1004422578034032798) (lf 6272586616372495335436) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3277145)) (node (node (lf 85232590831888008332066826) (lf 9150449850652492824628) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 117111747322053) (lf 1130534358420930582) (lf 117111747322053) (lf 117111747322053)) (node (lf 16175177901) (lf 7305649324896429572116) (lf 16175177901) (lf 16175177901)) (lf 1116991671687872523)) (node (node (lf 15436529831) (lf 8855464076158700388406) (lf 15436529831) (lf 15436529831)) (node (lf 121509793849485) (lf 1130534360165761072) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523800631) (lf 101162049536032) (lf 8523800631) (lf 8523800631)) (lf 117659824472116)) (node (node (lf 4228259887) (lf 963880279876485192) (lf 4228259887) (lf 4228259887)) (node (lf 52232641372183) (lf 891787497707929608) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195163) (lf 972870984980430890) (lf 3195163) (lf 3195163)) (lf 126458065109076))) (node (node (node (lf 81605370723245044590002182) (lf 8855256905078282829868) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1414164371814629402) (lf 1130500272620437512) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 13134550210374361710628) (lf 7969732107153134878732) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3359079)) (node (node (lf 1279038238836817932) (lf 8043744285419708792884) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 117661570236615) (lf 138000520839200) (lf 117661570236615) (lf 117661570236615)) (node (lf 110621361578709332299202606) (lf 7231952420594004721684) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 1117010363385823243)) (node (node (lf 7046897701) (lf 900822188511789114) (lf 7046897701) (lf 7046897701)) (node (lf 1827023) (lf 1130522266879852612) (lf 1827023) (lf 1827023)) (node (lf 2056411) (lf 6789194542823244169252) (lf 2056411) (lf 2056411)) (lf 12214681654)) (node (node (lf 106114751766673) (lf 1080973870188331080) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526426882121) (lf 6789167505832317108232) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260715) (lf 8781541992974418231352) (lf 3260715) (lf 3260715)) (lf 136354072559706))) (node (node (node (lf 1187977) (lf 7896161321232462676012) (lf 1187977) (lf 1187977)) (node (lf 69823216705583) (lf 1130496974353940492) (lf 69823216705583) (lf 69823216705583)) (node (lf 108203214755541699262988326) (lf 882782499758440460) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3539315)) (node (node (lf 6375596055) (lf 8043618185729653817398) (lf 6375596055) (lf 6375596055)) (node (lf 12101532535098123534404) (lf 1130514568150859812) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 974947) (lf 999880488116797460) (lf 974947) (lf 974947)) (lf 102265050841116)) (node (node (lf 90068884532267569981440010) (lf 900825487046672448) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1974473) (lf 630578716770140168) (lf 1974473) (lf 1974473)) (node (lf 925761) (lf 6789194543922755797030) (lf 925761) (lf 925761)) (lf 112163071557696)) (node (node (lf 1482805) (lf 9150548947436481200212) (lf 1482805) (lf 1482805)) (node (lf 1558297154224275530) (lf 7305766411889671651336) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3522871) (lf 8781650087062056714310) (lf 3522871) (lf 3522871)) (lf 6641602571436743295004)))) (node (node (node (node (lf 1351829) (lf 8043645193033766928412) (lf 1351829) (lf 1351829)) (node (lf 101717107859607) (lf 117656200757334) (lf 101717107859607) (lf 101717107859607)) (node (lf 1826911) (lf 6272559594774731063308) (lf 1826911) (lf 1826911)) (lf 3375437)) (node (node (lf 10256777044239291965446) (lf 1116987274044571692) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12953567408) (lf 1130488178931875862) (lf 12953567408) (lf 12953567408)) (node (lf 8121032805) (lf 8191048004439824875540) (lf 8121032805) (lf 8121032805)) (lf 1116978477548142603)) (node (node (lf 6778429477) (lf 8043735279319965663286) (lf 6778429477) (lf 6778429477)) (node (lf 13826097355) (lf 1130522265135022122) (lf 13826097355) (lf 13826097355)) (node (lf 1728691) (lf 972862187813208090) (lf 1728691) (lf 1728691)) (lf 119858310889516)) (node (node (lf 130303739125901) (lf 105561572851776) (lf 130303739125901) (lf 130303739125901)) (node (lf 119311307530437) (lf 666607518621007880) (lf 119311307530437) (lf 119311307530437)) (node (lf 3244303) (lf 8781650069469870669862) (lf 3244303) (lf 3244303)) (lf 116561923440716))) (node (node (node (lf 42334217805837) (lf 1035913684658733084) (lf 42334217805837) (lf 42334217805837)) (node (lf 8120705081) (lf 1117024657037197418) (lf 8120705081) (lf 8120705081)) (node (lf 14899970264) (lf 7453178237092054122508) (lf 14899970264) (lf 14899970264)) (lf 3490139)) (node (node (lf 120407194837147) (lf 8855337974269622157364) (lf 120407194837147) (lf 120407194837147)) (node (lf 15369609413) (lf 1130496975293464602) (lf 15369609413) (lf 15369609413)) (node (lf 1080994217999302828) (lf 6494001592850987663380) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 864793387331960839)) (node (node (lf 2617548809) (lf 100064014712886) (lf 2617548809) (lf 2617548809)) (node (lf 13758931085) (lf 1130525564609478712) (lf 13758931085) (lf 13758931085)) (node (lf 16712130775) (lf 118754235842592) (lf 16712130775) (lf 16712130775)) (lf 131953475846196)) (node (node (lf 7449468971) (lf 981894678385999944) (lf 7449468971) (lf 7449468971)) (node (lf 119311441649815) (lf 6789140484234552836104) (lf 119311441649815) (lf 119311441649815)) (node (lf 3178785) (lf 882802290967740464) (lf 3178785) (lf 3178785)) (lf 14228111444))) (node (node (node (lf 13825720464) (lf 8043618180232095678508) (lf 13825720464) (lf 13825720464)) (node (lf 105015911276699) (lf 1130512367248523272) (lf 105015911276699) (lf 105015911276699)) (node (lf 130307497435301) (lf 747674510937079820) (lf 130307497435301) (lf 130307497435301)) (lf 3359083)) (node (node (lf 120956816408716) (lf 9150566944242804670516) (lf 120956816408716) (lf 120956816408716)) (node (lf 126458200178887) (lf 138001997414432) (lf 126458200178887) (lf 126458200178887)) (node (lf 16108085454) (lf 7305766418486741418004) (lf 16108085454) (lf 16108085454)) (lf 125351439925259)) (node (node (lf 7046832137) (lf 963872583295090746) (lf 7046832137) (lf 7046832137)) (node (lf 16040714443) (lf 138001997692998) (lf 16040714443) (lf 16040714443)) (node (lf 2007277) (lf 792723701350400036) (lf 2007277) (lf 2007277)) (lf 105565599039546)) (node (node (lf 105564995944592) (lf 9150539935839179931724) (lf 105564995944592) (lf 105564995944592)) (node (lf 14564384981) (lf 765686710423339016) (lf 14564384981) (lf 14564384981)) (node (lf 3457325) (lf 891817186803892286) (lf 3457325) (lf 3457325)) (lf 131956697071716))) (node (node (node (lf 3422724115) (lf 9150539918246993887276) (lf 3422724115) (lf 3422724115)) (node (lf 106115691405495) (lf 1130512367516958732) (lf 106115691405495) (lf 106115691405495)) (node (lf 1108016365720846534) (lf 1071933684510949388) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3449251)) (node (node (lf 14966579355) (lf 7379562420672666271798) (lf 14966579355) (lf 14966579355)) (node (lf 13490512009) (lf 1130496976098770982) (lf 13490512009) (lf 13490512009)) (node (lf 811059) (lf 82470351667222) (lf 811059) (lf 811059)) (lf 116558702215196)) (node (node (lf 1523883) (lf 7896161332227578953792) (lf 1523883) (lf 1523883)) (node (lf 1728595) (lf 6789032397843495747592) (lf 1728595) (lf 1728595)) (node (lf 3227907) (lf 7010591501604692099110) (lf 3227907) (lf 3227907)) (lf 125357211287616)) (node (node (lf 1387137825643986964) (lf 981901275455766612) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610245066907) (lf 7969876220142187741192) (lf 122610245066907) (lf 122610245066907)) (node (lf 3473723) (lf 999917871512141912) (lf 3473723) (lf 3473723)) (lf 8043555121041219354652))))) (node (node (node (node (node (lf 286739) (lf 8412526031313100505116) (lf 286739) (lf 286739)) (node (lf 1098979476296319124) (lf 9150666041026793046100) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9224362949183415074970) (lf 909801898499457032) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3547567)) (node (node (lf 1243022086335799314) (lf 9150566939844758159404) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 105565935583390) (lf 1130485979774369812) (lf 105565935583390) (lf 105565935583390)) (node (lf 9076870067985174806694) (lf 6789077440436839301140) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3416479)) (node (node (lf 10625612834976808796176) (lf 8486367065097252634678) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 50033081294923) (lf 1130512369261789222) (lf 50033081294923) (lf 50033081294923)) (node (lf 2007251) (lf 7305658333195195957270) (lf 2007251) (lf 2007251)) (lf 10469851164)) (node (node (lf 26941055082509) (lf 8043744292016778559552) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107619411) (lf 5682263782215928414216) (lf 6107619411) (lf 6107619411)) (node (lf 3547567) (lf 8191183122324250886182) (lf 3547567) (lf 3547567)) (lf 12885934144))) (node (node (node (lf 319495) (lf 8855337961075482624028) (lf 319495) (lf 319495)) (node (lf 9076653868811560468630) (lf 119855224012890) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 105785658223678075989245982) (lf 7305577262904345001996) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3375445)) (node (node (lf 14362787991) (lf 8855256909476329340980) (lf 14362787991) (lf 14362787991)) (node (lf 1613893) (lf 1130500273559961622) (lf 1613893) (lf 1613893)) (node (lf 61030076604459) (lf 855765297221861396) (lf 61030076604459) (lf 61030076604459)) (lf 1080958476085461003)) (node (node (lf 15369412773) (lf 963870384271835190) (lf 15369412773) (lf 15369412773)) (node (lf 42336231399437) (lf 1130507971886301232) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007221) (lf 792724797103849504) (lf 2007221) (lf 2007221)) (lf 136350985551916)) (node (node (lf 792728653582860428) (lf 918844282260521032) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9002984002601856041108) (lf 7305586267904576503816) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3227925) (lf 7231952432688632627242) (lf 3227925) (lf 3227925)) (lf 13691076684))) (node (node (node (lf 13758603405) (lf 6715425585324827770924) (lf 13758603405) (lf 13758603405)) (node (lf 105565532897460) (lf 1130484879457419272) (lf 105565532897460) (lf 105565532897460)) (node (lf 15504023779) (lf 882782497342226444) (lf 15504023779) (lf 15504023779)) (lf 3514795)) (node (node (lf 119859250954395) (lf 918833288486420532) (lf 119859250954395) (lf 119859250954395)) (node (lf 47834058006599) (lf 1130514567479771162) (lf 47834058006599) (lf 47834058006599)) (node (lf 69826572574823) (lf 7305676346494193844244) (lf 69826572574823) (lf 69826572574823)) (lf 1026932871938015243)) (node (node (lf 3825524745) (lf 7822284280641524072506) (lf 3825524745) (lf 3825524745)) (node (lf 6375989323) (lf 1130512370872401982) (lf 6375989323) (lf 6375989323)) (node (lf 1117028512710705334) (lf 7969741127546529169444) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 109963377180726)) (node (node (lf 3288719405) (lf 1035937872572366920) (lf 3288719405) (lf 3288719405)) (node (lf 8191327264458147414166) (lf 8781388844198808289288) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3260711) (lf 7305766438277950718008) (lf 3260711) (lf 3260711)) (lf 131955757547606))) (node (node (node (lf 2214731785) (lf 8855301941074556616748) (lf 2214731785) (lf 2214731785)) (node (lf 1126002723126591642) (lf 1130534357481406472) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1099008066820014244) (lf 7010555458514021908492) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3539307)) (node (node (lf 2214846487) (lf 9150666023434607001652) (lf 2214846487) (lf 2214846487)) (node (lf 57730333745223) (lf 1130494776941264932) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129856913457) (lf 891794097059708948) (lf 62129856913457) (lf 62129856913457)) (lf 136347495776267)) (node (node (lf 25841543503907) (lf 1035930175990972474) (lf 25841543503907) (lf 25841543503907)) (node (lf 1695945) (lf 1130534361910591562) (lf 1695945) (lf 1695945)) (node (lf 8523604031) (lf 7453367401470543560740) (lf 8523604031) (lf 8523604031)) (lf 125356808634426)) (node (node (lf 1466419) (lf 981896877409255500) (lf 1466419) (lf 1466419)) (node (lf 14564368585) (lf 8781442887394336833544) (lf 14564368585) (lf 14564368585)) (node (lf 3391797) (lf 972885278631592004) (lf 3391797) (lf 3391797)) (lf 15436071014)))) (node (node (node (node (lf 1155209) (lf 8486322014807327686684) (lf 1155209) (lf 1155209)) (node (lf 1499191) (lf 981902373625217110) (lf 1499191) (lf 1499191)) (node (lf 14832853149) (lf 999873891047030792) (lf 14832853149) (lf 14832853149)) (lf 3211591)) (node (node (lf 14295474325) (lf 1035922479409578028) (lf 14295474325) (lf 14295474325)) (node (lf 35738356228145) (lf 1130494775867523092) (lf 35738356228145) (lf 35738356228145)) (node (lf 62129454243913) (lf 675621314945531924) (lf 62129454243913) (lf 62129454243913)) (lf 13422362635)) (node (node (lf 1297071879269613584) (lf 7822320307239519846454) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 58829979639883) (lf 137999850209318) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023635) (lf 882787997316579350) (lf 2023635) (lf 2023635)) (lf 98967589650476)) (node (node (lf 1351106279510458380) (lf 8855419045659984740416) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1744981) (lf 6493920521460625080328) (lf 1744981) (lf 1744981)) (node (lf 3260681) (lf 7969876236634862157862) (lf 3260681) (lf 3260681)) (lf 119860189937736))) (node (node (node (lf 1188989885118226438) (lf 8043744272225569259548) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 66524279136309) (lf 8855473108646722584676) (lf 66524279136309) (lf 66524279136309)) (node (lf 14967038159) (lf 8781316788803793485836) (lf 14967038159) (lf 14967038159)) (lf 3490133)) (node (node (lf 50031738740763) (lf 7379562419573154644020) (lf 50031738740763) (lf 50031738740763)) (node (lf 55531042086981) (lf 1130514567211335702) (lf 55531042086981) (lf 55531042086981)) (node (lf 1630361895557480490) (lf 81370840039444) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 1026919677798285323)) (node (node (lf 88859811120685952352403462) (lf 8855419040162426601526) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 182524098150412) (lf 1130522265537675312) (lf 182524098150412) (lf 182524098150412)) (node (lf 8121147447) (lf 855785088431357984) (lf 8121147447) (lf 8121147447)) (lf 109963242962996)) (node (node (lf 1062946280693858444) (lf 8043735289215570313288) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 52232775721031) (lf 792708304429383688) (lf 52232775721031) (lf 52232775721031)) (node (lf 3277079) (lf 882798992432857130) (lf 3277079) (lf 3277079)) (lf 117661971955796))) (node (node (node (lf 253969) (lf 7084369473998944649260) (lf 253969) (lf 253969)) (node (lf 1531963) (lf 1130493675550572552) (lf 1531963) (lf 1531963)) (node (lf 57731139018789) (lf 7010501415318493364236) (lf 57731139018789) (lf 57731139018789)) (lf 3457381)) (node (node (lf 18143888236557) (lf 8855392017465150701620) (lf 18143888236557) (lf 18143888236557)) (node (lf 98531217821732469624815622) (lf 137999715434528) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 61030076833871) (lf 8191147083631627206676) (lf 61030076833871) (lf 61030076833871)) (lf 112158642372619)) (node (node (lf 3288637449) (lf 864793390150582330) (lf 3288637449) (lf 3288637449)) (node (lf 7449862223) (lf 138001460822078) (lf 7449862223) (lf 7449862223)) (node (lf 136905708437688) (lf 7453250307880231714852) (lf 136905708437688) (lf 136905708437688)) (lf 119858981978166)) (node (node (lf 4362477585) (lf 1080973869248757832) (lf 4362477585) (lf 4362477585)) (node (lf 1777753) (lf 7969741112153366380552) (lf 1777753) (lf 1777753)) (node (lf 3522857) (lf 882806689014251576) (lf 3522857) (lf 3522857)) (lf 126458467762266))) (node (node (node (lf 11879456909) (lf 8412634126500250615852) (lf 11879456909) (lf 11879456909)) (node (lf 69823350956087) (lf 137998104789004) (lf 69823350956087) (lf 69823350956087)) (node (lf 57731273252903) (lf 7305739392490930634764) (lf 57731273252903) (lf 57731273252903)) (lf 3359091)) (node (node (lf 4228112411) (lf 7379535399074901999670) (lf 4228112411) (lf 4228112411)) (node (lf 48933166948361) (lf 1130507971080994852) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175194289) (lf 8191327227616722354196) (lf 16175194289) (lf 16175194289)) (lf 136347898544139)) (node (node (lf 90067113590792198824411146) (lf 8043681241621995257920) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1974477) (lf 138004682096744) (lf 1974477) (lf 1974477)) (node (lf 1040449) (lf 1071946878650482724) (lf 1040449) (lf 1040449)) (lf 136351925076026)) (node (node (lf 12282405043) (lf 9150666036628746534988) (lf 12282405043) (lf 12282405043)) (node (lf 1117012018962530504) (lf 828737105206640648) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3522869) (lf 8191327255104513048646) (lf 3522869) (lf 3522869)) (lf 136355548954736)))) (node (node (node (node (lf 1220749) (lf 7527109337371195686940) (lf 1220749) (lf 1220749)) (node (lf 93696104703966975552176150) (lf 8855464093750886432854) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14832804045) (lf 666609712812425228) (lf 14832804045) (lf 14832804045)) (lf 3162443)) (node (node (lf 1237015) (lf 94566456573996) (lf 1237015) (lf 1237015)) (node (lf 106115691389105) (lf 1130514567077117972) (lf 106115691389105) (lf 106115691389105)) (node (lf 62129454227529) (lf 7231817312605183361044) (lf 62129454227529) (lf 62129454227529)) (lf 868363)) (node (node (lf 1351717) (lf 9150503894947532996662) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385855918090) (lf 1130507971483648042) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2056371) (lf 855768595756744730) (lf 2056371) (lf 2056371)) (lf 112161729380396)) (node (node (lf 97318390292621) (lf 1035933475868033088) (lf 97318390292621) (lf 97318390292621)) (node (lf 12544182333624451366932) (lf 7453151213295266594824) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3260685) (lf 891803992664358950) (lf 3260685) (lf 3260685)) (lf 131954818023496))) (node (node (node (lf 352267) (lf 9150566931048665137180) (lf 352267) (lf 352267)) (node (lf 4362543157) (lf 1117019159479009382) (lf 4362543157) (lf 4362543157)) (node (lf 1827037) (lf 7010456379322219577356) (lf 1827037) (lf 1827037)) (lf 3359067)) (node (node (lf 85232590957989897477251082) (lf 864790092957876276) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 125908377215173) (lf 137999044313114) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676941) (lf 7453223277486374420500) (lf 15906676941) (lf 15906676941)) (lf 98964502642699)) (node (node (lf 15436529831) (lf 1035927976967716918) (lf 15436529831) (lf 15436529831)) (node (lf 130305886871693) (lf 1130507972423172152) (lf 130305886871693) (lf 130305886871693)) (node (lf 7986798647) (lf 891820483057057824) (lf 7986798647) (lf 7986798647)) (lf 125356405981236)) (node (node (lf 7449485359) (lf 981894677043822664) (lf 7449485359) (lf 7449485359)) (node (lf 103367511432038939215151174) (lf 74773770272776) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3244315) (lf 999892582744703018) (lf 3244315) (lf 3244315)) (lf 14227947604))) (node (node (node (lf 1302673) (lf 9150404810258172526636) (lf 1302673) (lf 1302673)) (node (lf 1414164371814563866) (lf 1130504670667014152) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1603336999258325028) (lf 738667311682322444) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3408231)) (node (node (lf 86322065875085) (lf 8855401024664405458996) (lf 86322065875085) (lf 86322065875085)) (node (lf 126457663258823) (lf 138001057775648) (lf 126457663258823) (lf 126457663258823)) (node (lf 132507192058063) (lf 7305739396888977145876) (lf 132507192058063) (lf 132507192058063)) (lf 119853881704455)) (node (node (lf 7046733833) (lf 8043699252721969889338) (lf 7046733833) (lf 7046733833)) (node (lf 1958095) (lf 1130514570432561222) (lf 1958095) (lf 1958095)) (node (lf 2056379) (lf 7010555471708161441828) (lf 2056379) (lf 2056379)) (lf 131953610063926)) (node (node (lf 132504104607917) (lf 1117002667207360584) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526426865737) (lf 7231889363602151653384) (lf 66526426865737) (lf 66526426865737)) (node (lf 3309867) (lf 909828286778523704) (lf 3309867) (lf 3309867)) (lf 14630764634))) (node (node (node (lf 1450129) (lf 8043735273822407524396) (lf 1450129) (lf 1450129)) (node (lf 96111964126363120197550110) (lf 1130500272888872972) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 127008828350631) (lf 891789699013197836) (lf 127008828350631) (lf 127008828350631)) (lf 3252619)) (node (node (lf 6375858207) (lf 8486340043499488362550) (lf 6375858207) (lf 6375858207)) (node (lf 13490512069) (lf 1130525563267301412) (lf 13490512069) (lf 13490512069)) (node (lf 974931) (lf 1071938082557460500) (lf 974931) (lf 974931)) (lf 105563585773596)) (node (node (lf 1409195) (lf 7896125303430559924288) (lf 1409195) (lf 1409195)) (node (lf 1646737) (lf 6051162634893771505672) (lf 1646737) (lf 1646737)) (node (lf 3187075) (lf 7305703377987562766374) (lf 3187075) (lf 3187075)) (lf 116561118134336)) (node (node (lf 1387139475112869924) (lf 963886876946251860) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1558297154224275482) (lf 7969849198544423469064) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3359035) (lf 1071965570348154950) (lf 3359035) (lf 3359035)) (lf 6715389547731715719196)))) (node (node (node (node (lf 1613973) (lf 864776897476165660) (lf 1613973) (lf 1613973)) (node (lf 105015642742935) (lf 1080981566769725526) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825364451415) (lf 6493920523659648335884) (lf 69825364451415) (lf 69825364451415)) (lf 3440973)) (node (node (lf 84023517546408279781031942) (lf 7084369478396991160372) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953518256) (lf 137998775877654) (lf 12953518256) (lf 12953518256)) (node (lf 7047258185) (lf 693635713455046676) (lf 7047258185) (lf 7047258185)) (lf 810742494416699403)) (node (node (lf 55528894341157) (lf 954863185017077814) (lf 55528894341157) (lf 55528894341157)) (node (lf 119860593524939) (lf 1130525563669954602) (lf 119860593524939) (lf 119860593524939)) (node (lf 9224480056518695862450) (lf 84669374922778) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 125355869110316)) (node (node (lf 97318390243469) (lf 9150666030031676768320) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311307415701) (lf 5682272789415183171592) (lf 119311307415701) (lf 119311307415701)) (node (lf 3260687) (lf 1071947978162110502) (lf 3260687) (lf 3260687)) (lf 117661435084876))) (node (node (node (lf 9887652997286160605194) (lf 1116978477548781596) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 106115288719541) (lf 131949851967594) (lf 106115288719541) (lf 106115288719541)) (node (lf 1859683) (lf 7969687071156861091852) (lf 1859683) (lf 1859683)) (lf 3162463)) (node (node (lf 120409073885339) (lf 9150485879449511854132) (lf 120409073885339) (lf 120409073885339)) (node (lf 15369674949) (lf 1130500273828397082) (lf 15369674949) (lf 15369674949)) (node (lf 1957999) (lf 6789149498030877360148) (lf 1957999) (lf 1957999)) (lf 1080966172666970123)) (node (node (lf 7046750245) (lf 1080963974583681078) (lf 7046750245) (lf 7046750245)) (node (lf 15906480269) (lf 134702523285560) (lf 15906480269) (lf 15906480269)) (node (lf 16712130743) (lf 130849266532384) (lf 16712130743) (lf 16712130743)) (lf 136351522422836)) (node (node (lf 4228243495) (lf 8486529204579442917448) (lf 4228243495) (lf 4228243495)) (node (lf 122609976631495) (lf 7231862342004387381256) (lf 122609976631495) (lf 122609976631495)) (node (lf 3211553) (lf 891809490222497840) (lf 3211553) (lf 3211553)) (lf 119861129461846))) (node (node (node (lf 1187857) (lf 837764095804915756) (lf 1187857) (lf 1187857)) (node (lf 105015911211163) (lf 1130514566271811592) (lf 105015911211163) (lf 105015911211163)) (node (lf 1099008066820260036) (lf 7010528436916257636364) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3391851)) (node (node (lf 990878240020267148) (lf 981883683269722164) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1646665) (lf 138002265882656) (lf 1646665) (lf 1646665)) (node (lf 131957436235982) (lf 855765300040679444) (lf 131957436235982) (lf 131957436235982)) (lf 1080989262411497483)) (node (node (lf 7046897673) (lf 8486484160886587736122) (lf 7046897673) (lf 7046897673)) (node (lf 14966972615) (lf 1130534361642156102) (lf 14966972615) (lf 14966972615)) (node (lf 1941725) (lf 8781442902787499622436) (lf 1941725) (lf 1941725)) (lf 109963645616186)) (node (node (lf 131954281685164) (lf 954875279644983372) (lf 131954281685164) (lf 131954281685164)) (node (lf 136903762043093) (lf 6789194527430081380360) (lf 136903762043093) (lf 136903762043093)) (node (lf 3506477) (lf 7969885260326791331908) (lf 3506477) (lf 3506477)) (lf 136354743648356))) (node (node (node (lf 1812127763) (lf 954857687458938924) (lf 1812127763) (lf 1812127763)) (node (lf 106115691405471) (lf 1130514566540247052) (lf 106115691405471) (lf 106115691405471)) (node (lf 1108016365720846502) (lf 5682272796012252938260) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3473785)) (node (node (lf 12819095703) (lf 7527136373262611120182) (lf 12819095703) (lf 12819095703)) (node (lf 14564270277) (lf 1130500274633703462) (lf 14564270277) (lf 14564270277)) (node (lf 679987) (lf 6125057705276382412822) (lf 679987) (lf 679987)) (lf 117658213859356)) (node (node (lf 1417261) (lf 8043735284817523802176) (lf 1417261) (lf 1417261)) (node (lf 5839167571) (lf 7231754255613330292744) (lf 5839167571) (lf 5839167571)) (node (lf 3252619) (lf 7231952430489609371686) (lf 3252619) (lf 3252619)) (lf 126456722931776)) (node (node (lf 1387139475112755220) (lf 1026937271729553492) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 122610245001371) (lf 882780300735184904) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522875) (lf 1071975465952804952) (lf 3522875) (lf 3522875)) (lf 8412490002516081475612))))))
set_option maxRecDepth 524288 in
private def p26489 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3aae2aa8abb158e11c47198ac49ceb140473a86489127158c513488f86be3aaa3fcc88f1126130c3fc4ebd81ca033c02a80410b321a0c2c84ebb8ab6037e007801101bd39c61a88e709d730d241a68b569d6f167402a4eb58cee1842759c02700522c1a738c5551ce13ac62ab85170a16089414f82849d5b0a941da82d29d5715541e18434912b15541a4834d11232cb47198b2a8ff322443fc88948fd31f8c3f884cd0fd11fe6266889a8af738cc5ad414d829a39547358169110a15ec3fc8a749d1301fc7398abc8ff32c4c0328033036e155c14f8ad3050a0a1c10f80e3020603ec5528b1f1d562af22bdc169029a221472a855b0aae00dc0de8ead053e0a14143820f043e038c08180fb01ba3ac40c18eb3069e3a2403281830af62a7c54e82950ff13ace5708ac91d4a1fe606787f88af700940de803700aa16742bf85ad013215ec03f8ac88af700942aa8099013a001c03f83b50af62b147198ac69d6329bc5358a8114da01ac012834f0bc701fc2f141d383a60152756c169029a22147568a769d5f0d4402e4ead837a00dc2ab829f15aa0a141438063043e038c08180fb154e2cc455f8eab869e033c73d414d803205322f1c5e300a93aa633b85ac9d4f2b7414a8b389d4b2b8414a8b3c9d1306dc5548ad71582009403f806b01323a24751c5ad0cee16722f1c59f1c5e02622c2c58514ae056c532458582b205745a041d38b42074c2c285e29d433a8456480f515393a8607680f115613a56289850b1cd311f40994af7894e2aba575c035006e2af20a6c557029a3a4a546c6830b550536741816901c6040c07f80fb1cd200dc0de8a8d02620864007814c951b2bac5508ab9159e2bdc035834f1cf6033400b8a8c9cf7009473d4e6780aa399c2c44e8995522cf4012834f00a939a607d80ff0206038c2ab8b13157a2a9458f8ad3036e00d403f8025069e01ac02a859d0afe16b4442829f1d2a0a12442c219026115ee0de80370aaa0d24253888502e217442bd859b00aa01ac55b83f315c105360a68a5502a62c920a6c14f029a295a0b4c5590aae05a47448e691d3f05f40d44e85851a041a734ce891d323a745a18afb1cd2054c7424e9d8aae0a5c74dc21905093a667448afb1cd22c4409e8e849d2f0a3410782849d2b083c04c4e9385160a1c748c219053d3a2600c8e69950a2b9403180331d062c8c744810301fe03ec5b68ab5159a033c03f80251cbe39a473c805503722c44098820f013239de73b85aa9d1305a45728a8502fe155c143828d1d12032c06780c515993a260318e690066041c2df857b0b2600fa743c6850b693a0e2ab817c9cab15642ab817d03551836341860c8ff71a142cd41698ff639ac5918ae51cd2395408180ff01f62db455a8acd1cbe3984743807f004a00dc73c805502d239f605985b39cee16ca72acae51d0639f47408e55043e2c445a185571d120a1c14f8073028e299a744ce6b16463a0472a821f162206e40138ae51cd200dc7448e8f8aae0a1c02e828d06863a3608380551d17399c2de4e899d0e2b9272ace81041e2b947348557156a0094143828d1caa02642d585770b7a3a0c0838e8780c6019c5428e85801e299a741c0cb018a398456640c58aae15540624e818aae0a2a73ec5571cfa2cd414b82871cff015c0ee4e7d9cd62c8c3fd818115f6060c00c8a849cf7015473cc5991cef15dc2de81089ce703ec7294e6d8b5e19a42e34e658b561a0c2c44087820e021c72bc5bf0d0a16923fdc5570ff639947368e57047e0a2a72bce651cda0a5c59a87fb1cae155c0948afb02722c4410c828a9cdb395c5a18e6d02522bec0aa8b6e9cdb145c2828205003a081a732ce6d0ff739943fd8e729ccb155428a850b020603fc07d8b6d156a39945b38e3316be0f341da88809ceb1a243374e738aaa1454285810301fe03ec5b68ab5159a0fcc5b38e3316be0f341da88829ce30ccc18f4e5580fe39523fdc55b0aaa1454285805b020603fc07d8b6d159a2b9420f83f31cc22d9c719831f079a1fec19980dc8cbf1a1c32f4e6f8436028a736c557050d39ae2ab81789cd3038c2ab855501ca03245664e678d061662732cacd15ca39842ad855507e61ff4731c0dd002e036a730c0cd019e2a6c00b8a849cbf15541a583471cbb2d7c7198b669cb7155c72cc0570515395e2ac85130a0a1184010845e9cab2b34729c5570aaa03222fac5711135161e2c385f49c9339242fb4e518a420fac2a64e4f8cf6179e34385e69c9b149c0f782069c9714fc29082430aa117c634485f09c931a242f246718ce21402723c243051518ae33e862a9c8b14842a74e438c4e18de34486369c8314842a642658aae05dc13245e98cfa17a271fc1db00b938f6291845f0abe0e8a71dc53504de085271cc3d11c6f0dfc1c94e3582ee099a719c3590645099e2ab82669c63184c717c6690b5d38b60f882049c570d6416a4e2986b60c8a713c36300b938962868519079133be6778c8d0766339231fc6830c7d154e1f685529c4712ec2b04e218a42154a70fc55712d5387652f83f314c50f1e1e483c70a82386e1a982f705ad38661988e1786a20c6a70ac35305fa0b52709c41b0ac1384633d864b8d0e192a283c5150a0e12ec707c4130ac1383618683fa9c170d9c1bb805c9c1314642878e078262120a702c38707e9380e096823102c1) (q (ReplayFast.packedGroup 6 0x1542d086450cd6167c334860300b604cc2348f3d01c6015c2b484d504f6138c14681e49e7f3a9479d813115453cee0158f3f1e763d0e0338ec715a93cee79f8f3b0156141407e80e300b6008c0a18ad51e5e3ccc3348f429e970d3c72f4f499e162b9279fc13d02963cfc79d80ab0a0a03f4071805b00462be479986691e862b8a7a3c5550aae24cc13688f49e8b2b7c7198adc9e87170c07185550aae031c065810895f32be47918b209e8319a43014acf95a63c8c5674f3f80ce2b8a79bc0e30aaa155c79b81069e7703ec79d821302962d3a745c0551d16043279dc0fb1d4a3cec0a18f349e7b3c2c55a4f3b9d4a3cf453580fd15623ce407d8aab037e2a7c03380e300463cec02a85990d0616f42c880570aaa155c06380cb020e00fc146817f03b93cf6752813d00322a8279dc03700662a940cb8a6a9e7315541a3834b155e38cc5564f378196031a79acb2704262a9a742c0e300ae15640d68acf1d0a0772799c1b9022a00dc2cf85c700aa04bc23484cf09c2397c5b64ed58aae3b52798c909129d3cbe2ab817d16253cb67968acc877704041dd80a49e5b09445914f2b86462cb20cbc557032e05e2794c59b00a93c9e5898251164d3a6e2ab8e9a9e4b033c00c8a789e47155c790c19502f53c7e10c829c9e3b09440594f178046018478b4f1980ce0184567801914dd3c5e01f802f1e133b8c2ca4f0380fe0262780c55701f60a1a343cf0900a9135e26b85130a161a1a773c55b0aaa155c00e80191e1d1a1e1a9847c8a0b3c0478c8ee70a0917e634385f89513008c03380e7020e02643b5cea90b81153e33485d48a0b142c28287ed0ad6153a2ebcf011e062afc2eb8a4b02b2050c5608abb04322b0c14e876a8baf175c0088a889e07175c544801114963c0c78b82971e3d3c5e7818f010a2e142c78b8ee704453c5e78b8f01043a3c7a78dc41f0fd93c0e2eb8a891e02155c78e828701fe040c5648f1f04322aec781813d1e353c7e560815f15953c76561876b8aae1daa78dcab9040609322ebc5d71e331fb42b787809e2f2aec78ac14b15951dae3f6876b04da1e022ebcf010bae3b9e1218ee69e271cec3db80850e0d175e78080830bae14142858ac10e7608ec2a7c54f0fd5175e2828517047e081a2c1c5d7001a19142c145cd8bd619b42e64f11954e05745594f0f81c2031a784c6690b3d3c067848f010eaa09cc3f64f0d86ae3c2e27784dc9e13155c3b54f058aae0a5c1424f018eaa3c143c08f0105363a0407d80ff15822a74108813115753c062ab8f0105163c0478480fb01fe040c5648f0304913c067848f011586394c124809701fa3c0c5a64f09848a3b9e77387ec8aff15fc57f4f0795722afc0a88aca9e0710742aa850b0a2a1fb43e8841f1e061f12782c56f0fd93c0e1f183c89e032b0c7528aaa8c531a1c3144eff83d607e277dc1eb04a9387e0be8b1692130a342ab89091df6387a77ec557129e2426484826b04e62672484c93d04da242277dc26f11f13be62b88a3e9deb07ac0fb4eef9d922d22774cb4906922d42773c56b0fd53b5607d828a9d4f15cc5204ea581f2394a06bc5550aae035c0634e6f83da09cc12a45a58b4a1a142c54e1d957a129c56341cf838a073c0a68e1d0282056c5874e1d838a073c0a68e6f160605145a048639c3a292a0e7c557039e0a1c73781c5053d073e7378e6b038a142c2ab851500b6038c07d80ff02061384575829f1d6211e414283cd041e218c7538ea5069607240e78ed515522b041da807f1dad3b560ad829515c5218e2aa886910ca218c20f8b3d02b62daa768c35700b939be7378e731da23b5410c801114a23b7e0ae8b0e9dab39bc0e2857f1ce63b7c5388e6b15d615542ab828505160a3402d810309ba138c0988aa315fa3b5458680250362074c76cc34b068e3b62768c8850ab6036c5688abb151e03343784a699da23b9c53480cd14d93b9e06980cf15113b465458ab701a229ba762c06b14dd39be7778e730272155c38885550e3a004c75d8ab9015a1bc2578c0ff1cdd29c67628a9d01ca2a7a2bbc1c50aed1fee0b887f980aa1fec2e8457782d215fc76f8027036e3b9c0358ef11dea1fe401c80550b3215dc2c8800f0026005472a8e6b1d8604e45388af1064e010a761cee91d8629d23fccef11de61fe42bf4ecf828a2d923fcc14d0a16144c24381690ab2155400780131caa13cc76887f91d9e3bde1a883229deb155428a850b06860d3c1a68ef316b6040c21a843907953bce03a82fd00613bc62bf8eef828605145324eed8aaa2c6c7198b189dcf15fc773814314993bae2aa831f1d920c940204ecf9d9e2bd2774c18703062ba2773c01302722b3a76fc5571dbd3b962e08ee38cee1632770c55514be38cc52e457f8aae15fc76fc0ff04360a2a76ec5770b7a042a2bfc14d1d9a3b54551857f01ce2b42766c0351d9915fe0a68aa3004a05a476d81b700aa16642ce85770afe16f42d68ad11da73b4c01285570132083c142828d02193b6e2aa8349069a3b665848e33160d3b5e01280551d46027a76ac06900ca29440078a729da701fc76645f78d1217da768c46d08e22d72767c17f030239ac58d4ecd9ce62aea765c05b05153b262aa8e33063e0ccc53e4ec780d601a4526499b933615ac4ce4ec581ce03b455b4ec3830229c2760cb0908e22d5a75fc6850b25) (ReplayFast.packedGroup 6 0x3c5c568813d159d3c5e1a78ab701c6008c01a805511263d442cf86690c8616643418591039203fc2ab8f590ad23d5c1f98b1b02f2065c0bf8f1714fd3d6601a8557162e05e40cb817f1e2e29ea7abc0e308453d1e2b483f308453d162aa8b17163615a41f98a2491270d3c55b80e3004600d402a859f0cd2180c0e480ff00b6155419180e30aaa3b9c792889316913c962b48251052609e2773c5550aae3b9c56c4f11894e258255bc1c901fe3bac0b585550aae019c0348061156e2b645708ae515aa29bc0cb8e7115a63b9e56f8251094e0fcc4b041c983923b9a449c3f3094e224a775c1c902023b9e551814b15653b4e2aa8349069a3d12755c17f02f1171e0818ad88393171c0e4814b15c539e633b85ad1e05171e0e48ad08b2715542ab8f4704d609bc4b1458d8aaa155c482899304e6252a0e4c0e30046019c0e4858d0206164c5868ed90b8e39e41078f05160639f45888eab1d9b2bf4791815315cd3aae76681bd00aa16642ce86830cee16f42d68ed29cfb016c7854e79839216342c9816b1576019c07180231e0616ac576c6830b7a04322e3c58d03923d542c9c10300ce05ac071805b004615542c985c715da170c334859f028604ac55f8b31006a01541a38f2a95db019c071810c94f3050c2eac14b1665171e2c98211041e040c7828b3d0b8e04f457645c782d62b0401a806701c6016c0118f231e4a2c540838e790372170c02a8669068e0d2c2cb8eeb1675164e0b581430b262afc0a38ac1052e17522c9c0e30286019c011803500fe3c0c54485af019e19a42ea859f0b8e04f477382970b26051c53c45938032051c576458d80ce05ac07180230b1a164c5618f030b561a0c79d892f8b1200ba2c9c0e30b1a164c0e480230aae06fc09e814b125e05e473e807f1e062a242d680cf0cee180413b825114ea00645744e7d82d62b2a497c5930b1a04f40a180970a2e142c11381c902d6016c2aa8513125e141455f8ab91e462af42ea81d709ba2b3470e84a71c663aac243893b098624e2497c0e300ce06fc09e805b0046155401a807f1e062a242d785ad0cd219dc2ea859f0c020a740eb805504ee137412880ad1e2224b4262892e8b2716340b581c915762c1403f8593151239f45394f4384a209da2c6c16b0b1a2aec582859314e639f47a14f559dbe2bfa7a1c16b1576019c071855715f209447ab459382d62aec01a81c900ce038c2ab80cf020e2be42e182510cd22bf42cb859302f139f60668017151d2be603f80351cf907262ab828d0392083c1428af90b1b084c79d816b1586019c0718023005e163433b85c11e853d262ab81151c3d3cee16f8f3a969710e45a54f3b82d62b0c03f8097020a019c07180231e76026c2d586830b7a3d0e0848a93819a033c549801714f53cee02d83ad08722d2c1d982d5168d3cde0338f15804600ba57cc28d0aae07241078285160a09ac137877083930a34033809702d6038c01185d5157600d478185ab0b5e1a0c33485910b3e2be402a81c915ce055c58741c982d62aec01a828d00ce015c0e48aff00320774539817f1e2d2be602d85550a2e144c2858edb1db22c4458684e10206089c5828f4712120c3c5848e33090517560b58f1501c6050c0338023006a3c0c2d786690b3e171c77385d515f13cce23484e095f304f40a58af89e2f033c01f4f1196463c8c57d45d58046038c78185af0cd217542e3859f006a019c02d8057022a06e402a812f08d20774270817f02e205bc79984cf04a2040c5a84ee781c6016c797811503720154097889508d22a2e2708b3482d7155c79d8f5501f6016c2aa85591d063d8c545816b068e0d3c1a58e5f1dda138426e847916ba2b745a38b5709de0c7c7648e7106620a740d58b2b06da2d4c148818305e22182545c037006600e453a8e71163505ae74180fb01c6008c0b58b1715a6019c7738a8b00a93b9e741805b038606d45918f0b16252a2e7418ad300ce03ec58b80570aaa155c2cc86830b2216f479b828d0522031c58980cb03ba2a2c2c9c17f007d05ae2aa8557018e00ac0b58f4301f605ac74280cb01c6008c02a859915161a0c2c985bd0306042456a4e85837606c4593416b819603ec071805b004605ac7428a8b00aa06ec0de8f0b16a12a2e7ac8f1101c6008c2cc859d0d0619dc2de85ad013201e40848a6f01ae2a2a742c0ab0a0a016c0338a6f1ce23d2456f416b81963a0c055850501c6008c01d80610b2605ac0c280550b321a0c2de8ee71d09164e0308f631eb23c4407d80e300b6008c01f8f170b2a164c16f86770d0a16b42cd809d00aa0eb41da81bb037a2d1c5a8847905b53d8e7418f591e2203f407d80e300ae008c2aa8557169a2b8458f8067006e06ec7b180550b32167434186770b2216f42d68f3701320a3414880791662031c54c81dd0196035c0bf803f15013d8e07e805b0aaa3d7c7b0c32316c53d7e02d834506922d6c5b68f5d88f213827adc4a716c53d6679d85571e7a3d567aa8f5782fa2bf27aacf3b0156141402d8f511612129c58884dd161e05742778afe9ea7008c178802e9ea3016c7a7c55506453b662aa8ed89e9b070c5914f49894e3d2279fcae902ae2c8279ec20f02613ce623c8af302ae2d72788cf11041e3cfa788cea51e223a9407e8ab11e7203ec5558f3b15463a0c55281bb153e019c0718023006e))) (q (ReplayFast.packedGroup 6 0x17444848e331eba266454b80b3000e01fc0ba8af715692a5e54c81731332166434185bd0206038c128810915b126662ce86770b5a166434185bd02063a0c58b899915a524265568b19168e01fc78e417382e618044848a879da62b92484cb4300b603340678e6106923b2454b43159dda0d2459141739532040c7418ae302e60a4e40a8aa882e72a640818ae3015a032c5a1816b1d062bac07180570046155402a85990b36167434186850cee16242de85b50ba218642d6899d152a38cc1498ae50b8e2b7c26284a7062a05cc192803d02fe013453742938202040c0718023019a033c5438f03041e043473d8909094e0a4c5a449098046242473ecf3b005d39ee1498b50950f39f45434a9595ba03340678a95002e29f24cec16b1d062bac071802300aa167433b85ad0b321a0c2de8b43162e3bb4591899d00323cfa571cb430392016c2708f5d15ba033c53e80191e712a665a180b102d607247418aeb01c6008c2ab8e971e8e2b8c082860102d206f402a85990b3a1a0c33b85bd0b5a2a6473d8ab115422b8273dca9903923a0c5a18e9702d62b8c082860102d206f40588f4715d6038c2aa83f31e9a38cc56f8e7b155d3d365a1816b1d062bac0718add1cf62ab254cca99168615541f98f4d1c662b7c06680cf152f2a5c00b8a7e9e9b0fcc02d8add16ae3cbe0678ec895c707240588b431e8e3a0c74b816b15d6038c011855501fe3cac12881bb00aa3cbc2cd86850b6a174430080b3000e05bc0ba817f15c62d6c5b68e331eb52b8e0b58e8315d6038c01180550b3e19a43018b430162015c1f98e5d0ad22b8c13c4f4780b615547858f4b16b63d7c13b4f2f9d062d0c74b80ff0c023cbc54ccae1019a033c54c801715013cbe795825107e639742b485570ee139762aa8e5c9e5715545a38b4d1c660fcc5a44e979dda0fcc58f4aa9962e06f45a84aa1820e3a5c7814a6b955229ac00c815315412a4e5498ad89ddf15a42114e95864a0c7a73ec01714d539e6011809a968718040e482c31d292b8e14681dc959f3a0c0b58a8b8a0a38745664319894e0c62544cf47163d26660b58e83157a038c0118998933b3a0c569816b157a038c011855b14ea03740678951163e26660808aa51e062be4135810692a315542b483f3107120560dd8f4c8c0339f405842958b8e2b82058c1c902d6038c02d802301622afc14a8b2701fe040c0a68aa7166213847ae807f08d22ccc59582eb06960ed404d8e3105a10a560e48e8301622c4c0b58abf00b6156c2aa855704a20a5444a8b3509ba3d745998b2b05d60d14596831f1ce22b541b680dd14ee033c40a429583923a0c0588b1302d62afc128805b0aaa155c14a8b2b1c662cb47ae8b350997129c2b2896a898b06ec1288009001602e41888174852b05ac7418aeb01622c4c0dd80e3004601542ce86770c22016c2aa8b3305d60a5416682a51e550a5602d846908d62a2a058c0b102ba2b8a13bce3316c506c62b78a268163072402d81b109ba0534058827705222d442738b4e84ef06c40e4805b09ba053414e80b11d061614262829503923a0c0b58f2d159a038c011815902622d0c107821d04ee2ad473c8600852b0724098816b1d062bac0718023052a01542cf86690c06166434185bd0aaa083c13d82770986175c4c680ad020d13160b581c91d062bac071802315862d4414a80550b3a05645674295898a132c4ce40b18392016c0d884dd029a0a74741816b0aaa155c14a81cb1342263c4a8899902da2c8c55e8b170ad202c40568273163e04045448aa4852b0724741805b036213740a68585053a05ac07180230ab615647778291052a2b0c01d80cf01ba06ac4014eef95d6155c0e989a112a226642688f2d16a10a5602d829116a20a541a4834d1ddd0a5614a829102d62b0c0e48e8315d6038c01180550b3a2b3e567867702622aac2d6820f1e0506c62ac81b109e53ae675c8b5f068a2d9a2bdcb4d02022aaa0d8c1b1020615ea78bc59900a906c614e81b11cbe05ac2ab815d03962b2c5a782510eb9397e7418e5e83633a0c0d88e5f82ba2c820d8c55903923a0c72f81ab1ce2016c270847909c605ac57580e3004606c42bd8103166e3c5c1488ac5158e0d140e94f17836215647418e5f035639c4271816b15d6038c01185550aae0a7459b829104a2074c4a5894f061e3bae0ae8b649cbf3a0c0b58557039e0a7459b815d1596216c5904b3782ba2d3a42dc29104a2216a567cb37043a04c22c2ce85036a2c5a2bdc1c902d600ac2c28131043a086408241c98af63d5402d8f0b03912ade03484ef15a915ee0e48143029639f459941c9839203fc2bd8893912607040e18b0491272c440df8b508af72adc0e480ff1dd6155c2bd8ae516a22db44498ab982fa2c8a449c16b159a00d407180231cbe01542cd86850b6a016c2aa82511cc202dc1f98b67063e0c9475e8e71150915ee55b81c901fe3bac0b5855511262c345a68ac91d062c7c1288ab906920d342bd8b6295733a0c58f811502d62b2401a80e300b6008c2aa80550b361a142e88175094e3d82449c1c901fe155455c829d11262b3c7a88f2f15a22c145848aff0ad23c5a797c1431e5d3c5e14883f313252b3e0b58ace91272ae40b58893159f2aec0a18abe957305ac02d8555159e141455d8ab90646387255cc16b1e4604f455c4acf9126) (q (ReplayFast.packedGroup 6 0x8c02a859d0cee18442cd86850ba216d413c84c516752da61748b68967700bc011855506aa10d41d682cb05a60ba423484e116752c7613c85551c522c725b2c3051dda0d345508b22963b09e40898b65163a0c561a68e8306293a567308b2c963b2d940e180ef04f200d401780230aaa01542ce86770c2216b47418b1b163a2c64447835f1cfa2a9258ece83054a0d5401780230aaa10d41d682cb05d22c72744c02f00461554583888f06be2a8c73ec43500fe0eb404d4e7b80463cd404e8aa6961710e45854e6186be397603b805c96d70d5421a4b6584f2044c26a4b51875a3b5a59dc43916d1044e077803500460d8c5b28e831eba137458c8b511676184433b859d00aa06d40894b6595ee3a0c57e814316252d4657c8e8316312be61a28af8968706d40df8afe967715540178363086a0eb40118af9054a3ccc1694b1d88722c7257cce8316352bde1b18f0a957301fc1098ed686472db40de834d006a00bc011855700aa167433b85ad15722c34145820f043e3c0c55842798cd609e4191806715c12b8e235896695b72c345b685130a16155c5ad84870bc711c44b34323864609e45b68b63069200d4055802f0046155c56d8b4d1d062c7c0de8ae3161a0a2c107821f1d42178c54b4ae384f22ae655c802f0aae0a1c14b814716792b6e191827916da3a0c2658b1e9573050c598404383063a540214ab780b20792554c46b161d2a4e5838143165526660b48b5084f309e4335c5551ded13562ab8ab884f30c8c1f98b671e9603c401a802f0046155c7418b1b037a09e43358b490516083c26a80550b3a167c33b86690b5a180c5498aa88cd7017403b899884f30c8c1f98b671d062c6c0de8f4b01e200d4011827900aa13560338ade84f30c8c1f98e83163603c401780230aae167433b85ad04f22adc5a442798b421914335859f0cd2180c5b381bd1e9603c4128856904f20a3426a8b2d05222b7a26ac35316ae01645b381e509c61354567c46b16c92b165b385130a16155c2438ec112d12aa6017855716122b145a48aa9050d2b160de80f11e4a2b7a55bc28b050e083c5548a9316112aa60a3814316760a5c5964aa186ba3d3a191c357064613742778b3102ba2daa54cc0e515c12a4e10f8f03152d0c8e1f9855506ae0c8c536c35709ba13bc7758b2c93332cb458d82690ab2155c0388adf053a205653f81ab0c03060c42d45b3875a02922c1c181039d05ae1ab85130a16155c14584e1043e120a058c48309c100be02d816b005e01a403080b1157e29b47388f0b159d072626e8f5d09de2caa0b9c5150a160b0c1e68555162e2a9458f8b23076a15a450a411389de2c4a058c02f00c2019c741855515a629bc7388adf01622b94253811304d20a541f987d0822700bc033806114de39c456f8e8315a602c457284a70aaa155c56c811304a20a8c4b08adb06160cf44ac4113805e019c0308a6f1ce22b7c7418ad301622b94253805102d62bac56c8ee704a22b840808a9f00fe3c6401181130b0605d2058c02f00ce016c55b84dc805f07240b5805b0aaa2d0c0178ac51c663d74567402f82e62d0c0b581c91d062bac071805b004615542ab802f0206040440a8601016216cc7198999152616d4342859b00aa2424774825112c6258457c84d115c92a4e05a80b700fe0944555499980b607245a18103102a05ac7418aeb01c6008c18a899900a902c6300802f0202040c0b98b4302d607247418aeb01c6016c011855501622a4c54a8e3312123ba403f8251017216dc33b85ad1e7a3c0a54acadd1e5e3ae2549c0b10c02016c0e48b43005e040c40a810102e605ac7418aeb01c6008c2aa80550b32166c34186850b1216d42e8861915522a547198a6b00fe02e41288e7d15b129ae5558aaf133b131418c40b18c02016c0e48b43005e040c40a8e83062a2672017c173168605ac0e48e8315d6038c02d80230aae1804017881501fe05a40de8ad3154a3a2405880b50b6e16d433b86850b5a16fc55040b183923a0c017860100b62d0c40a8169037a2b4c0588e9d153100be30081c901622d0c7a3817302d63a0c57580e30046155402a859b0d0a16d430c8a931d3a03fc0b4802f016a002403f8aad154a38cc535402f82d63a0c57580e3004601542cd86850c3205cc2aa8ae315ee38cc017800900fe29ae18c8aae805f2bdc0b58e8315d6038c01180550b3a19dc2d685990d0616245358a9f005e026a535c16b1d062bac071802300aa167433b85ad0b321a0c2c480cf14d639e4017c3ad00b6008c16a82df005d2bde5a18add1672033c53e801902a62bca571ce8315a62a6658a80cf14ea00640a98ae89527167c33486430b361a1430c85b515d6038c2aa8a93016e02d40048a9904a22d1c5a88e3306322d2254cc59f0cd2190c54c4a9381c62a645548a930aaa155c1288a9512c6258471985691eb52aa67308ae495332c5c58f8eef1645132e128855709952a5e55883f3155d2a1e5b683f31cb905ce5a181c901c6016c2aa8a99020604040b98815152e2aa42d98e331eba3ba4128890915f22a1a484cab506922aba2d9c10102062d0c0b58e8315d6038c56e85b312112aa67418b191eba0c5240ac815037606f45a38f5d16a120567418b1716323d7440a4a9782e62a640808103168605ac0e48e8315d6038c02d80230aaa01542cd86850b6a) (ReplayFast.packedGroup 6 0x167433b86110b361a142da816502d600bc79380b9001201fc16585b3154d0c8e5938a71166909de01782770686397213bc277005e16ac13b8e83005e155c1918af70516083c10f8b61006a008c2698a0f037a01542ce86770b5a0d4c54a4af786463a0c0b5802f1cba2bce1aa835709a6283c5798a7115ad2bce1a98b4694e315542ab82510ad2258a507c35706a62d7a269c35316310c8e13b8e8302d600d401785550aae0b0c57982690516083c10f8a711e1605a4507807f09a60c8c21a8f19075a06f476b4a7195e609dc01785570516087c1078e8302d60d5c0b48a0f09a60d5419144d38586142c28a841d079a134a507caf304ee00bc2ab828b043e3a0c0b5803500462a9433581bd155e01544848a710b35134e01a855500fe0ed45078a1509a63b5a579cb611d0600d40118af306ae0a4c02a859b0d0a18641ab8e8306aa2a62579ce8302d600d40118357052601542cd86850c322bcc58b89990cd624245a44af3806a008c02a816b0aaa155c59d859f0cd2190c0b58eef09a92bb61d6802316320f0c74e8aa495af15542ab8b5b163e2db471982511e222d8a54cc16b006a2db458f866b12122d8a54acf0315592426152831886470c8c58f45ab81de3c722bfc0ef01e22d3213bc02f0a2e142c2ab8277050e0a2c14b82250b5615fc0b48f4b069219ac75c888f16c516ae5b085ab06aa0b422d5c2770aae00bc14382970b5624240a38353160d24261a98b388b5709dc1ab81690aae00bc14382970b562c0c3358b09054a24240de8ecc944f00bc2ab8287052e051c56b490984ee2b44017835702d201640b5803500460154747859b019e1a145398619032e0c6457e45ab805e09dc2ab8287052e052c0a38b4085a303c454c4277805e01dc13b834300b909de13b8077005e0b4474a8b4c85a301dc01780f100ba09dc582803500460d441a9835716922d1c4498999054a11c402a859d0cee184416682eb169d09de0b5802f0aaa145c28580ef05a209dc57b8a2714fa38cc44782271212164c2d58edb042624cc268892c8b573a842d58aed15c929f62aa834302d602ac2ad8eb9063e39c470c843906d603745a98a9516b20bbc4124a27858619ac75c4277868615542bf8f4b16da0d341a48277144d15fe1a18f0a85a303bc01a80230afe0d5457b889300aa167433b86110b5a0b445858e890afe0d540778035004600bc0b58af7112601542ce86770c2216b41688b0b0b321a0c2de8555086a0eb428b850b157229f44478227153e164c0864a7d95ba042409e80cf15e6006453e42d18aaa00bc21a83ad00463a8421c8b6905a12aa60eb81788aff15fc5b04951819e25422bfc35715520d4c2bf4aa982d61554289850b0586121c7498b0d162215a45548a249d2705ac2aa85571d2611c44af8a2504a215a40be8b1e9d2705ac2aa855716da135459dc2511527159c4b14a718d0a1862513c5550a26142c2ab8b5b16be121c2b48a2512c6289c260825114562c642ab817903b20172213c569084d15fe0b585550aae2d6c5838b5f0ad2258c1288b191e4604f457944c5962211bc5b742d185860b2c16882a51e9e3b045b3427994f6065c58b416b805e09e4769802f0aae15fc7758e931dd615fc741816b167613142aa8b47164e38cc7ae85851dd23a8a2bfc16b04f200bc0558f39097e3c947758ee71526223c5388eb10afe3bc40a188949de312fc01a802300aa166434185bd005e00ac2ab8287051a3bc40868ad49e4b3ce425f816b098a15545a38f251c663ba279ccb3b098a3cce4cc84dd005e3cbe1bc805c9e4b224c751c16b04f215540178b3b086a0eb4262803500462d1c4478aab00fe03b45a5c0551d46026a0b5c2791676131401a80231dd63c940b58999029a0d345938b4b15b206dc17480e5125f01542cc8683125d05ae161855504f200bc21a84c50a16145421c83cb02d62cdc5934f259dd62cec2628279006a008c7928999069a2c2c77386110cee167402a80e515aa050c5684f2585862cec0584f1d8156155c0728a7115b2087c1454f199d06155421a850b0aae145458b84390516087c1e54eeb96762d860178e5c96170d341618555005e10d41d6802316160a947a78ec116c20b42585c34d0aaa00bc21a83ad00460b2c16982e908e22c2a773c1b703822bfa769c05f1d2b0d5402e4e7d842638a625388f8898b131402f802f167601725aacad3032e29ba058c5130a1602c258ec5551c51256617482e516a913162aa82791c5203bc13c802f004615542628343086a0eb453c895916ae223c557807f013616ac34185bd15be04341488e9492b32c74262802f068609442ab8307061e25641b8805c96bb0a444a74a7985860d145368eb8898b2c740dd80ef04f200d401780230aaa01542ce86770b5a131453c84cb16ae223c1af8e7d155d29e62628b1d037600d4077802300aa167433b85ad04f22b3c7508a791eba3c2c595815d16b93a862aa802f159e10d41d680231d423a7603f809a94f309e458e81bb006a03bc01180550b3a19dc2d68e891d3a29e2750cb5f111e2ad255cc0ef006a2ae274ecacf005e3c2c7308b5e959f0d7c1b18b5e898b2c740dd803501de008c02a859d0cee184413c802f0aaa13142658b3b086a0eb45b08acf05a12d86174843916c12cee1aa8278898b13145368b66898b2c740dd803501de)))) (q (q (ReplayFast.packedGroup 6 0x178a18cc4cb16210c56003855714a2292473e8a6684ef3c3454585170a1607241138053000e15545298b1716362bf45528b2304260d2402f82c3062a0d7c21a83ad157209dc56943158aaa2c7c74b85691265017e59185130a162c64243805f0aca24ea0e4c1c91e1a2a2c18c831486e7033c5424315862a01cc02e432392ce02b475d883a862f09442ab8317094e25ac2b48ada862f142c289848716be2db41f9831686333c340e4835506a60c645a48b6316ce09442b48ac486330c645a68b6d04a2129c56d43198a16144c24383f315e60c5c08984a713310c5e2aa855704a229c4262895e862b001c2aa85130a16155c5288a5914be299c12884a712c2218c44784870bc6297210fcb230a26142c58c848700be3d120e4cb1b1e1a2c8c1a48afd004e001c5298abd00a62bac56981c9043e015413bc063001e29d210fcb2306922bf401385550b3a19dc308821f111e10d458c83ad054a017c169421f8b3e19a43218b2306922a2458b41c99646144c28584d306aa0d4c02f8b1f090e3d12029c053037606e4582405380a62c5a0dfc363016105ae7808ed5052e089207bc343068a3d745a3406980d22ad2017cb2d1626129c59a4007805e15542ab80c901ee001c55f815d159505367428585162503de7868e8301ee15542ab802f019103de0038505159a19ac70e4069894e2a9202fcb2308e22bf2029c1bf15f9013e3068588801703cc07b8ab11d4a2b22003c00700ce01a456a800b000e01840338053009e017c0b58035005e008c2ab866b05162b7c537820f032e0174569835306ae2b740b489090c3619dc2d68a2715a2087c7818a9e8017001c033800b15b1044e58289990aaa144c2858487168e010e2388a228017002c003806900ce2b54003806100ce2d52005c25102d615542ab8764800f09dc003800b022605a40a6804302863b6a089c00b000e12fc13483431e65002e003827702d615542ab800b0226010c0e4825112c2258c268829d15ca0c26148894a8393001c0898f4b0aaa3ba44cc8b4d1c660d3453e41138016001c1a181131eba2a840e48b47068a2d220e4c34309ba00bc550816b0aaa155c1288a6d12c20c2402e837312ad044e0898a0f0392044c005827702d600bc2aa85170a16155c1288315053a05cc4a582270522223c56e4315862a044c0a18b0c862b001c08981431db10726089800b000e0d0c0b580ab0ab615541a2834b03922d345a48ad91ce2386418f843906d6037453d8959019e20920e4c00706960d1413b816b04a2072458e8a78839305942aa85590aae2d8c73881ab1502060c42e4113800e0d0c13b811303922a841a28b2c822709dc593800702d600bc28b850b02262cac44883471662223c14e822702e7164c2c64113800e09dc1a2834b165a2c74598400b800e002c18a84d48087225459a400b800e3a0c58b800b1dda0c141a38113163d002e5b28af8800f001c13b802f0aae0a1c1458e910646267476f4007864609dc0b58035005e008c2aa85b31d06161402a859b0d0a16d42e88619150605cc021800713322d1c7198b49094e0c6418b800900160c9405a8171019605fc0c18a7b017301c4026400795e616142d980350aaa155c12889610172001c03d807f02de060c0c08ec9084e29ac53884a715ae223c5ab404382e62a0c2d9803500460c8c13b8e830b0a01542cd86850c321664341859102d61554273899912122d247388351008629ea273c173150616cc01a8023064609dc741858500aa167433b86110b361a1430c85d10b6a05ac01785550aae09444b0896301720024003807b02de0604273842714e2133454c82d3075a10d2273c5570aaa05ac128896306aa2a642b484279536007457d4173950616cc01a8023064609dc741858500aa167c33486430b3a19dc2d6816b005e15542ac8b23162e16ac0b98af3084e10d456b856909e62c842738a2a884f2c8c0b583ad15da109c56b45ab82b22c520b9ca910b563a0c58b8a830b660c8c13b858502d600bc0b98593053a16320b9ce83006a1554107821d02e62a9421a807f16a12a467418b1715062c8c2d9803500460c8c13b858500aa167c33486430b361a1430c816b06aa3bbc54c4a838b6600d4011832304ee3a0c2c280550b361a142e885b51cbe2cdc0b58035005e094405c800702de060c1ab805d00e20574541499d82860c8a2d5c5b3064609dc4ce8e850b56283e0a18b048b5700d401180550b361a142e885b5064605ac12880b9000e05bc0c18181028616aa4cec3231d06050c57e45d586ae13722d9c0ef01ca2b622d5ca7300322b9a191c277064616ac0a685d515fd16ae191827706ae2ccc2d581c902962bfa2d5c02f06ae13842ab828b1666144c28582c3090608640af8b24864709dc0b5803500462c9c07785b3166a070c02a859b0d0a16d42e8861906462244741899d16250c8e13b8b2701de00d401185b3166a070c02a859b0d0a18640b58e83162616ac19182e9153210e459745b384ee2c9c07783570b663a0c0e48b130b560bac59945b384ee0d5c59380ef02d600d401185550aae2d0c57f80550b36167434286770b6a16b45078b2b1d0616cc7938a931661283e13b8b2701de05ac01a8e8316263c9c2d580b905ca01ec594801f152122462aa88908b6700bc2aa843507860eb473d45ab806a008c13b8e8500aa) (q (ReplayFast.packedGroup 6 0x243412884d109862c6c75581d2805f019400580b102e2040474185170a16089c14e8b430aae00bc0348ad115a62b9454f821304ed01a60b980ef006a0a440358efd061e01a401280550b3e19a43018279094e01b457e427981de2c4459182131e8500be2ab802f1e4e3cc20b8ce8302e1087e2538b6c80cb002c14e80b1168603bc003806514be2c245968b6715be009c148800f165a2b7c03580350ab629fc06e80cf1042207c2688e8c82df2b7c5b380ef006a15542ab8f4b0ad201544c989530b3202b476e40659d060192036c2130aca2432032c00b053a02c40b78171039201940368e9480cb002c058829d02de156c2ac85570356037410f831900160a745a18064843f2d0c57e8027043d0726003855714ce294c52684a704a22d720b7cb1309962cd2058ce83001602c45848ecf165902c60e4800b0a2e142c14e81710202089c0b780b104a2003c003855714a229545268a490522084c476416f80160a7428b850b0392016c27081710202089c0b98469168603bc01a855b0ab2155c0d580dd062e094413c816f06332b443008a7282df009c08a816f025e05141098ab282df045401385c90b8a191433b85a10ba605d40b7830f03063b1402a42798a2e142c113855715fe2b5479a827914ed0c5e5898afd028a2c82184c5590356001c529830914a9072600581c9000e297c14e829595be003c58d8b2d0ab2155c40a41c980162d0c07780350aaa155c14e81c915fa2bfc5688251052201ac35e894f12960c3c02a85990d0616f408580cd019e2a3c00b8a728393002c14e8357168615540b88435075a019405882510392003c21c80070aaa155c5268a611d8e0a444a7894b061a0c3c4a28ab9067a0dac5248a5b1286223c1708a5c8393002c5a1829d00ca001c0078a5480cb009c07780350ab615642ab81ab01ba087c1288115052a072418b8a6f0306019442f816f061e1fe218bc3090aae216c0098ec28613001c2ab8a4d0c02291214ac251004e00d42aa855715aa29dc03180cf10362064186830f1d79087e07780350aaa2c4c53a8ad3019e0194148810b103e20742e1830f0d0d065e2cf805482e3002c14e805f001e156c2ac8557035603740b88251032e07241f98ae10c022a020e4c5550aae252c42e8291030629ba0cbc5550aae2b5453b8b31019e0fcc40c41718aaa2c4c53a8ad3163e033c14883f31039017e00385550aae294c52a8a4d10c60944184400b8aae002c786817d1515002e2ab81971c3e065c7868ee91332224c0058b051e922d240038a5900be038c25381c9020a171c0078027000e296401a8a7b00c601542cd86850ba205c4009818515dd07260808310832f065c02f80071de6297a0cbc55702fa145c2858197044e3c3410f800f0a2e142c113821f0ab6155c06e81c904a20a54253881b062b004453442958aae2c445728a85156a084c13cc0cf101907265918afd14ea2a945698213019e159440941979e1a017c161800b0aae040406f8ebb001e05f4089c5550aae044c128819715ae29c440c837315c9065e2ab83f3150e2b8454084a7019e206a089cb2314ea2b4c4a88b1e81bf001c2ad8a6710c6298c5268a7114a6065c06e8951148902c6003800f14a5017e01a800b01c6016c75980b11d72224c02f8b49160a26645a38f49054a11c40e48aab00fe037c2538279001a15e4342859b0c1e015475680630529037e2858b0500b602c44cc8b4708e2001c52c8513090e156c2ab811312ce02b406f883a83932c1402d80b113322d1c238850b0a26121c2ad8555012e15ec56c83f30226129c58b8279032e033c06e883280bf142c005805b0162144c24385170aae017c5848b671d820c5c02d80b116ce3b042858513090e156c2aa810116c615a45628a2504a202b458d883d032e037202fc00b00b602c428585170aae0724113831902fa142c28984870aae017c18a8b0715fa2c3c12884a715c50c662858513090e156c2aa855716222ad45af821316de11bc47b892b1e5a02b40cb80dd101d0c5e1138aaf042623dc49b893b04a209b42618b1b120e2aa449c431584260d241288aa480bf155c02f827784a238a210fc00714a6094418a41c98016016c058855702020c5c0be821f163d06fe03b835300b9002e741800a815f15c4515405380ee3a52005c5130a16155c029800b151603bc076857f16922c1458b89991556223c2538487168e044c23880af12cd002e0e48ac301e6002c0df8a9c839303bc076857f155606fe44781be80a72bac003855903923c3454582770646014c52c8b491332129c0088013001e3aec53481ad15de29ec0c288008623001c52c82c30aaa3cac008800f1d7629a441a40538a2e142c11380530aaa155c128831116122abc5b38027022a01fc10988fb11f215a42668b63025e0d7c21a85c9075a19142d8809e8623145c285822705860c4418c821309962ad2188c2510aaa155c35c88f511f20fcc03484a7062201fc5888b6d159e045421a83ad013e16bc334858100190c8e13b8f0d1516142c00385130aae121c2138a5916922c145a3899908e2129c1918112884f142c7868513090e09dc54585170392089c2ab8251084e2c245578b671d82084c47b442784ee3c3454582510a2e142c0e48227062e0c541aa80730aaa142c28a843507960f8401843498aae084c5568ab500d2) (ReplayFast.packedGroup 6 0x15f6771854d1d5215f478a459986a60b522c9c5210ac116361c880888b0b105c2b04581874a17922bfc35305b915f604483d1013515ee0d2856080bf034402f457987ca042a02fc07b0376017a089c0e70225154e0738e7885a714842a940b3806a02ca05ac03501690b3e01482ce859b00a4166403f806600fa165c029059504be01482d2816f00d405b4027804e04ba04fc025013d026e012809a813b009404e4099804a0262189c03906250106019804080d3148403445658cfa19c22a8c67d0c65153e33e864c801b19dc006454d8cee169a282c6831e2d1406341861689cf181c2ff44d58c0e17ba269c6070bc1134630385ce8997191c31e44c58c8e18ba243c6470c45119e32385ba88cb19b433144638cda1962230c66d0c41117e336864e874b1a241d244278d121972203c6890ca91016302860a880719a432144018cd218d21f2c6690b850eae3428608875319d428043a78ce614021d2c66f0a0100362be800c8747148c23042098a4e0822105c5270415098e2ab826286e714941d2436d8aaa100a1b1c55508090d262aa84068647155420043198a46117a18bc52308cd0c5629184628623148c232430f8a4a0eaa184c525074d0b4629283a2852b14941d442078a4e081a106c527041908162938204852714842a842618aae0982021c3050085001e0038ee0850f14ec72042798a4e38b213bc00714cd09460038a62843f001c5304211800e297a0e4c00714b906e60038a5a8363001c52b4175800e29520b9c00714a505c60038a5082df001c527416b800e29320a6c007149103de0038a4681df001c52240df800e292a06bc00714b103160038a64816317ac036c66d0bb901a61f2853d0a99017e01b80ef04a202cc0ba854f0b71010e00585170a16010c752816a80873a0c021805f00d201b40058f050aae0a2c07f8555125a003c0038a4914ae0844528406d80be175c005855700860a2c07f81031e0a2a5c1f98b0d167a08443aa406980be175c005855700860a2c0818f050ab6155406e806900da0c5441a406d8016155c145810301fe2a5c1f98b0d167a01b4108881080d3001c43180d680bf01a4007800b00863c1402f8abb15820524565405f8086156c00580dd00be3c142ab828b00d2016c142855501ee129c74c84dd03ae0c5440c816d0ff901b657080cf1501017e00585570516040c1f98f0d01bd010e74180430016142c28b80b1044a03fc007805f00a6175c168855b01ba01cc07f80390aaa004453488350d360fcc5868ae1163e2a040dc80631d1d017e005850b0a2e02c411280ff00a6017c005806d15a6129c7868e9880db002c021850b0a2e02c411280ff018a02c4021855b01ba15542ac855701ee0044534881902da01b43fe40f795fa2c540a48b20818b01cc02e834300720fcc1868b0d163e2a0401381b900c63af2021c0b1000e295c52880431e4604ec52740438016142c28b80b1044a03fc0348f0d00a6002c0b4800714a21554289850b10c606fc52e8487008502c674180c5001e155c0058297050e015c05881dc818b03140058557052e0a1c08180070aaa218c02a40d7800e29342eb855b0aaa037452280cf10690316741855700160a5c143805700d2077400780b18ab201b600981ac80d3001c07b405583622632005c00b000e01b4005800702de02c4741814d053a002c03480391d4a001c52a8ec71492293401280f30522035c523807900aa03f453183471d1501560038ea51492009401c8555018a032c08385c10b8619dc33485ad0b3e026c02a83ad06860d1c21a8a6281af001c5298a550ab2035c52281ab1ca6060c07e88690ace298a0b7c06914bd044e03c80988163002c00380b100d903de5298f0d094e299a058c00b00d202c206fc21f163d02c6741800b000e297c5298f0d14ce02c45318569094e1fb2058c0fd00a501b652c80698ab615542ab800f00223c3a032c025004e2a8a005c00b00ca001c52580131e0d01960058e8300bf3c34545400b80163a0c57580070ab2019402f8a5916922c9c58b80691332129c0088013001e3aec0d48ec314d22002034cb2715b201ac072800714b23a0c0a6802f01ee2d1c01482a500aa167433b861106ae13842348b4f059a0b8c00a8b4480bf019414e8e83000e017c14a8a5e80bf002c032829d00be3a0c03482510ab615542ac85570022003c75d801514d20d0440c881b061a205a034cb13164205440098ae880bf3a0c00385550aae294c52a8a4d00be0c2412881c905220d8c017894f1296137452e830d128a29941b6833d12860b8c52d40658016001c289850b00ca3c34034806d14b101a678680650016001c289850b00d201b452f40699e1a019400585130a1601a4036ce691cc210c470a40699d06001c53384cb14a501967418aeb000e15542bf806514b22d2458b8ad9169a0d1c1f98f0d13320a4c25386d706222d1c48486190d0a166c02a8063001e29ea032c06516c63c345b385691d062c6c56f800714be156c2ac800f002629fc06e81ad15ea033c0c2880480cb002c78680df1d06156c289850b001e037408982c31cd100be1b08f5c8017002c0178abb157e0514565402f805e002c5828b27028a2d3a017c0b100162d0c07780350a2e142c2ab829d00ca00bc5848b2d16ce2b7c013829100d605bc5b18101044e2abc77e821311da))) (q (q (ReplayFast.packedGroup 6 0x12ec36546b18d62216c25d86b30d911ac60198037023e06442ed85d90bd2109c30586b109fa11040fb86950ae208a44b186e68d6300dc019811f03221ac42ed485b8d4a1ace30584430cc21ac62a786ac8d5f07cc11046ad823a23e234fc69f10b61aca34fc6b109621abc3058665090e00e401984b30d5a0cb425a869f006e199c2698adb089e064256dc4b50d3e12c435786b10c1619842a7892a925f143c720485b8ada1ada2e5c48d10b5058e0b187550c96172a2f7c92f000a17ba167c2a1059d2b66157881895931bf437c83d70e1520d656488351a392b5e208837295ab15142a182d895a7271c4e684c113a1271e26384c3138d2afe25184a1138529c6204838b06d9201e3ad8741045e1fca3ffca7102862afa3fac8070fea04743ff48078232046c4034a9f882a2a7a36bc4410eaa131c36b4ad188360382567c41705292b361c0839295970ffc0614ac981a6033461f4ac588761582561c0f5076a026a560c4150ac12afe09e8d58957b034c0318040957703440444ab98a9a16da55ac0d30b4d168603185a0956712c45114ab1970a2abe1758c8e955b18c426a81fe85cf0b9c1768bfa95272a4c5cc4aab85d60ba46784a95952a377c1798de2952b0bbc54a4aa985ca0bac1748de6954f253c22c4aa586761582551cc0305c22ffa54fc4b50ac12a5e54b8c00953b039c08645838b0605ca54dc04304212a6629184b71c252a5e5fe82e318152a561788df095270b9c5ce4a918c263ad47178eb70006026a547c44707452a2e28c850d079529ae5358bd0890b149c7094481890a143424045a181a61682544ca891a3603446244a8981a6033461d4a87854a0c4a542c11d1de92a0e5418b8916e2033c5c34a8395062dd40688ba89507034c0668b729503047c22c45a1808216840444a7f89660c7253ec4b1063129ee220845094f3075c14f4a778a7e090c7224a7589721582539c3b319fd17fe15085fe94e335140a78d768b0316040fb4a6f827204f45f14a6d829633d2238c4711b3636542358d9c88e311c46f9846d1be911c623784711c0129ae09c8be494d3103c05f80da94cf05145dd4a65975a05145d74a63829605746934a61832a077252fc40f0ac129766688b8f029632f252dc143027a355252cc4b9062d295e07c83bd0149295615082e10595294e69681431a55027e076807f013d294606480dc949f109c2f2444d8bca13541d28681089a152a526c7370e0602143d94a4b996a32e41d98c829493155c2b0457f8a8a147a181c57f0605291e156839b0c5a18c422f84d508ae13f40fd4a45855a2256221845089ef13dc27c8894944f0aac24d845082d313640b44a258abe398a511c4470631283e2438650934315141e2499f89821114254499d8976012c0d549999ba22fc41728dd4931b2f2c6bf82e51b0125ae22184530ceb19d43294967823611624b1c53b1c8921761f1885c92c30abc1d3c3a712bf13141c94959898a0e9a4abc4b10ac1254e1f382d092a3114c4a7c45f0bd5252e0f481f8928b10441ee864e927332840678c18926f06140c08c66925b313c0c18d569257046c486c44308a52426145829c91f716cc0f048f98932114a47ac53d1c8123b663f8c13019e3202109c16d061a36b468482131ae522561ca889383f2224626a8630911f157c06e486988be114242dc11b0ea920ee42d883b194e034462245f98bf217ca42dc85b1a2d218e2c3868090bf149c2b0485d8a7a0a4a42dcc9501a630da41dc0cd019e308a41ac0d1189502667a98e65013120ce0ae81411b11056670c843b06d905060a08be5028e35ea0a0c15b028205645e8481f8ae215ac4ea481d903620742b6856f133d207652185751345206e2b8856b0ae6268231ec38d0c79181e20a83dd0712181a40cc44308ad17be2f782ca902f14f440ac3e31c81204e1f98312816703b403f80b287b30e441ec45a585de0e442d28f14902301e403f8c148b4b1694044480d804a2d2a166c34d08d60b32402c35f05b5200613e81f304c11ff620d87f9809603823b2c053053d1d5622084528daf11cc35ec4070c911ae620885608d37104416846898a7e3912343c5211c82142c2b0468588560c72341c50b1c8119f62a786608cef390428683a28ceb13540fb4673885210f2338c63b08c20cb2337c40b07160dca336c6290c96114427d83928cd70e2c14a46698246082a111c5450445198e1c483088cbb146432cc3a30cab008418c464f87120dca326c4270bb1191e7248efe8c8b130c2564643881e18f605f836c8c6b0adc71e4633806a00e430283810c5f18e431583948c470e2c19146218122082a06ac08501a9186626981908c2f075c14e461188c218ea307c1eb04b1182e01c80370c13110c257460781220dca302c38107f50be617c82d48c073afc3074113804a018c3018113151a1642301c0d3007d180620a80e08bff0b9416685ef809e3c522f1c4ef09b70d5c26d45e181f203021fec3fd018517760f880c08baf03e405145d3871a102421483228ba30f0c2ce45cf860200c22e4c4490a3d171e20c85608b8b0d4c16b45c383de08122ddcf150b733c2402045b58202028a2d9c4f10ac116c613f805c80a7040c02945af8206389a2d6c2a1059516ae07f8ed08b4f04240208ebf0b7d16862a685948b3f033c084459d86be0b522cdc1030869) (ReplayFast.packedGroup 6 0x273e59981f68cc3047c55d88188ac70d6c4e741658c72198425784a902ca158c50582668ceb19d4229444d8a5e11324d1c23713452d6605f8e3495db0abc56c89c7159919e61ca83930106113c5768ad08b2314042c8444d83d208bc1d283a7089a19e40fb844f0a9516060f4822f0b012bee2598afa96ab07a44398b5513c52d5e08f8b4e9667253c40c4987938e20624afc979130e2ccc157837f12be2b624acc95907312d561c38539023e16025a9c3a50c9224325a8c2ad074d15960f485390ac92d3e08e884c969b106c5a24b4b823e0aac40c4b49855a277a5a3c53f0482391258dc23716352d1625985929687110c2554b4189a6194a59ec33701b92cee4a7890c9673047c4b54b37888a14dc2608b35825a11ca194c30d065123e608f8aee8c130c341578acd11f218b405584650c12099a599c11b10c92cc61578acd165f271c22c435b86b60c7a596c08d024e082a595c92111022bf60f48afc965315b443f4afd82322bf2593c17704320982592c2a91c712c8e2238314964312c45474b1f89620c5a58bc3811c19242e0f4852f042908ce485872b0e5a08cc39f4b138f3615ac3cc490b96262c5c4854b1d8a5214bc295893a916f08f445b4b1b845a1d1258cc05903c1273e719831f139e0f3258bc23904561d62485c22d12152c563e2830d0f3d2c4e11782390e890d0677b83408527091c14949578a46255a588c11903ed120e1c483df05a10d86241847f06c20b52132c10304c92c3e29184b715f519d627c8674961b253c3aa4b0982ee09822f4c5e90a9e07f45848456961738442a54b09854e020c14a4b0788be172a44ac95f112929161568a4512bf257c3284b05855e2a5257fc5111c89269e15782ad134d2bf611681f695f7155c709466d855e19b257cc0a3079918260b286089127224c1cd4a95810a2a5440c4af7893e35a257ac17710012bce0f4853707492bbe0f481f695db00ec0c94aeb83d208ac08f81f6941f0cb4507845695d30fb47204ae78bd207dc572c2291c892b8e117867515b12b860f4822f03ed2b7e08d8ad895bb00f419641dd80ee077256dc56b11a52b2e0f9827d04c52aee4a781fc904315cc4104a958ca2194c26a84c5152a07f255ac1a9155300640d54a9589fe0e62531c36f0d45296e08e875494a70abc71b435986b20c72505c0ab07f118ce04286329413016c1444991941215bc2b589909413264c2b98a2c940f28242b6856b140d2826504857114151b1e529856f0d8d294e4c285731415273e02d80a29337266c2b78ea6916b23ac2b788b49393104c2c949c7898a19424c1c0f9018507e633d85e70c5207e427f8394930301dc0f249538a7611f249bc4c3099a2722496c0850e1923e61c086051c860e4a410c56b104123a604286f6919f140c2b0485b90b626142b6898090b715bc2ba8a089067234c2b688ce8dcb0ab471c46df938e273a36ec22b12951b6609283108daf1b5c2b6856b14791b5e77c8a408da315ac2b888e88d8b1b142b6857111d51b3e3bc82c90efd1b2e556839a8d93125c52246c78ad6260a362c8e90ad6239a35fc56b0e811aae294852f11551a9e20a8a508d4b00ac419448989121b5a34fc06315691a5e5318a528c7b24dc496462580ce042230cc07b1575177e0a38a5a8acf2aa454a455d8822254a274c0fd159512b6207863c87fb15542ab80c686fb07c4130436381fa0ff20cec4e90d3e00d401c8033006e12b42ef819d0d4a31e46308c3d06c60df435386250bfa183c35f825f18e6159c376437d806600dc01c8c610c3212e40cd86df18a6182c3328487065a113c63d4363833a1a940198039096a12c434f83630252314a1b1c4b1096a1a5a0cec69f09d212b435280710bbe067430c83250abe00d401c801b009a005c2ae86a70c4a17f431d860f0d7e0d8c36c83fb0c0a0df414a86d08abb12c400c8039006e05dc34b8d4e86c702fc1b1419d8c32157c2ae8559007200cc01b84b9096a15ec0ce86df1a9e182c3328487065a113c6d946a58d3e186419286a386a20c7234bc11d02321a8a2efc619007200cc01b86e50d4a12c436e811f0bbe0642307c035006e183a256c6970d3e13a420e86190d5612b425886c50d8e04a401c8037006631846a78db3001e055c5ec46c78d3e1864274841d0d5605da362c69f0c320c94359c35b063912b630c841d0d560c9435384ad09791896019803700da04640c844ad807200cc01b86b30dd61b1430e8625084e134c25684af032212fc21f8445022e1a5429d8e41062a11f417cc35f07720be2362c03900660caa359c56b0dd91aae2af8035007200cc25c84b50dbe182c332848709960cb41fc82a7055e0aac36c86d10d8a0e2c4a946a58dca12d435244e98d3e13a42b686e88d43047c0c844e98c3213a401c80370d42182c32286ab09721b8a350c61909d219842a7856d0d5612e437184430d5913a601c8033006e13a425686a10cc913a601980370d6613a40c746b3807200cc2efc5df0d43121c1954619807200dc30c84b9096212dc36486cb0d421acc32286ce8d6700cc01b86b18cce134c35946198c3200cc01b86c7097612cc35186df0dba1ac4359c1cd031d1ac601c80370bb2109c32286e28c3300cc01b86b10d66216c25986e50d4e182c08f86190ccd216e3598033006e1a8408f86c90322193430546b3896a)) (q (ReplayFast.packedGroup 6 0x2ef46a181431aa90e9e02a81f10122082c20a801901c101561d380550ad61fb21d3c0550ad61a141d381e70a1207c40f98afb121e20cc2268859126622ac3648918889b213c1c0844d0ac90e9e34280550ad60e9c57a881b16b220cc42889330c120dbc48c4851909e18241c0844d06de231a427c88911be047c11781e9139e0ab41ba89bc9067234c48f887f045e07a459c849b13f9206e2938afb0f7a2d645c787d68d8f19ec2a5468580aa19e62b886278ad61fc22b2c381088622ac33c88c6874f01542a4899b074e07cc0f8850903ce015422186270ae6206c57d85650d0a1b1c1c0844d109e23fc364c11f15d91b1e432890512f2047c57146859166227c45883810cf314bc4b045658a122bec2b243a780aa15244cd80550ae60e9c02a862716b20dbc2a4856b132218244bd462780aa1524363444d88861132256c1e916710e9e40d8054852719e406e405580aa079c28481f103e60a4c2568afb0c4e243c34287eb08861b241c08375102a21241d3811f113a14d442b4815855e2142364c88713ca24c408f82af045a273a342c8c511ca22a446e88eb055e110c1c08535074d189e20a887d14062774468811f0886243c4fd830d06ea26c41558661141e020c50544ad80aa0a4c28484150aae22540f88627140e1b5c25688668cf3105431cc33f0ac1189e0f9850903ce147420a85570ac2281c43d86d708861fcc4928a2913ea0e94313839501060cfc5684293852610542ab8593097a142431c8e6304ba190e2d9829c8c7307cc0f88511048e39122edc5111c81159628e8415017e190c1fbc68506910a4e149851110290a4e2848afb05262dbc1b580ab017e1edc3e8838116ea2db2149c50915f607cc0f881e705262dbc1b5825d017e0a6c14e8229038a0fdc2b286390702176c392838116ca15b443645db8a22079c08f8ae703ee176c2f585ed08be131433c890c8c73047422181f7139e17ac156845f0d5a26e22b2c6c907021cf45b2856d11810fde41983f7023e1ee40fb849916750a4e2848afb03e607c428881e70aca220444c8381052621c4451863916ce15bc44d48a38702047c42482ad16ce27542b7897085270fb4149489991320dac45189930c71228e08f88a3055a206432984d50e9e2bac3bd48a3937a15bc4b7489986d61b22440c4150aae164c28e887b817e2cf41a448718702110c43888d7117a229c29c8b5090e315d45b288ae8d93110c46a88db114622ec1bf85391cea1b2242dc387074915962848afb10b5015602a88170fd6220402a887b102e159444c860910e226a4156811b1091226602a8817095a1f522b2c05510f6205c256888106ea159451486090ada27ba44ac4bd0ac1220602a88170f7512b621484ac90f7015440b87eb10f62d64440836f10cf0dac433838110ea0ab45b288491132047c473488186de281a43dc4150aae217c19f80dd10ef02ec599487593ae15b44e94867945228b2430c9d70ade25ca424c987159918e6432886710c20e045b243f7965221ea02acb4500aa0fdc5ac87eb0f561824157888715be284a2b2ca2d0c1227c21fbcb450f76015620a85570b2612f402a8af51c6a02ac05f895f02520dd416088770aca0e0431c89a70fda2b34313863707ee107c3e2463986ea110c30486390f3e0e0420f8b608c73231c48c822d16a915963db856513b221d4464891b12fa26b22b2c387112a107c1c3888107ee18e42a785651032046c424489590fe26cc469891f093e14e45a94881870e220420f83f70c72159446182ab117122064d982ab13bd21de43b89a5110223644db811d15ed220644a888113c2235408f8ad9129e2caa44ac9a506fe0e4c44a862d08be206408e849f117521de4ed89f910ee232c48e89af12fb047c0f4822d16b9257e02a84150aae164c25e8521048a16cc14f405592be38d405f80ab082a155c2c984bd06ea01543db89a7159a189c31b897d143a15bc4c4497d870e3c6c1fb49778a7e2ba24afce35017e02ac20a85570b2612f44f1895f06ea25fc4be86090ade25da4bec56f12f925fe20f838712fe18245b0497f8ade1dda4afc97f0ade257a4bfc56f12fd278e71a80bf13ce28544fb860913c5285671a80ab082a155c2c984bd070e28545c7c6090f59285643f89df0236383431c854f10320aac4fec3751365279e4f38a15111227f41578adf86fe0e4c316845f15bd2d165a28b8986de2da2132c0bb04c92da63f98b418ada1fba514c56d1451064e5a08192924b14cc29a892496c714ec5744b458aae10545a28b6306d62dbc0558b6916da1edc1c08b758f2a0ab41c986270c6e0fdc20f856d14352db61b58a05112e28fc4e88381055a125c1c9862d08be259a5b4cb63082a0dac2ab8b4516da15b45b447e389161f8a5b9c36508692dbe20a8e6296d31ee41c08b690f2d2db620a836b0aae2d143de838116da2d943cd4b538886047c0f48b5296db27545b4c2ad093e22525b3c5750ada25d45b2c2ad092e22525b1c557082a2d145ac87d3169715b43eb498f931e264e2b785751455263e4c989138ada263a487c415017e398a428c2ad13511596221854f0aca21444898b4b121d2d6e1568b5a96c30fdc31c862b159a0ab43c44b5f83d22d7615589ce96b7127c4b349a5855e0ab44d249f587020e1c4fa4b3386e20d9402e4abb89fe2c42505c03b01c1) (ReplayFast.packedGroup 6 0x14944cd843d07ba0e741cf8599134e0a744c4805b06a20c8c06149a9972633741758cde934f033c06989a5970e268e64c82eb193d266e292841110d60b7c00a80cb019e26441aa89890539264e5cf8cfb05d233e24c8c3fd01bd26262b0833b0b6601dc1bd49878ad61e6a4bec2451c4121ae00f886a91db0bdc2cc486b81a60054208852501ee15844768ad707ce0cec435897d096a207a4bfc05700b60dea4bec789007a1c52476c063002a251406980cf019600ec1468411073a10f41b18b871e2a163c1f28a9d021a23b407180a490d7251406980cf0196104443583e91c9610f41b980a906c6166464c8c7f19360ecc3c6486b90ea12d4259886b007a26a24bdc03d0e4d09560f6825481530404054497380f225ca4bcc70b0ae21c224b9c0e701a6073e0e7810c8b9f01d42e74971825225be0f7823f12c30074103495f82ae2e320d4c4b50351251e215835106452506042894a8ceb13d433a493d95fe08121b6c51907ee0db21e4c51d0a220f22320c421016a3a1c3204933847e170a498c3f31a41237603d80cd00ce02d446e8f14924b03d41d8889c923b0d2c52a491b82063a52152c345054a0b2a48bc07b01ca02d22ddc2ef064e16ea312c0eb0c4918563148614921f184c717809a820f019c0838ee51e2924160f583a4920307b4135821489e712d40eb84f2891314c424448ff9c66002a479c025152123be073889c83ab075402e48eb87ce10f2473c05b09b923962b38a9691bf37f46f782eb18112376743858a91b70e041cc48d984da1d0a46bc38b01912356190800a91a335b4605813d1b31232e0be81ac919308d43a2418b82da062a462cd6518e206146d544ab82da216c52784aa839f395c04440ef82ea073c07748c389aa1a042a5463d8c7a368462f81871a9922f645e8da318d206146ad48bd917a06040c38c62917b31540c18d50917705d4005858302dd15fe1c6857e9173158472980dc916f03e405248b589620e8a43bc8770962105445a41cf9cd6073c0c18172916b148c2b0851311460c44459c01d01c122c62b5889e8cab146c32a48af83e2081a454c0fb0191228e00f80e0913f08ec3a040038006141244ec079013522660eb81ae912f363c5fe81431b75225600d83169113144c1d1488783ae3a7a2c1c1790b05220e739800a91033d3c005487d81fe029243dcda717aa0b946d44877803612c429180190622144c56042d786be0b5a05ec0bd06d921ce2ab8ac090e309b447745df89262732226c5df089921b608c816090b7046477a483380b60b5a321c38d0c8508e611c856b1065177e42d85de90cf342c1da8dbe90cb083410581ef0495216e0a781391795215e5f78db90286362211cc7870472268c4754239847222da428c26d04de23ca427c26b0ee1177e6ba85df17bd17be01485ee90671cfc11b878490371e1411887588f07251c1398900828305040af815b02922f22364c4150b2516062c08d7502962f7a321c40f064516060a2815d1795099602a8415079e099421e45298f7a15b43dc426584ca2cca256c1e10539126e2b687f28907120c2ba856f0fe1120e3c1856d0f0d02be05787ba874f1c641eb871485270f5c3d741f38a8211fa0b2c7970ada1e6a057c79907a21f22047c17706f90156057808f00aa0e9c292841502ca155c2b084bd05262bd40f94293882a0f7436441f385261afc24183e7047615ac0f989ed127a225c4e882ab03d2047c24d83cb954e07da0f9c44303e624644938529122107ce221852f03d20f2c44481f31106216c32443cb83d214bc221811f1672160424d89b5070e26f2149c557082a14942b080bf144902be02a8525011e2bec057827d053a0dc40f040af882a01542ab85250ac20f2c14983dd15f605941d380af095917d62b5875a815f152436b84430ad602bc2fa86430ae224fa321c11f0a5e16042b88387143d12b657d86d087970e2c43d41658aae105402a8525011e15841e584ad097a059413e864282cb023c2ab841500aa14942b083cb095a12f436483e707d216d40b281e70fd61e64419872682cb2d640b245b5845a1d620b2c7eb0886206c2da87990e4e047c41981e9122e0c3415584570a9e0592419c11f139e0aac3d545b5913a25044eb85b513e1206e4f28887126226ec2dac11f16bd12b62568877159512b614983e90fd60fa42928afb095a2d041168940895b0fa41f3852515f621d45a0889d1486250424b84ac8797155c20a80550a4a15841d383cb097a16d420a86c9887a0da41bc826500b916d602a83a707d21cfa1e5c3cb0527155c20a85250ac210f419d826505a20e2c1c482928797149457d83e90d890f161e585b50789023e04786858ad615cc3c345298a5a126c5858a26846714a4297893e83e721cc513886c811f015420a81f3046614740478372846701541198609811e2512119c23316b207cc241c415087a09941b48434846708cc40e429396e61592119c4150aae164c25e805504660cec241423380aa10542ab859303e612f429282930aca02fc05d8b7283e71a1411981f3017614220f9c1f31c6908ce20a805507d20e9c11986090a3a079c40d8295054e22d408e89cf1335182640d86090d922c2240dc08f00a91b2605d82888d0b01541f4881c852710542ab82928c13105406d4565882a10f2284c3691e5d12a622184a8889b))))) (q (q (q (ReplayFast.packedGroup 6 0x74726493b82ba053c6b646198c3225a4135893a91ef1864137826d11ed213e46c884f0f0d236646c875a936b26d43de49bb8e321bc4042870e817b103c05e42cd85420b3204ec0e70766027242bc80d11e6002600482ca8b0316046b28d89027a2fba2c0c581029604fc5de45819a86055c5e5415382a635240af8bb882a7054c0aa8bd084cf099c07d8260821f043c2c08b7b028a2de22c0c14b02ba3162087cc6b021e2e0a0a0c1410b02215a46cc8d90e891a5e34b8a65176d26d649687408cab1954094462f8b9e214a1fac13f02962f1a1c0c3810c5e0fd24d4ca5d13522e740a18cc4935326ec0a28b8c90a7214c4ee89b51351278637b898b8ade1c32438c26f10e1261648f895b04d626124aec95d124e09ac4c549dd90a605440ab813f1791276e3cd89d98ade1dca4ebc073006120d632c82c0871f20d41c749bb8296057465e49b98976384a49cc939192126de6208d1301a232824dac14b02ba055c6a049b184a609a414d485b90b602c40c549af81a2310a185ca89061526b620483489353299c5dc49a78a2208124d2c4b706311b6625c82bf0db1268e2b588c0933715bc3f949978e561d2c04286f2813701e407a809a8cb713f40fb45878b0e196a027c04f0549264e39e856d0e8125ce75f8abc929b1cfc08f87de920f150c113490183d605b412c486d8a6e2cd22e6c5cd10d9171e29285c6914b047411681e912d50ee61dc8e2a90d712e40918a8e90cb12e41d14863825a07b410a485390a629ac5e2485390a6050c09e8d5c90a735240a78d7a908f21941264839804600940148ba6906f14942aa840b0ac120c62048415018520a64a2841107ba209e00f82d0904b09cc0f682529047106414a480381a60334619463f8ad61e1a30cc997129a09cc48345bd876623ba2a6c537025a2402296c35305b5105e20b830e8a0b0aac228442387d23902210c42101a2033462344219872034c68c430b8616309a163c2c718350e3e6148c9b019e32b2185ccab019e3262163cc93019e328a0e3ccaf185a033c64f4167838e059a13ac0d301a2347a02fc11500bd073e0e788a50232214a0e7c11d0236211a0e3c493093a1284517416782ce28d42488a3082cf123424c8a3882b3127c51a410f82863172085c203053d041e2b88802811715ac3f0408980fe026a040c0fd1c1501f619886a2801b007c0318015010200ec300800d071e0a344b981070216251437f810f0e1617042df854d1d7e022430c808b007e01f40ac83e701661be20acc411087a26b441b8b9e821725141468411071e0fa4725843d135a02a45cf80e500f6073a083c38f051a018c0068973002a00ec30089450102104437f810f0b8216fc771854d1d7e3c540448619011600fc16f807d01661c2c1f48e4b087a26b42cc80a9132502ce1ea852d094a08ec2a58e4f1621003600a803b0c022514040800d0166041c08580e501d6218c45b8c9c8217018c00a80810076180400680b30822041c21e83e707d220a44a288230b320e741468167004603dc0198525021616fc2de8ebf008200fc2b8882706d209d445b8a7102b220941638ceb13120c1c66781c70a090b1e20f882a84eb03dc6468c890696262428281c71909041e1468167087220dc4d68c7f01ca041a0b3c0e7020d02ce4a280b3087220dc1638b9505ee1be2059c945082210f45cd83e7073a16644118b95076a2e1445b8b8714e205644cd8824801b018c00a803b0c022514040828d001a22dc4d683e9087202cc431810b02ce16f45c28b9b0c7e0d2c1da84250ad620c20b3c0b30dfe0bac45b82df0b3202de4d78c8e816722dc16f859919121bfc38584a5135d00364a282df0b32018c00a803b0c020204019828d08221084072810b0b8216fc2de8e871d7e18fc05b8b95008200fc006843d14e233941f48e1919c60d1c211400d82fe0c9401180e508720d5441b866f19120c6c059807f19c61c04127830b060e0034282816702f6331a05bc0b70102104401d860104ea10f41f4870b0ad61c3213ac94508720d54081866f086902de1468063010200544a2842101ca042c2df8e87016e09d2163cb99170a0ecc37f4275956201fc05a83f11c3221ac21c8aab152502de014828d00c6020400a89450842039408585bf1d0e16f416f859900761804019883714e238644d4886b105e02dc163850504ea20e2435c86b05d62e6c4cdc3f3172d21ae67a83f319d920de4a281010149108e1f988370ad6108a210c2df0b322692040c0cb019e034c43582df003e25142cc8421010226b464d82e919310206210886b05be007c4a28599002a266c06780d3082214941e783e90872268c06988b70102218e07580e71919020645b82df0b32032c067899101a602044318c8d06963222431c2df068626242cc80d310c61f242528cf50696339a431c2c7135e05746654081916e0b7c2cc808110c626bc175815d134e0a5c66549af99ea0ed46734081916e0b7c2cc8269051a0204431caaf191102060118063006604343e485c10b7a3aa4282809b013a129409580810a5e08d42a588630429108643582df003e25142cc8063002a266c06580cf01a60a345ca8b87116e03ec5c280e7135a10e45cd834b076a04342de863f08420fc406149ad882210f41b18372934f2e5466b815f19cd266e00a80cb019e264443582df0822) (q (ReplayFast.packedGroup 6 0x208a586c419061e006c070483384920a7a051c83301452c2e07d897f067e223a57fc0fb01b52bde0968cc495d72bac37c49d380de013232fc11b0b96072c32984d113a5195e32f865695db2a7c02a4aeb810a1cba571c2af0f112b7e25d885e84cb28e413246c783760a7a254c4bf095119b633686c695b312ec2c94857921a215c3294ad7896e2b46209885e959b12cc2c24a9183d207ea411ca910415188604886210a3a208a55fc0910c4214741b94ab18966217a555caab04152abe1f68e4a90d30ab4220886894f7123453d4aab8a3a2b5a335c40b0cd52a7609e8d02952f108c1f4850f15ad2a4e34b80d3021d2a4628e82949517024431a4a89896a217a518c14f179d272e1c580c29387270c518849f1395270e24a848d13852a1e28d85111c0d274e2468e02936f390428683148c6b106418743eb8a1a143c1f58634927326dc49c49c19a72348c0668ce0936f26dc06980cd1861215e269818a82b3056424e8abf094a27020acc85702b2274a42bc499157d044e63a8d390226343a04cc03d0005001642b800501312a161f38a7588220c3a159c391056519ce204867294d70f543e34a639c4a07ca12ec0fb04ba03022c2c5250b09188e531862294cf37ac6d784a71bc90b5e16b8e2494cb03ac07a8cfc94bb046c5a74a55915e39341424a538e12021439e4a2781fe0a6c73f461581b2038420788a88983289c26041938396046c0c945f98a22146c23f454d823a15342468b0c85eb0f4471c861505e9141624584410a09153611b8a8484ab09542fc854c92ab21c44aa4a4f888a21b2415c82d07ae20aa16bc2d715150e261c4869a878f0e241e3869a8c8f09a43234a438f761c2c042873e84ab09ac12a48d983d62362520c13310a5251e4a3877c912322440fe4947846e1cda1a4c9f906910ede1c3841f076d03b607280ec886714c421948dd81ca23722a6c2310a992476204894684cb112c1324055889601522c1c1430b05245e1a28a868a07104c28140ef9caa03ba485c0611e2906a60eb81a891e70ebc48e48bb819a245a44cc4b51131188e205862290530e24414488781f20322352c4b5110d15f603c857c8b3f07d45ab4583838a1a922bfc55711750a4e2aa857e845f155c2c140af852602ba097c22f121503b6031859e811303b4044412b876a04ac096812e825704ac479409786a2025a327c0fb00b90b3617182cc87bf0f7c3274a3d896a171a431c53710c528ee121829a90d321a437247658eca0a6a51cc4bb149128de220886c946b0abc4348a52945f149435c486990d218b2516c495025a365a1cdc085073528a6229894f1415289e5138a39099a28f2513c4c3098e28da260ca3b148613045204433888a133423940bd886602f250ac37507dd0a4e50a83d5052528563c583d30f191fee01b87fa9427124459b4a0b83d607f249ec2451279196e1f48e2088a31104228464f8712209c3274147823e192c2f3865b08a504ee0a3813a940708c439649fd8ee615d43cb49fb81ce0422276c4ed0ac10f2e0f583ca93f3030406380fd064527de3a382310ee527d638287b5010a1ce24f8c0850d9504be1a583b5025d25d6135827312e9240e17786258c4a3b9479b45a580f61692409c3471025161e431858710d9160625a883682a7214448141478b0205240a9413b8b02054c0a3813b178927be21680bc8a07140c2858e2288ab047422a81fe8327064c22949e58966383a1fac3f51b3e35bc09e8c1087eb0fd45e981571a95278e18a851b04151146157845092df25bc49949dd811a082a22ac94f08a9236608e896a82ab05546358c57030231921c0c0850701213e2918a74904b075c14c4189896a12ec1bd40b1831202c40fb42b5856a105a188c4b9062120460b688248bdf05b46da41878aae171a0c1c8d9109e09bc139875c82ab05546d281851ab905560c381831aa5027e19986a2800705545b88003013d11ee0f8820a800701dc616800302aa05745b84003983e000c61642cf86f60b3c711409786620dea001c003012e11ec1a98c2708d606ec617409782aa2dc40018157183201741a18097004230941a985ff184d055603a8155185e000c768415582aa278c60d41558266004c25f8ef3090230b460c815513c911ee0018e5c859f104c1bd41bb80ee3b4204fc9ef183d027623b847b0a3d026647982ca80ff01d401840038006306c03f89e316e101fe03f8c2c812f019c60b407f8006052c60d40038262000c03f809f182501fe0988003012e30b404e8c1f02a22772001cc2d16e2057c6108131043a08646098003182d00be208829480072dc40338c2301c6000c6178157183204c4017820f184e06ec61580fd102227d2001cb7100ce01fc60a80fd18560d3c16780e30046055c60c8131041e00846128f530132000c2c441bb80ce038c02b82eb076a0d2c2f781c3036a06ec6178c1f183a13bc0ca81e080ff01fc5b889f101c62dc4098820f13eb02640108c24859f2dc40de81c3036e30746118c1f059e27c60ab8c18859f04c41418f2082ab04c404f809d8266304c00a8c2508d2305c0398c2d041e173c61482ed00620bf461383b3013a38c4167409f985a0874610801302aa3062013c0271cda027a4f7c15d1859279e30084e893cb054460f435d86ba0c724f1cc2d027e27760098c188c8f191c77d4969840a) (ReplayFast.packedGroup 6 0x2c4c472859d0ac906a620a8107820e06a42088bd08353124c01084930bba06a411f81070a4e19ac1cf820b0822145c47685b3150e2f7a352c13110a519ae08380931555124e2ee81a9048a08fc083882304060804335841117b20a541878b111c1214543528acd12ae217c190817b1626124c275843917a61e9c5bd4823820e20940498822917b0da41bc85b316d9209620881068dbf006472a46a59c6a023c4e542c7927204f416345dd8cf22ee20d4cbc914de00840d481310bba041c20885270d4a1a6c28a85b302811a962ee81a90a4e04c42f741a98042041c0f785dd082206a44ab8ab30a1604cc4a141a9835225c22f7ca9b053d17760d48ad288db1f243ea841f0fe506a62368933040a09e40d485170eca2f5c14d446d820e11b409185270cb6124c06286b903420a7a237c9370dbd11b614f8123020e149c0eb81a112c6056406286b888d711ac236846f1ba911ae6c0846b1b15096e1c788df0dfe1c0420f870c83b704b41634107820e17bc12d800f11322f240088031048a082c23d805703b60fbc05785dd02f60e3c45e86f084b717bc49981070262096c0f8827908f61a9441288528d4b005c44c425b820e17bc49e83ef015e1a945ee8bc3053a05ec12d85ef127a0fbc5fcc0af17f52f0e2f7893d1786041a5eec5ef020e12c418b88b50a36007c1054bc3815e0fbc589821f0a4e16cc5fc8bdc91a3234424f84a50fbd29be4998a31826204ea412c2971611097612e8a6f1786050c6ad425d9af228c46a3425b803622f400f820b04ba0e3c37841a98352209412d82048bdf004c2f745f58bea1d622f7c5ef048a02bc1f7802117f72f7458942138e0e1bcc37a86f10df6084c38045ef803a041c53c829b115e081c00c825b04ba144472283ef015e0e3c38587070dea1bc425285ee95370dbc2788ac50aaa385c54d4bf986720b023edc13111a11e9e3e28f1b0fa10c463db87db0fa22cc43d341078622003c5dc8549015e0fbc0088013006211ec02b807302fa03041c781a7117a041a188cbf91772152405784a107de087c5fd893317fa2b5c00f820b08f6146c1888bf097fb2c8c09a88d097f32ee42a483ef015e087c5fc82c106762b425fdc02117f32ee42a483ef015e207c5eec59911c90c4618884b917b9226e2b8856b11352fc659e897f12112f7600d88ca912f0e3c44b86f90dfa0aa437d4bd792fe0a2a599cac5166612f25e9cbdd14ce0b945e94ad3967a0a7a253cbdb181a129c602493795a624da0c2cbd7030a2efa086c06702192fbe00f802104192f766038bdd094e3042551c567154526264c48be386aa10f25efc1370c5d2f6610182950a1e146416c836182620d825eace011b6e129c6fc4bd39bee37b42538db097a30044009801510450036638800d1a692f26008801304192eee28e830892e325c44994225848a07bc29f8281026608925dccb9309362e4c3f74baf8ada1f825d6c56d0f9527562b687bc926f24dc4ea4b5188862d42597c2ad165e1b9236fc6df13a12ea614f829b16820a2a5cfc2a905e92e4e1228b8f9c8a14444b04a71848a258a52fc55514bd0a3e147818a89f713ec1cc486d888a13344364a21825a288252fc4b90a46297a1fbc38b07ee29c2577c11d15dd2cb60fb84f90a9523a6474877694a7294c3dc4abf89720e8c28d8b2c9387149c56045bb80c216ea16bc44705ad209e286882684cb106c13244938926270a1e3c3dd078d0ede29983b68833106455f48a38ab6228a12dc25b02f92e362ad8b87801e0044070412b869604aa2c3c5370b0d25a60f789688c8303c43204b85896e0e8a024c049003e0d025bdcde91be60b946074b759bba2fe41728dda817b174c1ac80bc96570ab4155879c8abb0ae42ae4af987ae1ef2554c3d50f9529f6124854e935f02445ab8a84817b10a405e431d8716247418e8b2a91ef07a45b747fb894e1fea401c4b5155206a230cc8f70c310b1e1638803135e345215dc51b057629f205ec0bd071a2be25b9c51d07892dc611a875a92c32584102483d8ad620f25b7c08511252db62d8829c96cf155c5174b658832049c55f4585897616125b0c56b127d2d7e077829c96bb239c1454b59812a000a5abc01b0c012d562f285f11c752d4e1248a78811f09fc047434988120d221cec52308b60e725a7c01911652d1622383608c4f0aec18a44a1894a12843134b438ba6247418e42d1862a0c5c28c82d09683015c0f04b3d80ee07824c3c23b0e7912961ba8987094a2cee559802116412ce62588a7d00420e8a1cec39d0a3d2cde15f83168bbf004c00a8316894b15ac25285de95db155c5764b358e061e8c01e871e893b10242b040bd871a02f2249c49d094a124a595c38b08160d22112c0a50449261e2b5898695bf08ec39b4987893a1f824c1ca9b01dd0a0e141805c92eb023407048278a3211dc1e64373904e0dca4a1c221128608924aac27d0535250e14080a491fb0a0402e489186fe0214448839485a3157c1684861930e218243ac41110e90e261ee838890eb0f7421e4871882a0a6c14580fb1cc51d962098ade8d43207c43a454f8eca1592135c26b11fa09ac4ba894284d7255413588711221089e4c18226895307dc2f58465095213ca257c4430bf617f42a7806d08ca115c3508327095d26fe25a8a2e8927124c4df4b298c92109c5a14b118242))) (q (q (ReplayFast.packedGroup 6 0x15c425684a10bae275c2ee8b21046617bc26a86810a9620a413545ef8e4a1cf457e87568bbb15242568137049204ea006c00d163d175e34284ad0a9220ca2b3c549100d09ae535879682a7054c13582c90c31089e11382628ac7017c40e45158ad6138657c879a847b08f43c344bd86ea19e2256c685094f15c42b583c90fe112962b58b70893b1fcc2b683750fdd124e3ea830d0f5511e611e88c88893066414e44358ffe2f3409c8be08853015c25644219652243220cce3504ce030a1eec9af00bd0f362f9864b14f50f261ba805e878b267c32b8a1287430b24516438f8a5a09d21b8c4490525099e0bb826686cb05dc130c26104ce0a2218dc7df055a1eea18ac31516e908260108208862b0c545f982eb1bb10c5617882e317e90c2e3c58ae30f21069e5d881a71a610b9e24b87e284e70b0413a415392ba054c1398851129109b64c2878304da09bc47842c78ada1ca2145c5550939078e4cd8784834f0b94699416980ae078a064c4c102d101ce15787ba80bf017c5e48013002200c411f847b00ae01cc48440bd80260044105409182fa069a02fc96f00be0a7c05e81d70a4e04c4048805f053625840f8828b144e10c42f783c8817b02f4090805f15a502f6518805f812208fc02f80bd01920dbc16382d7052e002c2aa8e330ab6142c28a84391ce20f342eb80dc85af05ac1678557053a05d45ae8576859f039407380df1d4a0532163c55b087a0dc41b282bd886201720d4c1590189032605e85550a16155c28a805f048a08fc04885630016396c765860706f6155428a850b0ac6002c14b817502d6155c7658e5b10ee2c4c16081b90192142c28a843904a203ac2bb84e10b5603141e6814508f205c2064c16b0ab6087c21e82e10b5e07242bb83c301ce053205ec05f017a106c5588765167a024402f80bd15a20a7420d8ab116162b5c3b285271666106c21e833f06e20d94214888f0b62032205ec0bd00be149c56082bd035218040d18b3c857b10542d9420d887a01dc2d9835506f502f602f823f012206a420a829d01b62bfc2ce847b0416144405e80c88353023402f408f8192036202fc245047e0244047829700be145428585550016158c00585551c662c4c1988087839206e417180c480bf017c3b28086830b1f7415687b881470dbc0f04087811e01dc29388fb0826017e02f80a3003e021c071c6690246146c43240a380be021c0918a5880bf024402f80a307ba0b02051c08f00ee017c1228527010e075c167815906a20d4c1ab8ac503322c4c5e986d6810f023c02f8527167a10ec2d9405f810e017c047823f0122149c4c4855f024e0e8c54780a2810f024411f805f024e0c5459180a280bf02440c28203041a09145898185011e01dc10180910cc608fc0988019052e0914146852703ea09d41a9837b1c7e075c2d984ef01c610c420485c50636298c0bb85d700be12940438ac905e62a0a043c38f0e15017e185805f071e349469e8cf1005a01ec0434185811e091411f80910a4e0614105847b0a222dcc09881a9041b251416041a99626198c03b835306f6075c2d980b908122344063820c830b023c293818505820e844c44185811e091411f8091002e01dc163835306f60e240eb84f110be13bc2048131063605dc58988d1057a06a417982ed030a2dfa163c27516250836564810f858e2a0a02fc4a700bd023e11f808f018a05d4098814502e1023e047820d0406091411f852702622794568833f021d017e5cc8bab179e2f6c5c0805f17ed09d6472856705ce2a8a0d4c2c103521f7c3f587bb102a299a047c20d024e091414e808f041a0b5c11f820302620064087c3a712f1023e1068203012208fc14e8131022e0914293801902ee2bc45af808f021e12f4562410f96be2b142af83cf053a251421c86a309d622f42e98b13115209d4087849f166909d61888bd514ca26a4087869704ea2cd434f86fd16621c02047c29d041a006411f8131040602444a28201048a19cc1e28e35011e030a1e2c2c1162622a444b8ac915060bbc17989c0874f2a4c4d4430b959227041778a8285af0de41b488030b6205f2001c30b15060b94210800305ae033c64b42d799520b9465542bd874e1c9a106c23f0d4906a62b58af8820f04d442940a38a32143416b80a307890246048810700260044018800f08f601cc30a829c82172ebc3ee4091820e0244122810b082a2d3c106410b811a041a048c10702160fbc048860100360064310410b92fa041c2a781a90216041c1018b568353041c20c80af021624cc21a81a9057a05643ed44358216041c293849316ca02bc10f843508ba2b0221ac1070216124c55f8933035210542b28355003625fc21a80dc8927124c160410b8216041c54580af043e2a6408381a90aca0d541bd8071011a18022cec0190406180221ac565086a02fc5f8410b820e2a2c057821f0216106c242856506aa0cfc1b880dd073f03f402e410b820e2a2c05781a90aca0d541bd815900e201dc6058601021624ec6e042258a161b220d4c22503520e7c1228bee873f041c1f7809116ad06a64be8225020e06a41cf8493804210621cfc10710ee089405782c1043e2ac2112c39f0a4e06a4249824512c60a7c14d8225026e2a6a249c10707de2d3c310439f820e153c083897d073e080c31a8bf8873f041c4be8621015e) (ReplayFast.packedGroup 6 0x62c24f8375117d062e2f782390c2a08a453c85ef02b608e41148955047a17bc425811b047208a445684f90e75056e30a85ef047208f4114861914f204740ad872715ea1fac3b7816d031607ac2ec85f71361186630a85ef047208a453c85ef047208f4114811d0e4e2bd43f5876f09f313e414f4615847a17bc5b445f38ade1cb22a4c5490e75108626184208bdf14fc572459f8236047438741ab85a206aa2cdc3e91c95159e3e5879b0fe21ef41c187e68a930dfc1e88a448a5f07e45a444f9838a215a11ec23d12de22c227bc07700ba0da40f044f5859235aa1c2c16d070a2402267c9b50ada294a11dc23b0e7112be13e86ae894f1a1424bc4a7028d0ade1b5805e828f12842eb81470a4a0adc24b854904ca12ba15fc33b067a228c560422f845e05d20aac50b119d051e26782b7092e152422581470ffa0dac00881a91372092459f4147899e125c2a4814706d6055440f4147899e051c26786d0828f0afc33d81471135133e1b78496857f15ac2a5852f057e2162257c24910e1125e24b84cf0ad612ba267c4970da112f62bd88b2892f15245a9844b07af04a405942b7856e0dbc33c42bf823e19d215bc44b0d0a19e41e484a1057e0adc1eb82bf088a045c24b81e90ad625ac4f644978ad624621ebc2bf0ad6231a15fc4a10d0a15ac2b3856b07ae111415f8497095f15c42a4893f114a1b5a24bc49702510afe2228117057e247c4528a0487af15ac222854902520f5c3628445092f075c25a86df145d0f5e2a486c50d56234c336837511820f5c469423d8ad608f21ccc2af0731064608d8190888b111434242b784760ada226c4bf09e5111622280b3126622c2224c7a30f660aa43c8430b96560c2a113c11f044d111625280b28867123451b440b882223aa1fbc40b07ed0fae1168aee87ab0fac72843d38aaa0dac70b800b06ce166a095c0f502550e361c68b428727075c4014385823e12ba1c1c49710d108d62b589b4846722a406e40b3846a07d40598549046619e215fc1f5055e116432984d5057d08d625380b30a9208cc3624187830e09f422488008467075c44c8a790c2e003c1c2824882f3396414e40b38ad61eb42b582350706167c0bc8933046612841c98729028e19ec2b880b30ca613540fb81ff09f2020c2a583cf16190e4e0bc8933046a15ac11984110706167c2508729028e19ec2b883930ca2194c24384d503ee07fc27c80830a960f3c187866f054e0f4c1ba884314562b741868a3e87a725140974393894202ce486845908a60a9c27a83890a9602cc1ba87f0870715ac0bc89330e8108ce3d687410b3e128439481470cf608cc32984d503ee13e42a584bd09c10afe4da81fe8467259c495823282f312840bc426b929e2a0211ac56b001a1f82119c2af1409089e01e8c5683f30abc15589b2835b2ef41728d6282f312b4006856b0a9209243f08a5d1ac905561eb8a06816715ac50e83d513a1003634284bd001a02cc414856b025f2aa43cd40b38a2a0036006826b02aa003443b8b3c801b00340598179088e1b62059c179025e003459084ad15ea02cc15f838882f31284256800d164222c4119400d82f2003425c8b36801b19e40aa8179035a12b44e984a10ad6227c00641ad852e0e0a0bcc12f0a4605e425c8895035a04cc432817d0a36143413e828b044d05e60aa8b3d163e07e411a8155072605e425689d309421524362889b0476231211ac01f0726055400a823483f312b400f839302aa12842a48229002a07e411ac9d30a4612c414580c7026608d21c9caf5025d02ce2a4856b0ae21b1444d86a1143e25b40f580b282ab05545908678870712c4517883711a90b4613e817c82ab04bc1688383097205ec2588155001e0a7414f83858432214a0aac4a102a90b46168831682ab055444d438384fa0a72168c015148108d62b5810f0e1908ce2a481f98ae21b145038a5303f104be256812f046617ca097c12f046615c45b0412f825e08d4135c4b90a462b042898864846b04bc342823304d612b42508549113608d4168426b846612b43684235879e29f2119c12f0962148c5608513116904be119812f095a09aa119c235025f08cc09783830ad6247a1c1c6850cf20e1444c800f03ae2c8409a84ad07050e161198679164204d409783850ad602e44ef882d10fe17bc5004385895a08cc0978ada87071524226412f87060f5c09786790ad60dd448843838cf22c8409a8685095a15241e98383025e19e459084a1070a0a9c58f41f989ee07e42a54385870a19ec2a584f90a562dbc40743858bce18a41cd839315761fda1c1c12f095a15ac455412f825e19e41c284ad16422024096852f09421cec1c1854b0cfe118c219880a870b12b43428679025e2c8409a8549070a0f4e0eb8899001e11321c2c549017215ac463884d11c600f4096824918b50e0e25683d706ea268a097c67904661284097856b0a5e152c33d85e712821c32097c12f06ea15ac415412f87ae2c8425089410bd617942b5846306ea27442f883d307ae07a429789cd025a11145278af308ea04bc10b84cf07060e1416580f3121d181e25c8a8e8be715c411d8235114d17be0968119007a3132226c24908990b4629788c315f90ade11a88a0846708cc15b83e705a108ce20882330bbb12e4444884e8467129411945d7846a09ae11d872a8467)) (q (ReplayFast.packedGroup 6 0xd3419282ca869b032c1ae82cb80820b2c2cb42a181960d343098597054201046c0832506bb0c9c1ac8d82869b032c165c3e513f634a2150c2a105c20b2c152834d1b06362c69489fb0b7e3afc020832506b916e648580610b71176e51285928b9b3b8c2cecf531b1116460f48b550db90ec61d683b105aa0d7c6c3458380222f2a2a0cb150f7d14fe1748517809e242a288c301095e00c227dc8dd1a4113e606783f101863482276c0d31cee23ba270c0151afd13761788d88898f0bcc6c444c18872361a12fc25f1ae112be03b8d7500ea160c5e54491848a0554722447b82fa267223cc53b0a820fba0efc33d03bd11be65d8b9d027a331219ec51309720c6419e80150662002c4c18131110a04940d844478972148c02589b90a26228c18c443588ae0e9626284fa86c310545a7889886ab04943a683a50462017c3bc4261841a0d541b041f183e2098212ecaeb0f1504e609c825c874b08b439a43a185460c9c409859100810e3e2b6873c86fb0fcc320436586ca017c397836d845a04943a34365824a27da1aac4150a421594106835512fe2dac14e85b1017e01c406e4361853a39641bd434b888602140fe85e5074a0dfc40b878c8693090405e41cd8922073409685cd15f90ce60e5811910b50ad6501872a825f04bc1c484e0851f091c29f824c828b0a3c15a8c03028a2f3215ac15d0286365a147cdbf17c2052c6bb426798020ec45d342539b260ec4683424b805200e41a28eb68427049423c881a811f004c047420b8a2e082a100c879023223320fcc21305c60bc45da41df8a46131a0b6c11f03d605b440c89cf0c92194c2fb84d3051e094a0cdc3e70569054e246844108e90026546860d076a0d2c0048ac28273054c0cd81df027210d41d98ba283bf2f041d98ba083371ffc0a7814314e5054e25783b31a022a745d240e38f9615b43e340bd80be092c05e80e30aae144c142800b1c562a844a940e382a6038c20a8b4e82a7038c02f80bd02a6023c105819b03be04c4047885283bf2adc09884dd0bf1066e10584150a4e1a9409884ed0bf1038e02f824b02a602f40cd8447152e038a0cdc53b06c1038e0ef80210b3202f402f824b0a76038c0ef820103f2149c13381310902239c144837d1612066c5624267867213e20fcce0900be07e4133836483f3149c4f2851f022e017c19c81f908120a2c1b683490182016c53f43398026017c23741f9879e1dcc2b789c513a226cc0fc88491379077e0a981df01c602f419c805f09050ce623d851d150e38ac1a480c704ce149c4f2847b00be02e414281831076278218bc53b02622d12133c43b1511077e1058153840602f4071801102a6077c35242139a6e0bac5d941df80be26020a9c527158a166427581310901038e02f824b050e02f602f80e30a2e02f42ab828500160c1406b8153000d038e071859d0a4e038c18b82d90406004c09a81df0426006421d85b304cd0c5e071802101c6004c02f838f13b5038e071805f04960ce4008801507d20c5a19cc1df01c604d420885270b66214a139c71d0e2e0c3439140e380fe017c12581df01c604d421d83390b25038e10981df01c60dbc2968272867313c442941d9896a003c01881d9035d07e64e281f91355084e02f89da83bf077c2ce805f0672023e008800f0062130423d8057081e023a0efc2130042038c109801500be007c1d082c1026a214c3b281de8743017c54b824a8427084c1d0801d05b205942938013158a10ec09a85110af606841334511802604d402f81df0032099a1d0c2130b9e0e8423d805f02ca0b64237c2850747060c18a43a180be004419cc1351302214a109c2130672004c1c784f8861324bc184433980be176c12543179776082a109c20300220b6413a813500221364091c46f07e9043e34d81078a1e108a071c1070962270c08383170246007c09380e3096204dc00a805f074611ec1b7851902f6006c03e843908760c8c05389f9050a043c109412380be092c08384b1062e19dc101812284cf0e9c1d086f2824712c42c9867702463904288813700be149c00d807d0672099c0bd8285014e0a2c06381831076084a133c267106238d22edc5db0415041e18b801f01c60c5c093805f03be005408345d9896e19da2a7c4b1158913e602f89fc862f049c4f182030022017c18b8b1f0972077c08344c7896e383a260c00f01c112be21a8d5887431c141d086fe850331bc5be82e518d908f63cd87e705921f2a0d6c1ad1ac108ee4a68726847336041a58d86845f294c4da84c713e9059e0b380c4824b08a44b4812482b7149c1454133896228ba092c281047a0494557822914f222c45b4412582b608a434484f9026608f425c8125151d04ce11e8229095e08bc42e8133047108be11e84af0972148c11485df0d1208e453c84c107de153c1148689015e0fbc11d84d9045e12846ff44c18d7208ec26c8276895f056c4a38a7709f108ee26089870476131c44f4235846a290a099c4b9024a0c5c1d181330036143425788ca89f32b7c3ef423d847a0a061148689047108f6114829b050213dc114829e845f0fbc52180af012a08ba04cc0990e4d08be26084d919e502663d580951486013404c870a82df08bc0b74207845225820c5c5d508f9056e0c5815b045200742e1418b82b607bc114820682b717bc11e861502b6) (ReplayFast.packedGroup 6 0x30e04b8d05000210740308029197e034403d8d2101f2030c44385e10c860292068c0971a0a028c6ba80231afe01846c18029197e03446c581c31afa03fc0df8d81001e316c1938d89157a180c16640d180c2360c0008347005232fc0dd80f91a4203341be40a3895e06d40db8d7d0b56362a04bc029197e23bc0208bcb01ca03c2020ce2f0b1e0144011859d1afd008e0008029197e008c0208d05012e23bc75485c1014601444fd40a3800201046828097005232fc03c80611b060d1c0758039101a019c1ae4097875a0ed404b4041808200545e580a31b11030e257805d06ae362c0e181bd04be35f2051c2f305d636146c083bd11d9025e4768d808083008c1ae86250001008e0148cbf01a6028a000c0611b0600a465f8d870982361400083451b02010404b8bcb1e6e162454680231afe0bdc2e88d05076223ba011cd87098201846c18001008236140148cbf012e2f2c79b858b07560d0c257839105460ac418388dd0045025e6c384c100c2360c00083451b020bf400a8d7f0ba202260148cbf1b0a0e440308d831a0a01e406840419b0a131c5e58015021a35fa000c4c11b0a00042638bcb09c213046c2810d000300046c58d87095e02245e580671e6e163c1f28040811300046c584c11b0a361c0308d83005232fc2578e27002603f46a18d2100f6033400a8d891afe113c151858d056610142d44023873e3482000c0891afa03a40308d830072070c0008d7f0186316c031810106ba008c04b4101805232fc0618c5b01a6018c0448d7d038603a42608d851b0e01846c1803905be04045e5802305d23adc6c0857d0ba23412080c00109c1030e000801b1afd00060448d7d038603a42608d8500c2360c01c8029197e0e4405a8bcb01860004068c0f1064e1682061c0611b0600e42608d85011235f407481c3016a2f2c0148cbf001e316c031832712e63ca205ac02305de019c04bce671e6d02266c384af123501f60078bca80830104713406180c201f417d80890772361a03ec09718b634a40148cbf01a601f403086a3064a030c5e5898d0b71022669480eb012e316c0148cbf00c6018404483ad077a13b468240978d460cdc19a8b0116061582044c3051c56072c068406180c2027c62d4061805200ec69480611b0e02244f38d20811334a40308d87005232fc0698d850112040405a4061860a01840148cbf1b0a018c07580d30b4e042419280150b8235fc75a816880c32f2c0308096839734a4076c06700c603c45e540d185f60bf404bc0971b05033e0148cbf01f213ec69440979b0a00a465f8bcb012e0dac19884171afe0bbc1c8878a812f0d445e58029095e072c70c866f01da025c09d82f70032360462d80d1019e34820e5cd851afe0bbc78a85890c1a05a647983591b0103b61ba8a7f106a0b0422d813a809f013c78a409b805232fc1d683bd01363412073c46b1b1103960738029197e018c27640c3805232fc19980e518b616542cb8ea907ca03b469080c314ae385468283ad11dd030e21c8d81005232fc2578d8701d6030c44e8d0501f23aba078c00f18b503960148cbf064a0ccc55e8c5a816b12bc757408981ca00a465f807b1a0a02245e580670afa16942db8d7f016a0fc470c40898052341465f807b002a35fc2c685a3151a16f40448d81075a3852068cd29005232fc25780eb00c6034c08485c11d5e3aa407c8d05076a2272067c029197e01ec07880d11a5203b42df8e87016a0fc419040c3875a0ed445b8d04808300a465f810101fa34146948d21019a27ea014c041003e35fc0148d8500222f2c17780ce808301046c08353003e35fc0148d850b1e10040b482d5075a00445e582ef018505a60208d8105fa007409d410d85da3622067c90b06bd01060148d85003e35fc1708041002e316c0678d83064e04346828011179616ec485853f0b120ebc2808d87122e34a408084f8821b033c6c1801718b6007c6bf80291b0a0b841d985170b05033e00b8c5b0052361400f8d7f05c201040088bcb1216162430688f31b0e13a415040c387b612846c440a38036316a014c34d047200445e5801718b6018421d84391a52361c07580291b060d1c151832701463484067810d0186173430d40c3851a360c0208b0116060c4c1f880c301f635f41488d750b6605a2067c0610595028e06783a0805310e40148271008200445e58e2b077a0f1c04a805f09ba09c411c84af0082005c62d86f90e2a1dcc01e81cb0f12028c6ba427185f600a211cc4af00522c04581835305f606245624029869a34a421c8d8701d600445e5806704720bfc6c0802905ca3c542c4858f1dc6183400483e50b5a341408683ad10fa1a3c6be8eb704e21e6a17fcd8100222f2c17f843906ea34a46bf82391b12019c2ff846909b211aa020c04106bf005c62d435d802a2f2a020c041069b007c6bf40418082018c69440418082341400880cb179634a416589fa808301046c280cb0776361c0088bcb1a5203ac08482cb8b9a1702020c0410b060a8669082ef1216163c1f280ed1a5101060658d290082360417082a1064a0c9c6c180111796240c6c383ff1c2d0a862dc8582808334a41508d0501960b2c19280410b2e0f9408480eb01d2361c6be83c310f90b2e69480cb095e0d74020859707ca042407580e91b0e35f41af864e85430a841d98d810196)))) (q (q (ReplayFast.packedGroup 6 0xfbc67440ed8f321fac3d587d50e161cfc3f982f105d60bcc194861f0c5615441cd83b70f7602e643a87c8809b03d405c836f0d4603c407683790006039c124804d01f3185c1688392809b013405a8c7a81eb02e4073824c81e30dbc001807a81db039406284b10a462b0205cc36f0d46000c01e8dd700f7124c3f5400386de003400184b101ce1a1453c861703ae092400c81aa80070dbc006801d00062cec58e837506de003408b80e7007a033c05c88750a8e01ea05cc5150942152c2fa867b0bce2b8435f407b86de003407284a1018a033c258841100f610f418c86550739000e59d837501ce1a14258836f001a05dc40080e5007a033c05c801d01da12c432e800d10ee006425080c5022e148c32a80c70b8a03c42a2851f08b603d4001825d038d03d6250883d0a56152c33d85e70ad626d40ff880a81e30fbc678825b04b903b607284a101d902e61e7843d082202e432e80af1c362682073c0e706ea017c34240ed818a04ca073c37500be078a072c013002a2c7a070c13f16f1034e62b8c5d027a2e0a068c5230d71033e21b836f019e0d6c5b581030016255a067c379085e0af2061c76b13f502e62b5812e816b1eac4bd870a8147094c09e8266812f09fc14e40418b3e0102044c56f0fc101d6299837f12b1016e09282130eb2017c0a3403d824a08a4044803d0eb2205c169865b1c8a14ec3ad874d0e8e1d2c28687530592016c2b6875716721d4424582f480b70a9c15682a90ea226943a4403d80b600f403a870d0ada0dbc384407580b600f411480890e160b4c37c8e450a761c1440b86ff0a1a196c37e870d0df62c94316856d08be1c242828b390e0500f6114803d00ea205c169865b1c8a14ec28680970f121e943d6879f0f3a028c2b68b390f51028e3d1848b10d1025e03a82291c8a142c2098ad900ea08a4722850d1c420f3c32d8817012e028c0f480b506de1c943dc87c71122045c08f8b850fb902d603a809700b6028c114865b012a391429d82d3102e2eb405a856d0fcd02d64ea83650592123c04282d919cd028e3a0836f071d025e03a822905a6017c1b7848280eb00f404482130f560adc03e403d807a01d40448229042629e43f7856d014501d601e80750452391453c850b1c4210ec544805080eb00f404b82291c8a143c710853b0cb60b4c40b80e3087610e403a85670fc101d6192852d06ca0b0403a837b06a20c8c05a841f01720b242b681851bc102e63da87d905520b9c6f440b58f7e1f3c3d887d307061f3204bc2291c8a142c71084b90876164a01ec089045200f4393881705a6196c722853b0e521c6c38a87190a1a1c84592862d0ada117c392850516721c7a01ec03d014615b405a80a30ade15b4192808900b608a411680b904261cfc3f7805f040e147415d80970aba1f7c3dd82af0186274c14f40c3818631d40108c56818705240af8c4d00262de205cc32500b60494114881705a6391429d83550186017c3bf80b913ed030e19287390e5e02e6164849501720b6463b40b58452045c116811b016a391428689a70e6e22d439e40b5811208a4109873f00be08143ef851b0c4d028e0448231045a1fcc11482d30e82017c3c3409b94862d6204bc1250261022609284a480a30494028405b812e084c1148e450a76016c03ac07700ea022202dc125082a016c114809704260b4c72281551cc6205c285809b0a760b6c02e80bb016a038400880a306ca25fc19d83a2816b003c19f837b014713c4044409b882a0a2414280bb0bb501f6092807c812f08a414d829f00b6049403b85b110e101f62eb85b50e7d016e03e812500b6382c02f85d706d22da420a807d0452049402d829b1d020a7c27b80970a42258c25e8137027501f604b836900b2049411482131c8a14ec0f2807c812f016c705805900610226092822900fb04dc0a0407b8a32116c14a406194c207c2028cb1b0569013e5118021151d010638f81190e6d00a62098444804b00940148c11029e35ba014c15d02a22f1a012cdc317ce055c6af402383c20a7a004ccf71bf634446f58e011a7e31f407a807a800334a400080eb00c2360c004804100460b7c18082fb179636040338f151dc6092a011c0231afe000407580611b0600a465f802500f6316a012c023004a3604028800f13190096020800900c2360c000834701d600e42cc83bd013634147178025009e065a028c009000203ac0308d8301da092c75a8ee31e2a0a940288bca80f70c9c34f404f80ce01f2020c00900c2360c0118d7f00020d1c0758039005232fc6c280b517960104690808901f2000420e88310879010603d80cd07e6163455c88ba8013000402783ad00122f2c02080c300a300041d785111b09010617e83011b020ebc6c2400980a2008c6bf80611b0600041a3804101460b7c78a8589012e00246c0409785be00a465f84af05f60d4c6c289251a0a025c02e40a3804635fc26e8023009e0eb46bf80010146030e2cc8d808147014478a858900c2360c1a382c3001317fc00484691a0a028c6ba85e301cd025e0308d8301f224c4067404f80a2008c6bf80611b06025c68280c31796034406980e51b02263402740e5877a13743c640d3979635fc0148cbf1b0a0e441778a750f1503460148cbf004635fc0308d8300020d1c16f8f150b12163c30684010b5a360417d83d91b09) (q (ReplayFast.packedGroup 6 0x148415f8287000a0eb47258137100a04e413a85e3024502a6054843c830b1764097ce21048a04bc0944155843e05341d981c8825f12dc209868681c7133c677406984d623e2002c2871c4209140688005030a04bc00e806902aa1bfc04287af05720c22002c1871c963884114824500d2038c0c281170e9a055416f8129152217ac23187c1000a1134219418780d21f0a0c2c0e3030e06140348155025e388412282291c9606aa0b1c48d02c506ae16f80d10dfe1f0c3cf87c1000a123444c82270e35038e001806901c5061e1b58154800b1f0c3e0848d0009061600d800f00d20c0c0aa400581a21d343e187c1000a1f1a034c06902a9058608e811910dd055647a8e21045209140688e4b0e9a05544a585eb08c61f0c3c684950f9621b43e241559c4204bc37f8083048a03440428a970f5d054e00a8011061d04be143812f11ea1f0a0a1c11d055e07ec2f585ed08be10d2097c187025e23d40a18e4b0a42390428589b9082a2f8c130414391ea392c0c28187028504be0978187030a392c03481438f8e1d340aa871a81e7007c1814005825a07a429b8441023a1ab432486530be2101c2688215042e11cc0a9816101e6070c26481d1000904be0c381851c9601a40d584b9025e287c4938a19143a110435686bd142504be0a1874d025e1f020a1c923142e286c246811d028506ae1128e4080430084181418786ea23d423481870f1a06ac16c841512ae2e1c13a82c1003e2c320d5c5550ab60c845c385410421061e3418b4c830b388412280d082cb2e340b8414390da1af4486412f823a04b4244411384822ba409741098fb21c0c0ed87508207125c04540fd820603f43ae856f0ee103f63b8856d0eda0dd4084876702261da4246804d00be034407e811d0ec21d5459786530ec6135442e83eb04861d0a089c1090ece29c45b180d101fa013440b811d0ec2127c597876281fb03f43b3810980061db42b6877081fb03f4081c76f0ad61dc207ec0d10ee215bc3ae83e90b360a1c3a1876908820fac08e848d12a103d602882c70e49014602880fd0e46110c02684b30e2e0aac07a844b03ea04a42cf849f08a61944262810306b2042438d83df0ba60b041398d6682131c5c02683ad164a1c641f48107850e0b62081c05101fa1c8c221804d093e07d42cf84530ca21314225812909661c5c40b871b164a1c641f4828709ea1c8207ec04d00a2205c38d80fd0e4214b424582c9089607d408e81291ad503f6028803d0a4207d4026853b050e108c1e78719055a167c24f8a47079626ec439871081eb07d420984150822102459587170de226ec38c871d11b618b422f85050e420a1c40b83cf0e5209cc38d841f070101460fa80f5045229e402840f581ea10441f4810681eb148407a8a9f082a0dbc225804d16560b045c381b881eb112c02680f501fa0b0459584b503ea127c08189d70372373c147859308763902081c04d093e047422580f501fa0b0459581f5012a35a46e78dbd19c20064009824717fe083c0a18113043a364207ec49f0a42104c51c811d01fa07ac4b587b7023a0ab41e540fd8ec21bd415680fc81eb07d404a84b50a420134081811d093e03d44e48413147206c407b82431e2622944b581eb0e8503d6026849f023a148425a828b165603d407e87070df61c044868651090e0ca207ac79d01ea29dc3a540fd810a033e08e81ff08aa0e942f6404d8f2a05945898521019e03f425a879b099a1e4c143804d019e12fc07e84b516261e6c266879309e60a1c4b1853b0a42254c23f8ac501ff155474d88fe81fb042438a80cf1626112c08d879b099a1e4c29d89630452276c02f8a7701a21d1c0f489cf15ce17ec408875f0aae0612067c79b13b203f425a80030f361e44589852100be034408e80cf0ebe155c53b8873145e1d1c37c878b03d214d41a540cf9626148407e84b50516000c3c8805f01a204741b681eb09520dbc06740fd80061e44221879b16261c5407e89db00be03441b684ab0ebe155c53b874703d203fc4e787930a76061629089e508460c2a083c10706e505a640b8348826704cc4b1415f882a213a076c1f901d90576115859082ab08b40e64151846e0ce20a7c4f11301052616b829e828f147420c413b84fa2b2c0c3829d017702ec27b413384822d8c097c817017904362aa88d48213000c3c8410380260762080c49f165d03fe24685cb0d7a21b207ec79102361c5207ac2ab093e047455383ea81e32ab41cb40ed9a7634e41728bb681cf07fc0fe812501cb07a43ac40d193260dbc06887330e821cc4001873701ce1ce4072873501da0dd439740ed8dca271c28240d186de1cc41ba872f0e82000c208873701ce1afc39c873f0a621104282848b07be192439a80d1080e0b242cd8475025a1caa073c6bf0e7e0a1c07383e90e65039e39b86bf0e7e0a1c29d83e315d21cd4397849f0a91039639b86bf0e7e01a439785050c92101c24583e30ade1cb4725872b10da1cea068c5f30e81000e29184b1051612c432c80030a46144c286854f1c81033e3c78795061a1e22057c7770ade1ef2026c5131589000e43b800306de01ec1b786a30006039c07280cf009a02bc43a809514862e5a057c36f0d46000c073837501a2290c05780f081a30394258836f0d460844068404d86de033c1ba80e7000603b402640f1812a) (ReplayFast.packedGroup 6 0x36c01d80ab00b6028c05487bb055e02dc3ea807b00e502de07e8b890fe60e345c487ab0f7600dc06887c906fe14cc482861d065d02a620a80db0156180401d8b890f56182405887c9015216045b440a98fd61eac3ea807b070e0cb43088e0c8147105406d80ab0c0200ec5c487ab0fd6155c53487d500f601cc3dd8a3d16d101ce1578671162d016e20a80db0156180401d87eb0fbe110c5c487ab006e0344393823b070a03f4534805500f60f3c5078b570c6a01ca01ac037016e00d404180a909761ff4521805b0a4a028c07e405b806e03440f580b70152141c25d8413006a020c3f580390fbe110c08b870b1486066c56788370bd20a9c3f987d50bf6273c0568e6f00b502a608b803701a2035432984d5015200d405b80370aae038452189bf16d103862ab80d50c9218dc3d58035010602dc3f584150c02036c53481a501561f542e38b170f7500d608b803701a200d406a865309aa039a01ac0e101fa155c05b87eb00721f7c08b803701a216143dd80350e162a5418d836b0f3100d620980350ff9038608b803701a2282c2f5845f01aa0dbc01b80d1022e1fac01c87df088628a450585eb08be03541b5815881ab00e43ef87eb022e20643d580bb855612743cc40b7807200dc09440b1854e0aac5428798815303f403e8ef48147155c01b8a4915821044521406d891a296a01cc00316d100de3f9856d0fde15bc1e48784806b161404a804b116500ce0198573006602a401c8033094200d401b856b0dd100d60548033006a01b408b8035006615ac49980a3023a1ada054c0030151028e0548003014502a6019856b0ae21bb2051c039006501b624b80398ad61b8a01bc90d0cfa182a01ac0330ad61b0a019c03500661a3201ac56f0d3100ce019800507da017c01c8415170e00dc01a8e8302e500e6019800507da017c01c80d1000a0fb402f83cf0a420674145868b0c661a4a01cc033000a0fa43484035833a1b22019c06d0dc2148c019803500720a2c36d80a90996028c1fd86d3070e20a436a40a980da1b8400186eb0dce00e401b8665015101b601986e70c16199c33284e701621aa403680a30d822d9c36940b18c16199c26980b68067157c2ac86e7007200cc01b86ef01621b8442780030d521bac358864481631bbc373860b0cce134c05b86a9096a02c205bc033006e0642036c06d006a00cc01b824f0c1e095c12c86b504d207b429386bb051608fc2e180c7053200640ca8c34814701b434e8035007200cc23384cb01aa181435a815b0db501b637380b70d6a01b405186e10c16199c273860f0d8209fc377856d0a121baa051c00301461baa05bc0390066149c1ee82b70dde1b4c36686e7016e187419540b7806a00e401b8637084e1814322860b0db61bac37084b1051502a632286ee80db0a740e2806d0d521b9c37780a90dc2000c058c56d0dd502a601980370236182c326818c80db0a6c03686b5047e1aec1ee86d30dde00e401980370c2e0adc37586cd0dce19141e286650d2a121c435832d055e1b82036c415006e1bbc03686c10aae02a430b884f0dd61b8424c811d08421b9a054c06d0d820a6c114829d038a00cc01b86a9023202c40f380bb04c501b614e81c5006600dc30785fd00da02a40c786a88153183c2fe8465006e1bbc01c86170dd6191437340a38ada1bba040c1d5053d01c6033806b17c900ae25a881c80433c7c14f400986c60dca002c021082200245f180f50a4200141d68e4b014e054c16a8155041a0a1c09b8139003a2a5a010c021082a15945f1802b0c02036c038839e805700240268021082a00141d68b87003e166413a4021850e002400283ad0a5a3884122800901ea00141148e4b004227d4068804d0f4a1d4c3da81e905520f444494021801203d40028e4b009a0b2424a8021026a28b2010c749173e1d2a004c081086e02042af80a30cee392c00283ad1c420084053800f005609142088415012a10245b180f5045204dc00a837505fa136c19080e3020e02a452689f5045e123400440a9816e04fc66083af04a5028e0098021810210dc0108081082210545b1837506ce00141d682dd09be392c7108137048a025400283ad02c602a411780a71496028c1da83af1915008600283ad16c60082054c09508e227d45cd8a6d198502065b18005075a0204010808101e6043c00283ad06ea2d8c18182b90151034e06980e116ee052c62640e182ae0382054ce4b000a0eb4054801f0036042a040c0f3021e10f47258e21000a0eb40548b63048a08a4015800f0022004c54b8601026a041c0408109023a0342079c0f3002a004c4db40f3800a0eb421e83d316c6148418180f308ba1582079c005075a2d8c181801b07aa043c1ba8e4b015213640b180f3000a38841228601045e04bc6738cf10766323a0b1c13707e904be27287e8824704fc4af410b8c02001471082450216133c525410b81a20474085410f96c600141d6836705b9041e525899713ea2934096816281eb388412280d101ea140c72040f586d60dbc7108107024606140978e4b000a0eb420980a9048a08a408780950082292c026899714a629340f484a301e9043e03f8107021e001472583ad082602a40aa85211549041e00283ad020d03d60fb85eb08be013407a896b16b61eda091ce4b000a0eb420980a9025e0dac2b28b8706de))) (q (q (ReplayFast.packedGroup 6 0x2d601588b8816300ac2d940ab805615ea04ec02b0ac102362ba87f080f700ac5244071823a0802025c40d00650126297804c808f040c34240438056105425d87fd05160122019c03300860c940468005079e01ec02f80710156013420a83e307d22e1c01e874f01a21ec43df81e90a722c941bf863109aa2bf438e87d116a21f34001884f006e0522021c7a1005601c40218afb0139010e015808d00e201ec055804304ca2c3c3e64043816210545c38043175202d40234043800a0fa420a84bb0096010c1a040b58056105414b8233029218e2023c29d1682011c35340b1882a2e1c54c844702922ea414b8b191101027601e808d00e202ac20d8b4d170e06c406280b109ae2204782809d169e05ba058c003015601ec0268071026e127c0b28a21125102ae0468a77006501ee04683ed000a1f5c1ba807a815300ac13240279d7e009a050c017017902760eb847a80e301c40194093855a0132038c071011901f66e68bed05ca374a038ca7700e2002403e80d1169600141f183e900b201341e78093124220bc4f98a1103d200f40018b6f055a2832049cb4b000a01641e780930e021d3c3e981e9000622443e6811f00a1024e00283e90f6101f6046807d07da00144c7837500f90236038800880fb017c019c0330fad01ee03d891280e315ac3eb402b80e21484293807d0056092203ec5210a4e01f42508b3e810f00ac25340718a420022029ca5f0136057a021c2c1003e1fe201bc1b11e0a0432019c56f0ef500be0be8ab4804b06cc012402b8d0a19e407c800306de25bc09283d6805300cc0cb402780663ca2012c03303a5005e00b805f168e218200bc05f0a4e005c01489690482014c04380270056080c21c8ac5029e00bc021803709d603b45bd8071041e214c012821d043220e418a803301d60d3c0e18569032e3d04201827b084a0a44433402f92d2017c120881d0a86021c293805312d200ac56284390482005c275848108fa0874413809307dd00ae04380530a4e2b1400b8029005625a41208087005e017c21c808d09d62072015c09d024e02740158087004e00a400b8969048210ec2938053158a02841c48043005e045c1e781ef169e00dc4f2836909d629fc1b885c9028e05ec5e983108057149c0298969010e0904562805f0055028602f80270052005c4b482410a4e014c0438ac5029e03b402180a101520c5402f863f052215bc11e8dbe815325a402f8027002e149c0298087158a053c10c8145047a15bc36740a192d20904004402f8a1e1514017409d92d2090402f8846811b120423e821d0a32209c017c02f07dd009e4b4824100be009a043c9690482017c0138029002e09d2029c0530026004410540538052005c0434037968e158a014c02903de00da021c4a1092a1f9201bc01f041100a612084ad0011009e0098011108d005e054835300ba00dc2cc85c50152017c1a9807f075a009c0218029002e07bc29380a1120e11dc04e8293077e02341018019020a07bc29382930c02014a046c1ef120e27740828053964e031a00bc3530482017c090808d002e211a014c05f03ba017c01b83530b8a01fc2cc83ad004e02a41208527024207942d980290011010e02f803706a6171403f8599075a009c05485270432086c02181e5029e13bc02981f3158a3892021c037043201fc0218852811b06240d7404380be00dc054835300860a0c055808d00fe080c10c824100120e9c410408d811a0362055c0fb115203042078974808701fc10c801910a5009e23482c3041e155c00380ff1102010c0b8821b02ea05340d98f0101be009c08a817d02e502a601b824106f2158a01bcad50b8a1664092807f036200dc0f780a9003a0812054c05f14a900de0f78527044600dc11040a3855e047401e814309fa13fc22b89c70731026e19e88d481330474080407b8ade1f5a03ac1e90cc101661f6800480730fa400240378782027201ac841107e130c4224009806e00d45c4805b001201ec03a8727016a00e452180950132026c02c806f063e333465b81770302332201cc039006e2e2402d8009064201d405a807b0f5600d43f587df0476110c5078c53002e02c203acb89001201ec3ea805b0e1601d405184b516d1028e2088525145e29241fe80fd015a0c84563407580ea00e43ef40758f76016c01b8b890f561c2c3f580d1023a2c12004c03701a2126c3f780030fbe047424d87ef00061f7c204803701a2016c3858b890f56266c3c287eb160a1eec1c5831d0c461acc215842d135a38fc00483e7009a0a7c14e82ab045209f407289ce80b700e402d407392fe1a9a02dcb890f561f7c05d807300b6020c3ef899b0f0a2e243d587eb006e034403a838b123a27bc05180ab017e03f41c2872703aa020414e82290c8d028e03a807317120fda03ac073082a2e243d587d500f601d406e803b065a187430486370f9211b4702407597121f5403987ab0fd602ac03a863b08c20ca203acb8900f61f543d587eb1c1a0fe41c3841d017101ce02d80830fbe10545c487ab0fd61eec15780730076037405580750faa236c7218b1680eb1054039803b01ba1f7c5c487ab0f760abc01b805b01061fac22180d1017e1fcc07e81eb00ea0e343e4407380b62e2401b801f0fbe1eac3dd82af006a034400b811d18a1016e3f587df088610545c487ab0c02) (ReplayFast.packedGroup 6 0x106009803900020254659800b1ad100ae0048001006e090c1148031000a0f3c00981cf00e223dc3fa40018012006403a800100b2001401b881700de090c1148031079e00ac3ab87250fe21f1c0f4894b023214d41bf84d501e20ea4153800d012610fc3d489a50fb900ae0048037082a01645c38001102e001c12180130072000c5a682c1025201040158d69177e018c0a585990262351203ac009000200dc00380590032090c01880390102000c5a6802b0e961ecc3db80750e31020603780390f7101be037803913a901c60188013007201c2037c009000a001c01880130ada026406380190ada1ca400480370ada00141148031079e04640ff85ed098a0e541bf88170f9500de00480590012258c0048e450a7a00dc0098039003200f404a8020808b24540518934806f000414f8b3d007a01bc14f89d7036210540584033801212cc00389c88063004c068402990ba0022011c46f0037048c014400b808a016c52980031499001e004800507da00242ad85590922155c53b8031018a002c00381c900a606e400d88a2801700e404a800b01ee000c011403193ae05e4018400b807200dc07b40078012144c2ac8a770ab612442858e4500160c641618001170e04a40038353060a2204782857e8017002416180330ab6001400a82f9000e094418283f3001626447828001169e15fa03fcdc5008e372a02fc05f00c20a1202bcb8f0011005e009801100c2060a009cb93001100465a38008801f003c00b805f00c20a14009808f002200c44eb8057018202440bd8183107618f43784077902e0022030c009010214f41a488af0022002400b80810a7a0d2403f805f0262050403b80608103002403f8081022622ba040c0090406391203fc00902d209e203ece21001101ee2118008807f0f3401f402f807a07fa015c02f0891008666d802119aa0b6466b8063002a2e42010c0530a5a335a00cc06f0056009c0158003003200e401080b90582017c0948041149a016c0178d68805700e402f8019099d008600c80390aae00ac010805f046a008c4eb8031053e0a7402b8e468043016401580190072020c11a820b00260082015c02b00df0164004402b8006006401c802b006f017c526805b0189008600c83fd01be01640b580cd004209dc4738e0a8047017c52980450189006604184150002036c03780371ca6020c0378001082a1804011800f003200241218b3d0d4901be20a808301b6180404f806f110602c2037c41501060da41bc80db0c9e0a72011c29f013a01bc0d18022807300e400440738ade1f9a035c3ef08f23912026c2c500990196172804c805b00b4026406385d6013202ec4950099016e24f804c80a70b8c026404785e20132022c4a3009900ce2aa8032808700f446c403f807a218a01bc0fb085100d601e8586805f112c185402b86ea01fa014cb8b029632c2013c4b503ae0da41bc805d012e00ba010c021006900260108008804b00f407e8ef501a1008601080030cf10086043808a803b28cc4468965132a0544470400d85520132000c415000212e4001884f088e297c03d800d00e6014c007816b059e00740cf829f02ea17542bb401d882a1774000400d8002297c2238415109e000c25c8059003a2a3c00680c9013500760008415109e22cc007819f00410006000800f00221802000c00100b2007414f829d06ee0d9c47e8249082a08a40218e0b15fe080c0594021853e0a7402c816b059e03bc0ba80450aee16bc2b2840b07c228542ea401d800201640eb801d0a16144c0b3802105f6062a010c5651c1610c41e9401d8002105404e81a100b2010c01e80b28003010c20a8b87007a000400e8021048600940d180370b2500960108415170e2d3c01e8001003a090c3524021882a2e1c02f803d00020074022817f051a0924013829d00422bc447e8343004a02ac4294025835205ac167817502e20194271806b0049009e0008415170e075c0d181a90055007620a829f0362068c04e400180860d844bf8001003a011c01c805a803b105406e86010276294446b891d03aa0074048400180860d8420a897f007a2e1c02680cb051a0b04067800507c610e42cc80a510720004098802114760b4412181d5037621ec14081a700fa26641a181bd00c603ac2bc80288003010c20a8b87019e00141f1859906c225fc0528839009a0b043518439169e02d401e817f004e0a7c0d6828101021b1c0d3807d133200040cc8063068603ac09e81c1022221ec3fd8bea804f010c20a8b87019e00141f1859906c225fc0528839009a0b045a7817f019603b431780d303aa06ec14b806306860fd418a803f038603a401340cf808600f420a8b4f016702cc02d40c78976104c04e40bf809a127c08e82ab017e35a400a8bc4817f031c08e804d093e0aac22c865309aa117c33f803d017e0ba45968325089635a416083e90011031e02680bf05d2047424f8d6c817f013408e849f055602fc6b588ed1ad102fe08e804d093e0aac22583251ad220a41604099817e026400187f081330fb402683e30fc202643e540bf87da013405f82a90f5902fe01e83ed009a0f8c1f483cf0f5a1f2c2518b25173e18b411e8461065e00ec05f80830c0226d205fc0cf0d961f8408b81190c0e1ca2015c02b158102f60158aec817700ac54f40b98056279205bc02b10e5)) (q (ReplayFast.packedGroup 5 0xec3004019803a03442258033008204a400d80a90ade00e400c80be80370104068811d004a15bc2f58b0700350106019802f01061ff4068811d091a0104012856f0bd600e422f8450808300cc2ab80bb00b100ce068802f010a15bc019402f81a201b4068811d0ca613540174035891a110401a403d800214a2016c005000301ec000837500b100a609b8d8c801b15bc2668030800300040064021807a1b2a00fc01100bd007600e800c8027000c02c400d801a00a4053807d00a600a4009806b007a01f40098057003e00844da80d10ade01a2010c07d0b9e015c03e8013003e02540108cd3194a00a4029806f05b6335c6438b9100ce034411e843919b20ed402387c30e9a0574026812a8043015c03e8013003e02540148053005a00f4010402d936a265c137806901a1007e20a8b8700fa004c0148053003e02dc035813700e2050200fc03d0196007c032804100fa014c03f8be8803f01f421c8041007a00a402988ed003e01945f48d0d1b92334c6e38d2f005a01e41da80c30aa5000602780a1000101d6046802a801304cc004405180a20022000c001051d01c6000814e80df00045044069800223a2032c0010305018e000826c80b30004241405387da0022027c53d0011011e0008778808b00043bb404180020a1201cc0010ee900de000877c8067000437b403180021e02015c0010f0d009e000877e804700043a2401d8002091a00dc0010e2500664bb8008802b2d8c004401387d20022006c6890011002e1438008800f000400e878701a21ca407e816d0fd900160578001801201640058001004e0202000c00b004e002c00381df001200dc0038005001612e42ef8015002600e4000806f14a60254121822900620f3c02781370046045c4f8800d122a27ac02e8af6800f002400a806f006e08a40188005079e001c00c81e916de003404989e8803300240098039000201bc01b8a530486011401840078016001c0634015800201bc384400b800201bc0058003002a0204384800900de00dc1218229006200141e78b6f13e207a408c8854802b01bc005800300721ee4153801300720004037800b0006294c04a800d002a019402387a919ce12dc51185c4802b002400280130072000403780370016000c52980950486205c2e78b9d062e014c16c8b94801701bc0188015001604740388119001a222c01981608017002400a8013025200e40008095000a006400580470b9e2e2a00cc013025200e40008095003232ea00ac009002600dc0948039000202541218229006200ac0208015003632ec4cb8a4d00d226ea00dc009006e004c01c8001012a090c00581310035) (ReplayFast.packedGroup 4 0xb20dd40008059000a018400880030012002c01b802701fa00ac00380228017005c0024001800200260048004800300040398059000a01840088065000615bc3f084b3000a007c030800f0022035c24280fd0e1a1d6c32f82550e5202b40258a88800f003401a400180e6001c01e8003000a018400880330ade00940178021000200fa003c07300b20014030801100ca000c0188005003e017400380931bb5001e02e8005003e0044003812d0051001e00280110ea10016009801b000a05fc00e8058800b00542b7801900160f3c0028055005a024c003402d807a006400280d100160f3c01c8025005a016c02180bd0041006600c8014807315bc00a400180020122019c00100c500c600082c0805f000448f402d80022812012c00113fd0086000895a800b000400d80d1002a009400280850126016400c800b079e008408f80508033006403940259316005200ec05101a1006e0448015802a0dbc02c40158036006400a80268037006400d83cf0016009a00dc0370072006c2218030803700040228077008e016c51a40198032006c02c80030fc1006e2b78013006e0066016801901a200bc041892d00361ca4015854d00ea03f425a80b6803700ac24684410326))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26489 : (runProg 6 (evenMask 217) (s26489,get4 s26489 0) p26489).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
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
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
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
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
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
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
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
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h64 h66 h76 h80 h84 h87 h94 h104 h112 h116 h117 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u40 := (R u104 Z2030 104)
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
  have good : Claims4 f s26489 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4933 u117 117),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1316,(R Z5782 u127 127),Z1316,Z1316⟩,⟨Z2342,Z6865,Z2342,Z2342⟩,⟨Z3609,(R Z7852 u116 116),Z3609,Z3609⟩⟩,⟨⟨(R u1 Z401 1),Z5277,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1585,Z6092,Z1585,Z1585⟩,⟨(R Z2662 u116 116),(R Z7038 u80 80),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3864⟩,⟨⟨(R u71 Z749 71),Z5433,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u104 Z1862 104),Z6410,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7204,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4743 u12 12) u76 76)⟩,⟨⟨Z1077,Z5614,Z1077,Z1077⟩,⟨(R u57 Z2089 57),Z6727,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3323,Z7590,Z3323,Z3323⟩,(R (R (R Z4834 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u66 (R u65 Z71 65) 66),(R Z4990 u127 127),(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,⟨Z1389,Z5823,Z1389,Z1389⟩,⟨(R Z2423 u48 48),Z6891,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3675⟩,⟨⟨Z538,Z5316,Z538,Z538⟩,⟨(R u1 Z1663 1),Z6180,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u20 Z2684 20),(R Z7068 u80 80),(R u20 Z2684 20),(R u20 Z2684 20)⟩,Z4211⟩,⟨⟨(R u66 Z907 66),Z5473,(R u66 Z907 66),(R u66 Z907 66)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R Z6488 u116 116),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7322,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4779 u12 12) u76 76)⟩,⟨⟨Z1115,(R Z5651 u127 127),Z1115,Z1115⟩,⟨Z2180,Z6750,Z2180,Z2180⟩,⟨Z3388,Z7634,Z3388,Z3388⟩,(R (R Z4851 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z269 u2 2),Z5054,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨Z1424,(R (R Z5871 u117 117) u127 127),Z1424,Z1424⟩,⟨(R u57 Z2509 57),(R Z6932 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3752⟩,⟨⟨(R (R Z646 u69 69) u73 73),(R Z5362 u127 127),(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,⟨(R Z1759 u97 97),Z6256,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2826,Z7103,Z2826,Z2826⟩,Z4415⟩,⟨⟨(R u20 Z975 20),(R Z5508 u127 127),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1975,(R Z6564 u116 116),Z1975,Z1975⟩,⟨(R u121 Z3058 121),Z7490,(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R (R (R Z4798 u12 12) u76 76) u127 127)⟩,⟨⟨(R u7 Z1148 7),Z5695,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2230,Z6799,Z2230,Z2230⟩,⟨Z3471,(R Z7728 u116 116),Z3471,Z3471⟩,(R (R Z4870 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5235,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1495 u94 94),Z6016,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2608 u116 116),Z6976,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3805⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z5407 u127 127),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1820,(R Z6340 u80 80),Z1820,Z1820⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z7150 u116 116),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,Z4687⟩,⟨⟨(R u20 Z992 20),(R Z5562 u117 117),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u71 Z2022 71),Z6660,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z7523,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,(R (R Z4816 u12 12) u76 76)⟩,⟨⟨(R (R Z1231 u84 84) u87 87),Z5717,(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R u112 Z2273 112),Z6832,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3534,Z7800,Z3534,Z3534⟩,(R (R (R Z4893 u12 12) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4947,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1338,(R Z5787 u127 127),Z1338,Z1338⟩,⟨(R u126 (R u112 Z2377 112) 126),Z6878,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,Z3633⟩,⟨⟨(R (R Z462 u2 2) u12 12),(R Z5291 u127 127),(R (R Z462 u2 2) u12 12),(R (R Z462 u2 2) u12 12)⟩,⟨(R (R Z1604 u87 87) u127 127),Z6108,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2667,Z7046,Z2667,Z2667⟩,Z3881⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R Z5439 u117 117),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨Z1874,Z6428,Z1874,Z1874⟩,⟨(R u121 Z2953 121),Z7232,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4748 u12 12) u76 76)⟩,⟨⟨(R Z1097 u30 30),(R Z5621 u117 117),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u121 Z2112 121),(R Z6733 u80 80),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3351,(R Z7595 u116 116),Z3351,Z3351⟩,(R (R Z4838 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5000,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1394,Z5835,Z1394,Z1394⟩,⟨(R u112 Z2428 112),Z6897,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3708⟩,⟨⟨(R (R Z544 u67 67) u76 76),Z5325,(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨Z1723,Z6196,Z1723,Z1723⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7074 u80 80),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4247⟩,⟨⟨(R (R Z912 u81 81) u84 84),Z5482,(R (R Z912 u81 81) u84 84),(R (R Z912 u81 81) u84 84)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6504,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z3019 57),(R Z7413 u80 80),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R (R Z4783 u12 12) u76 76) u127 127)⟩,⟨⟨(R Z1124 u94 94),Z5661,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2187,(R Z6764 u80 80),Z2187,Z2187⟩,⟨Z3420,Z7645,Z3420,Z3420⟩,(R (R Z4856 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u66 Z292 66),Z5198,(R u66 Z292 66),(R u66 Z292 66)⟩,⟨(R (R Z1444 u76 76) u84 84),Z5964,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R (R (R Z2556 u81 81) u97 97) u117 117),(R Z6939 u80 80),(R (R (R Z2556 u81 81) u97 97) u117 117),(R (R (R Z2556 u81 81) u97 97) u117 117)⟩,Z3775⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z5373,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,⟨Z1773,Z6284,Z1773,Z1773⟩,⟨Z2831,Z7112,Z2831,Z2831⟩,(R Z4539 u117 117)⟩,⟨⟨(R u20 Z979 20),Z5512,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u7 Z1993 7),Z6580,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3071,(R Z7499 u116 116),Z3071,Z3071⟩,(R (R Z4802 u12 12) u76 76)⟩,⟨⟨(R u20 Z1187 20),Z5699,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2238,Z6807,Z2238,Z2238⟩,⟨Z3505,Z7738,Z3505,Z3505⟩,(R (R Z4874 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z5246 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1553,Z6032,Z1553,Z1553⟩,⟨Z2613,Z6988,Z2613,Z2613⟩,Z3823⟩,⟨⟨(R u7 Z713 7),(R Z5416 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1827,Z6356,Z1827,Z1827⟩,⟨(R u64 Z2887 64),Z7159,(R u64 Z2887 64),(R u64 Z2887 64)⟩,(R (R Z4719 u117 117) u127 127)⟩,⟨⟨Z1025,(R Z5580 u127 127),Z1025,Z1025⟩,⟨(R u112 (R u104 Z2064 104) 112),Z6700,(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,⟨Z3231,(R Z7544 u116 116),Z3231,Z3231⟩,(R (R Z4821 u12 12) u76 76)⟩,⟨⟨(R u57 Z1239 57),Z5740,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u112 Z2280 112),Z6839,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3566,(R Z7815 u116 116),Z3566,Z3566⟩,(R (R (R Z4898 u12 12) u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),(R Z4962 u117 117),(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,⟨Z1349,Z5793,Z1349,Z1349⟩,⟨(R u126 (R u112 Z2386 112) 126),(R Z6883 u116 116),(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,Z3645⟩,⟨⟨Z485,Z5304,Z485,Z485⟩,⟨Z1614,Z6128,Z1614,Z1614⟩,⟨(R u20 Z2673 20),Z7054,(R u20 Z2673 20),(R u20 Z2673 20)⟩,(R (R Z4011 u12 12) u76 76)⟩,⟨⟨(R u1 Z814 1),(R Z5453 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1888,Z6448,Z1888,Z1888⟩,⟨(R u121 Z2957 121),(R Z7292 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4770 u12 12) u76 76)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z5630,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2151,Z6738,Z2151,Z2151⟩,⟨Z3372,(R Z7610 u116 116),Z3372,Z3372⟩,(R (R Z4843 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z5027,(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R u20 Z1399 20),Z5855,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u112 Z2434 112),Z6918,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3715⟩,⟨⟨Z618,Z5341,Z618,Z618⟩,⟨(R Z1734 u2 2),Z6224,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u126 Z2809 126),Z7082,(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4299 u117 117)⟩,⟨⟨(R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87),Z5486,(R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87),(R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87)⟩,⟨(R u104 Z1951 104),Z6524,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u57 Z3029 57),(R Z7445 u80 80),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4788 u12 12) u76 76)⟩,⟨⟨(R u7 Z1132 7),Z5670,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2196,(R Z6783 u80 80),Z2196,Z2196⟩,⟨Z3428,(R Z7671 u116 116),Z3428,Z3428⟩,(R (R Z4860 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z5212,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1461,Z5980,Z1461,Z1461⟩,⟨(R (R Z2581 u54 54) u58 58),Z6951,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3782⟩,⟨⟨Z657,Z5380,Z657,Z657⟩,⟨Z1790,(R Z6300 u80 80),Z1790,Z1790⟩,⟨Z2839,(R Z7126 u116 116),Z2839,Z2839⟩,Z4579⟩,⟨⟨(R u20 Z983 20),Z5518,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6600,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R Z3120 u128 128),Z7508,(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R (R Z4807 u12 12) u76 76)⟩,⟨⟨(R u20 Z1201 20),(R (R Z5704 u117 117) u127 127),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2244,(R Z6816 u116 116),Z2244,Z2244⟩,⟨Z3519,Z7747,Z3519,Z3519⟩,(R (R (R Z4879 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u104 (R u71 Z364 71) 104),Z5266,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1562,Z6048,Z1562,Z1562⟩,⟨Z2632,(R Z6999 u116 116),Z2632,Z2632⟩,Z3837⟩,⟨⟨(R u7 Z720 7),Z5421,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1834,Z6372,Z1834,Z1834⟩,⟨(R u104 Z2920 104),(R Z7168 u116 116),(R u104 Z2920 104),(R u104 Z2920 104)⟩,(R (R Z4734 u12 12) u76 76)⟩,⟨⟨Z1046,Z5595,Z1046,Z1046⟩,⟨(R u112 (R u104 Z2071 104) 112),Z6713,(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7568,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩,(R (R (R Z4825 u12 12) u76 76) u127 127)⟩,⟨⟨(R u121 Z1268 121),(R Z5752 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2295,Z6847,Z2295,Z2295⟩,⟨Z3572,(R Z7828 u116 116),Z3572,Z3572⟩,(R (R (R Z4902 u12 12) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z4971,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,⟨Z1372,(R Z5806 u127 127),Z1372,Z1372⟩,⟨(R u126 Z2393 126),Z6887,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3663⟩,⟨⟨(R Z514 u12 12),Z5310,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1654 u94 94) u128 128),Z6160,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u20 Z2679 20),Z7061,(R u20 Z2679 20),(R u20 Z2679 20)⟩,(R (R (R Z4047 u12 12) u76 76) u127 127)⟩,⟨⟨(R u20 Z875 20),(R Z5463 u127 127),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1897,Z6468,Z1897,Z1897⟩,⟨(R u121 Z2961 121),(R Z7299 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4774 u12 12) u76 76)⟩,⟨⟨Z1106,(R Z5647 u117 117),Z1106,Z1106⟩,⟨(R (R Z2161 u46 46) u58 58),Z6744,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3382,(R Z7628 u116 116),Z3382,Z3382⟩,(R (R Z4847 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5035 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1407,Z5866,Z1407,Z1407⟩,⟨(R u112 (R u104 Z2485 104) 112),Z6924,(R u112 (R u104 Z2485 104) 112),(R u112 (R u104 Z2485 104) 112)⟩,Z3737⟩,⟨⟨Z625,Z5353,Z625,Z625⟩,⟨(R u66 Z1753 66),Z6240,(R u66 Z1753 66),(R u66 Z1753 66)⟩,⟨(R u126 Z2816 126),Z7091,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4313⟩,⟨⟨(R u20 Z971 20),Z5500,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u104 Z1961 104),Z6544,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u57 Z3034 57),(R (R Z7466 u80 80) u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4794 u12 12) u76 76)⟩,⟨⟨(R u7 Z1141 7),Z5684,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2220,Z6793,Z2220,Z2220⟩,⟨Z3446,(R Z7695 u116 116),Z3446,Z3446⟩,(R (R Z4865 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z5221 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5996,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6960,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3789⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5393 u117 117),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R (R Z1815 u67 67) u97 97),(R Z6316 u80 80),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z7134,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,Z4639⟩,⟨⟨(R u20 Z987 20),(R Z5538 u117 117),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨(R u71 Z2016 71),Z6640,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3197 126),Z7515,(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R (R Z4811 u12 12) u76 76)⟩,⟨⟨Z1224,Z5708,Z1224,Z1224⟩,⟨(R (R Z2264 u12 12) u48 48),Z6823,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3527,Z7769,Z3527,Z3527⟩,(R (R Z4889 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z389 1),Z5271,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1577,Z6064,Z1577,Z1577⟩,⟨Z2658,Z7024,Z2658,Z2658⟩,Z3858⟩,⟨⟨(R u71 Z742 71),(R Z5427 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1846,(R Z6396 u116 116),Z1846,Z1846⟩,⟨(R u57 Z2941 57),Z7181,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4739 u12 12) u76 76)⟩,⟨⟨(R (R (R Z1073 u69 69) u87 87) u117 117),Z5600,(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨(R u112 (R u104 Z2076 104) 112),Z6718,(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,⟨Z3319,Z7584,Z3319,Z3319⟩,(R (R Z4829 u12 12) u76 76)⟩,⟨⟨(R (R Z1311 u30 30) u58 58),(R Z5764 u117 117),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6854 u116 116),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3591,(R Z7840 u116 116),Z3591,Z3591⟩,Z4924⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4934,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1328,(R Z5784 u117 117),Z1328,Z1328⟩,⟨Z2344,(R Z6867 u116 116),Z2344,Z2344⟩,Z3610⟩,⟨⟨Z440,(R Z5284 u127 127),Z440,Z440⟩,⟨Z1591,(R Z6096 u116 116),Z1591,Z1591⟩,⟨(R Z2663 u116 116),Z7039,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3866⟩,⟨⟨(R u71 Z751 71),Z5434,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1868 u116 116),Z6412,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u121 Z2949 121),Z7216,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4745 u12 12) u76 76)⟩,⟨⟨Z1079,Z5615,Z1079,Z1079⟩,⟨(R u57 Z2091 57),(R Z6729 u116 116),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3325,Z7591,Z3325,Z3325⟩,(R (R Z4835 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4993,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1390,(R Z5828 u117 117),Z1390,Z1390⟩,⟨(R Z2425 u48 48),Z6892,(R Z2425 u48 48),(R Z2425 u48 48)⟩,Z3677⟩,⟨⟨(R (R (R Z540 u67 67) u73 73) u76 76),Z5319,(R (R (R Z540 u67 67) u73 73) u76 76),(R (R (R Z540 u67 67) u73 73) u76 76)⟩,⟨(R u1 Z1666 1),Z6184,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u20 Z2685 20),(R Z7069 u80 80),(R u20 Z2685 20),(R u20 Z2685 20)⟩,Z4231⟩,⟨⟨Z908,Z5478,Z908,Z908⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z6492,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7375 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R (R Z4780 u12 12) u76 76) u117 117)⟩,⟨⟨Z1118,(R Z5652 u127 127),Z1118,Z1118⟩,⟨Z2183,Z6751,Z2183,Z2183⟩,⟨Z3412,Z7639,Z3412,Z3412⟩,(R (R Z4853 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z5055 u127 127),(R Z270 u2 2),(R Z270 u2 2)⟩,⟨Z1427,(R Z5872 u127 127),Z1427,Z1427⟩,⟨(R u57 Z2512 57),(R Z6933 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3754⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z5363,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,⟨Z1765,Z6260,Z1765,Z1765⟩,⟨Z2827,Z7104,Z2827,Z2827⟩,(R Z4467 u127 127)⟩,⟨⟨(R u20 Z976 20),Z5509,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1977,Z6568,Z1977,Z1977⟩,⟨(R u121 Z3059 121),Z7491,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4799 u12 12) u76 76)⟩,⟨⟨(R u7 Z1149 7),Z5696,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2233,Z6802,Z2233,Z2233⟩,⟨Z3472,(R Z7732 u116 116),Z3472,Z3472⟩,(R (R Z4871 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z5238,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1496 u94 94),Z6020,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2610 u116 116),Z6978,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3806⟩,⟨⟨Z705,(R Z5411 u127 127),Z705,Z705⟩,⟨Z1821,(R (R Z6344 u80 80) u116 116),Z1821,Z1821⟩,⟨Z2878,Z7152,Z2878,Z2878⟩,(R Z4691 u127 127)⟩,⟨⟨(R u20 Z994 20),(R Z5565 u127 127),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u71 Z2023 71),Z6664,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u64 Z3219 64),Z7524,(R u64 Z3219 64),(R u64 Z3219 64)⟩,(R (R Z4817 u12 12) u76 76)⟩,⟨⟨(R Z1232 u87 87),(R Z5724 u127 127),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨(R u112 Z2274 112),Z6835,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3550,(R Z7801 u116 116),Z3550,Z3550⟩,(R (R Z4895 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4951 u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1339 u94 94),(R Z5788 u127 127),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u126 Z2380 126),(R Z6879 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3641⟩,⟨⟨(R (R Z466 u2 2) u12 12),Z5300,(R (R Z466 u2 2) u12 12),(R (R Z466 u2 2) u12 12)⟩,⟨(R (R Z1605 u87 87) u127 127),(R Z6112 u80 80),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨Z2669,Z7049,Z2669,Z2669⟩,(R (R Z3975 u12 12) u76 76)⟩,⟨⟨(R Z782 u48 48),Z5441,(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1876,Z6436,Z1876,Z1876⟩,⟨(R u121 Z2954 121),(R Z7246 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4749 u12 12) u76 76)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z5624 u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2115 121),Z6734,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3352,Z7596,Z3352,Z3352⟩,(R (R Z4839 u12 12) u76 76)⟩⟩,⟨⟨⟨Z141,(R Z5001 u127 127),Z141,Z141⟩,⟨Z1395,(R Z5836 u127 127),Z1395,Z1395⟩,⟨(R u112 Z2429 112),Z6898,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3710⟩,⟨⟨Z599,(R Z5326 u127 127),Z599,Z599⟩,⟨Z1724,Z6200,Z1724,Z1724⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7075 u80 80),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4251 u127 127)⟩,⟨⟨(R u20 Z922 20),Z5483,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6508,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z3020 57),(R (R Z7421 u80 80) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4784 u12 12) u76 76)⟩,⟨⟨(R Z1126 u94 94),(R Z5662 u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2188,Z6775,Z2188,Z2188⟩,⟨Z3422,(R Z7650 u116 116),Z3422,Z3422⟩,(R (R Z4857 u12 12) u76 76)⟩⟩,⟨⟨⟨Z293,Z5206,Z293,Z293⟩,⟨(R (R Z1445 u76 76) u84 84),Z5968,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2560,(R Z6942 u80 80),Z2560,Z2560⟩,Z3776⟩,⟨⟨Z652,Z5374,Z652,Z652⟩,⟨Z1787,(R Z6288 u116 116),Z1787,Z1787⟩,⟨Z2833,Z7121,Z2833,Z2833⟩,Z4543⟩,⟨⟨(R u20 Z980 20),Z5513,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u7 Z1995 7),Z6588,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3095 u58 58),Z7500,(R Z3095 u58 58),(R Z3095 u58 58)⟩,(R (R Z4803 u12 12) u76 76)⟩,⟨⟨(R u20 Z1193 20),Z5700,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2239,Z6808,Z2239,Z2239⟩,⟨Z3509,(R Z7739 u116 116),Z3509,Z3509⟩,(R (R (R Z4875 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z5256,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1554,Z6036,Z1554,Z1554⟩,⟨Z2619,(R Z6990 u116 116),Z2619,Z2619⟩,Z3824⟩,⟨⟨(R u7 Z714 7),(R Z5417 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1828,Z6360,Z1828,Z1828⟩,⟨(R u104 Z2907 104),Z7160,(R u104 Z2907 104),(R u104 Z2907 104)⟩,Z4723⟩,⟨⟨Z1027,(R (R Z5583 u117 117) u127 127),Z1027,Z1027⟩,⟨(R u112 (R u104 Z2067 104) 112),(R Z6704 u116 116),(R u112 (R u104 Z2067 104) 112),(R u112 (R u104 Z2067 104) 112)⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z7550 u116 116),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩,(R (R (R Z4822 u12 12) u76 76) u117 117)⟩,⟨⟨(R u57 Z1242 57),Z5744,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2282,Z6842,Z2282,Z2282⟩,⟨Z3568,(R Z7817 u116 116),Z3568,Z3568⟩,(R (R (R Z4899 u12 12) u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),(R Z4965 u127 127),(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,⟨Z1358,Z5794,Z1358,Z1358⟩,⟨(R u126 (R u112 Z2388 112) 126),Z6884,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,Z3647⟩,⟨⟨(R u66 Z486 66),(R Z5306 u127 127),(R u66 Z486 66),(R u66 Z486 66)⟩,⟨(R u64 Z1616 64),Z6136,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u20 Z2675 20),Z7055,(R u20 Z2675 20),(R u20 Z2675 20)⟩,(R (R Z4019 u12 12) u76 76)⟩,⟨⟨(R u1 Z817 1),Z5454,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1893,Z6452,Z1893,Z1893⟩,⟨(R u121 Z2958 121),(R Z7293 u80 80),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4771 u12 12) u76 76)⟩,⟨⟨(R (R Z1102 u30 30) u54 54),(R Z5631 u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6739,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3373,Z7614,Z3373,Z3373⟩,(R (R Z4844 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5031,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1401,(R (R Z5859 u117 117) u127 127),Z1401,Z1401⟩,⟨Z2440,Z6919,Z2440,Z2440⟩,Z3719⟩,⟨⟨Z620,Z5344,Z620,Z620⟩,⟨(R Z1736 u2 2),(R Z6228 u116 116),(R Z1736 u2 2),(R Z1736 u2 2)⟩,⟨(R u126 Z2812 126),Z7087,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4303⟩,⟨⟨(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87),(R Z5487 u127 127),(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87),(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87)⟩,⟨(R u104 Z1954 104),(R Z6528 u116 116),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u57 Z3030 57),(R Z7446 u80 80),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4789 u12 12) u76 76)⟩,⟨⟨(R u7 Z1135 7),(R Z5671 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2198,(R Z6785 u80 80),Z2198,Z2198⟩,⟨Z3441,(R Z7676 u116 116),Z3441,Z3441⟩,(R (R Z4862 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z5216,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5984,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6953,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3783⟩,⟨⟨Z663,(R Z5381 u127 127),Z663,Z663⟩,⟨Z1791,(R Z6304 u80 80),Z1791,Z1791⟩,⟨Z2840,Z7128,Z2840,Z2840⟩,Z4583⟩,⟨⟨(R u20 Z984 20),(R Z5520 u127 127),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6604,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7510 u116 116),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩,(R (R Z4808 u12 12) u76 76)⟩,⟨⟨Z1206,Z5705,Z1206,Z1206⟩,⟨Z2245,Z6817,Z2245,Z2245⟩,⟨Z3521,Z7751,Z3521,Z3521⟩,(R (R Z4880 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 Z366 71),(R Z5267 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1566,Z6052,Z1566,Z1566⟩,⟨Z2635,Z7003,Z2635,Z2635⟩,Z3840⟩,⟨⟨(R u7 Z722 7),Z5422,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1838,Z6376,Z1838,Z1838⟩,⟨(R (R Z2926 u116 116) u128 128),Z7169,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,(R (R Z4736 u12 12) u76 76)⟩,⟨⟨Z1047,Z5596,Z1047,Z1047⟩,⟨(R u104 Z2072 104),Z6715,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7572,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩,(R (R Z4826 u12 12) u76 76)⟩,⟨⟨(R u121 Z1274 121),Z5753,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2310,Z6848,Z2310,Z2310⟩,⟨Z3574,(R Z7830 u116 116),Z3574,Z3574⟩,(R (R (R Z4903 u12 12) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),(R Z4975 u117 117),(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,⟨Z1373,(R Z5811 u117 117),Z1373,Z1373⟩,⟨(R u126 Z2394 126),Z6888,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3665⟩,⟨⟨(R Z515 u12 12),(R Z5311 u127 127),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z6168,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨Z2680,Z7064,Z2680,Z2680⟩,(R Z4105 u117 117)⟩,⟨⟨(R u20 Z877 20),Z5464,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R (R Z1919 u69 69) u97 97),Z6472,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u121 Z2962 121),(R Z7300 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4775 u12 12) u76 76)⟩,⟨⟨Z1109,(R Z5648 u117 117),Z1109,Z1109⟩,⟨(R (R Z2162 u46 46) u58 58),Z6745,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3384,(R Z7630 u116 116),Z3384,Z3384⟩,(R (R (R Z4848 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨Z247,(R Z5047 u117 117),Z247,Z247⟩,⟨(R u20 Z1409 20),(R Z5868 u127 127),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u112 (R u104 Z2491 104) 112),Z6925,(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,Z3738⟩,⟨⟨Z628,Z5355,Z628,Z628⟩,⟨(R u66 Z1754 66),Z6244,(R u66 Z1754 66),(R u66 Z1754 66)⟩,⟨(R u126 Z2818 126),(R Z7093 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4363⟩,⟨⟨(R u20 Z972 20),(R Z5502 u127 127),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R u104 Z1962 104),Z6548,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u121 Z3046 121),(R (R Z7472 u80 80) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R (R Z4795 u12 12) u76 76) u117 117)⟩,⟨⟨(R u7 Z1143 7),Z5685,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2222,Z6795,Z2222,Z2222⟩,⟨Z3456,Z7708,Z3456,Z3456⟩,(R (R Z4866 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5222,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1484,Z6000,Z1484,Z1484⟩,⟨Z2596,Z6961,Z2596,Z2596⟩,Z3792⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z5394,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R Z1816 u67 67),(R Z6320 u80 80),(R Z1816 u67 67),(R Z1816 u67 67)⟩,⟨(R (R Z2874 u87 87) u117 117),(R Z7135 u116 116),(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩,Z4643⟩,⟨⟨(R u20 Z988 20),(R Z5550 u127 127),(R u20 Z988 20),(R u20 Z988 20)⟩,⟨(R u71 Z2018 71),Z6644,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3198 126),Z7518,(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R (R (R Z4812 u12 12) u76 76) u127 127)⟩,⟨⟨Z1228,Z5709,Z1228,Z1228⟩,⟨(R (R Z2267 u12 12) u48 48),Z6825,(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨Z3530,(R Z7774 u116 116),Z3530,Z3530⟩,(R (R (R Z4890 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u1 Z392 1),Z5274,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1578,Z6068,Z1578,Z1578⟩,⟨Z2659,(R Z7025 u116 116),Z2659,Z2659⟩,Z3859⟩,⟨⟨(R u71 Z745 71),(R Z5430 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u104 Z1849 104),Z6400,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u57 Z2945 57),Z7184,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4740 u12 12) u76 76)⟩,⟨⟨(R (R (R Z1074 u69 69) u81 81) u117 117),(R Z5607 u127 127),(R (R (R Z1074 u69 69) u81 81) u117 117),(R (R (R Z1074 u69 69) u81 81) u117 117)⟩,⟨(R u104 Z2079 104),Z6720,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨Z3320,(R Z7586 u116 116),Z3320,Z3320⟩,(R (R Z4830 u12 12) u76 76)⟩,⟨⟨(R Z1312 u58 58),Z5766,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6856,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3593,(R Z7842 u116 116),Z3593,Z3593⟩,Z4928⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4936 u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1336 u94 94),(R (R Z5785 u117 117) u127 127),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2345,Z6870,Z2345,Z2345⟩,Z3613⟩,⟨⟨Z459,(R Z5288 u117 117),Z459,Z459⟩,⟨(R (R Z1601 u87 87) u127 127),Z6100,(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨(R Z2664 u116 116),Z7042,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3868⟩,⟨⟨(R Z754 u80 80),Z5435,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1871,Z6416,Z1871,Z1871⟩,⟨(R u121 Z2950 121),Z7217,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4746 u12 12) u76 76)⟩,⟨⟨Z1082,(R Z5616 u127 127),Z1082,Z1082⟩,⟨(R u57 Z2093 57),Z6731,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3326,Z7593,Z3326,Z3326⟩,(R (R Z4836 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4994,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1391,(R Z5831 u127 127),Z1391,Z1391⟩,⟨(R Z2426 u48 48),Z6893,(R Z2426 u48 48),(R Z2426 u48 48)⟩,Z3679⟩,⟨⟨(R (R (R Z541 u67 67) u73 73) u76 76),Z5321,(R (R (R Z541 u67 67) u73 73) u76 76),(R (R (R Z541 u67 67) u73 73) u76 76)⟩,⟨(R u1 Z1672 1),Z6188,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u20 Z2686 20),(R Z7072 u80 80),(R u20 Z2686 20),(R u20 Z2686 20)⟩,(R Z4239 u117 117)⟩,⟨⟨(R u66 Z909 66),Z5479,(R u66 Z909 66),(R u66 Z909 66)⟩,⟨Z1924,Z6496,Z1924,Z1924⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7393 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4781 u12 12) u76 76)⟩,⟨⟨Z1121,Z5655,Z1121,Z1121⟩,⟨Z2185,Z6753,Z2185,Z2185⟩,⟨Z3413,(R Z7641 u116 116),Z3413,Z3413⟩,(R (R Z4854 u12 12) u76 76)⟩⟩,⟨⟨⟨Z287,(R Z5056 u127 127),Z287,Z287⟩,⟨Z1433,Z5956,Z1433,Z1433⟩,⟨(R u57 Z2518 57),(R Z6937 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3756⟩,⟨⟨(R Z649 u69 69),Z5371,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1768,Z6268,Z1768,Z1768⟩,⟨Z2828,(R Z7105 u116 116),Z2828,Z2828⟩,Z4503⟩,⟨⟨(R u20 Z977 20),Z5510,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u7 Z1990 7),Z6572,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3060 121),Z7494,(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R (R Z4800 u12 12) u76 76)⟩,⟨⟨Z1182,(R Z5697 u127 127),Z1182,Z1182⟩,⟨Z2236,(R Z6804 u116 116),Z2236,Z2236⟩,⟨Z3501,Z7733,Z3501,Z3501⟩,(R (R (R Z4872 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5239,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1497 u94 94),(R Z6024 u116 116),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2611,(R Z6980 u116 116),Z2611,Z2611⟩,Z3808⟩,⟨⟨(R u7 Z707 7),(R Z5413 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1822,(R Z6348 u80 80),Z1822,Z1822⟩,⟨(R u64 Z2883 64),Z7155,(R u64 Z2883 64),(R u64 Z2883 64)⟩,(R Z4711 u117 117)⟩,⟨⟨Z1023,(R Z5576 u127 127),Z1023,Z1023⟩,⟨(R u112 (R u104 Z2058 104) 112),(R Z6668 u116 116),(R u112 (R u104 Z2058 104) 112),(R u112 (R u104 Z2058 104) 112)⟩,⟨(R u64 Z3220 64),(R Z7529 u116 116),(R u64 Z3220 64),(R u64 Z3220 64)⟩,(R (R Z4818 u12 12) u76 76)⟩,⟨⟨(R (R Z1233 u84 84) u87 87),Z5730,(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨Z2276,(R Z6837 u116 116),Z2276,Z2276⟩,⟨Z3563,(R Z7806 u116 116),Z3563,Z3563⟩,(R (R Z4896 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4952,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨(R Z1340 u94 94),Z5790,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u126 Z2382 126),Z6880,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3642⟩,⟨⟨(R u66 Z483 66),(R Z5302 u127 127),(R u66 Z483 66),(R u66 Z483 66)⟩,⟨Z1606,Z6116,Z1606,Z1606⟩,⟨(R u20 Z2670 20),Z7050,(R u20 Z2670 20),(R u20 Z2670 20)⟩,(R (R Z3999 u12 12) u76 76)⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R Z5442 u127 127),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨Z1879,Z6440,Z1879,Z1879⟩,⟨(R u121 Z2955 121),Z7248,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R (R Z4750 u12 12) u76 76) u127 127)⟩,⟨⟨(R Z1099 u54 54),(R Z5628 u117 117),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u121 Z2121 121),Z6735,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3353,(R Z7603 u116 116),Z3353,Z3353⟩,(R (R Z4840 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z5020 u127 127),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u20 Z1396 20),(R Z5837 u127 127),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u112 Z2431 112),(R Z6899 u116 116),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3712⟩,⟨⟨Z609,Z5338,Z609,Z609⟩,⟨Z1726,Z6208,Z1726,Z1726⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7078 u80 80),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4271⟩,⟨⟨(R u20 Z926 20),(R Z5484 u117 117),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6512,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z3021 57),(R (R Z7442 u80 80) u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4786 u12 12) u76 76)⟩,⟨⟨(R Z1127 u94 94),Z5663,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2189,(R Z6780 u80 80),Z2189,Z2189⟩,⟨Z3425,Z7654,Z3425,Z3425⟩,(R (R (R Z4858 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z5207 u127 127),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5972 u80 80),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2563,Z6946,Z2563,Z2563⟩,Z3778⟩,⟨⟨Z653,Z5376,Z653,Z653⟩,⟨Z1788,Z6292,Z1788,Z1788⟩,⟨Z2836,Z7122,Z2836,Z2836⟩,Z4547⟩,⟨⟨(R u20 Z981 20),Z5516,(R u20 Z981 20),(R u20 Z981 20)⟩,⟨(R u7 Z1996 7),Z6592,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3118 u116 116) u128 128),Z7503,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,(R (R Z4804 u12 12) u76 76)⟩,⟨⟨(R u20 Z1195 20),(R Z5701 u127 127),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2241,Z6811,Z2241,Z2241⟩,⟨Z3512,Z7745,Z3512,Z3512⟩,(R (R Z4877 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 Z361 71),(R Z5257 u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1557,Z6040,Z1557,Z1557⟩,⟨Z2620,Z6993,Z2620,Z2620⟩,Z3830⟩,⟨⟨(R u7 Z716 7),Z5418,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1832,Z6364,Z1832,Z1832⟩,⟨Z2908,(R Z7161 u116 116),Z2908,Z2908⟩,(R Z4727 u127 127)⟩,⟨⟨Z1032,(R Z5585 u127 127),Z1032,Z1032⟩,⟨(R u104 Z2068 104),Z6708,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z7562 u116 116),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩,(R (R Z4823 u12 12) u76 76)⟩,⟨⟨(R u57 Z1248 57),(R (R Z5749 u117 117) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u112 Z2285 112),Z6845,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3569,(R Z7821 u116 116),Z3569,Z3569⟩,(R (R (R (R Z4900 u12 12) u76 76) u117 117) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z4967,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,⟨Z1363,(R Z5795 u127 127),Z1363,Z1363⟩,⟨(R u126 (R u112 Z2390 112) 126),Z6885,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,Z3653⟩,⟨⟨(R (R Z489 u73 73) u76 76),(R Z5307 u117 117),(R (R Z489 u73 73) u76 76),(R (R Z489 u73 73) u76 76)⟩,⟨Z1623,Z6144,Z1623,Z1623⟩,⟨(R u20 Z2676 20),Z7059,(R u20 Z2676 20),(R u20 Z2676 20)⟩,(R (R Z4031 u12 12) u76 76)⟩,⟨⟨(R u1 Z823 1),Z5461,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1894,Z6456,Z1894,Z1894⟩,⟨(R u121 Z2959 121),(R Z7294 u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4772 u12 12) u76 76)⟩,⟨⟨Z1103,(R Z5642 u127 127),Z1103,Z1103⟩,⟨(R (R Z2159 u46 46) u58 58),Z6741,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3375,Z7615,Z3375,Z3375⟩,(R (R (R Z4845 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5032 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u20 Z1403 20),Z5860,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R Z2453 u127 127),Z6920,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3729⟩,⟨⟨Z621,Z5350,Z621,Z621⟩,⟨Z1749,Z6232,Z1749,Z1749⟩,⟨(R u126 Z2813 126),Z7088,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4307⟩,⟨⟨(R (R (R Z967 u67 67) u81 81) u84 84),Z5496,(R (R (R Z967 u67 67) u81 81) u84 84),(R (R (R Z967 u67 67) u81 81) u84 84)⟩,⟨Z1959,Z6532,Z1959,Z1959⟩,⟨(R u57 Z3031 57),(R (R Z7451 u80 80) u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4790 u12 12) u76 76)⟩,⟨⟨(R u7 Z1137 7),(R Z5679 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2207,(R Z6786 u80 80),Z2207,Z2207⟩,⟨Z3443,(R Z7683 u116 116),Z3443,Z3443⟩,(R (R Z4863 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z317 7),Z5219,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5988,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2584 u58 58),Z6955,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3784⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5382,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z6308 u80 80),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨Z2850,Z7129,Z2850,Z2850⟩,Z4615⟩,⟨⟨(R u20 Z985 20),(R Z5531 u127 127),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6616,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7512,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R (R (R Z4809 u12 12) u76 76) u117 117)⟩,⟨⟨Z1222,(R Z5706 u127 127),Z1222,Z1222⟩,⟨Z2250,Z6819,Z2250,Z2250⟩,⟨Z3522,Z7753,Z3522,Z3522⟩,(R (R Z4881 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u104 (R u71 Z367 71) 104),Z5268,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1568,Z6056,Z1568,Z1568⟩,⟨Z2637,(R Z7014 u116 116),Z2637,Z2637⟩,Z3841⟩,⟨⟨(R u7 Z723 7),Z5423,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1839 u40 40),Z6380,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u57 Z2939 57),(R Z7170 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4737 u12 12) u76 76)⟩,⟨⟨Z1049,(R Z5597 u127 127),Z1049,Z1049⟩,⟨(R u112 (R u104 Z2073 104) 112),(R Z6716 u80 80),(R u112 (R u104 Z2073 104) 112),(R u112 (R u104 Z2073 104) 112)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7578,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩,(R (R Z4827 u12 12) u76 76)⟩,⟨⟨Z1288,Z5759,Z1288,Z1288⟩,⟨(R (R Z2316 u46 46) u61 61),Z6849,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3579,Z7831,Z3579,Z3579⟩,Z4921⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z4983,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,⟨Z1375,(R (R Z5813 u117 117) u127 127),Z1375,Z1375⟩,⟨Z2401,Z6889,Z2401,Z2401⟩,Z3671⟩,⟨⟨(R Z518 u12 12),(R Z5312 u127 127),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z6172,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u20 Z2681 20),Z7065,(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z4115⟩,⟨⟨(R u20 Z879 20),Z5465,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z6480,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R u121 Z2963 121),(R Z7303 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4776 u12 12) u76 76)⟩,⟨⟨Z1112,(R (R Z5649 u117 117) u127 127),Z1112,Z1112⟩,⟨Z2164,(R Z6746 u116 116),Z2164,Z2164⟩,⟨Z3385,Z7631,Z3385,Z3385⟩,(R (R Z4849 u12 12) u76 76)⟩⟩,⟨⟨⟨Z267,(R Z5050 u127 127),Z267,Z267⟩,⟨(R u20 Z1412 20),(R Z5869 u117 117),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R (R u112 (R Z2503 u80 80) 112) u128 128),Z6926,(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R u112 (R Z2503 u80 80) 112) u128 128)⟩,Z3739⟩,⟨⟨Z629,Z5360,Z629,Z629⟩,⟨(R u66 Z1757 66),Z6248,(R u66 Z1757 66),(R u66 Z1757 66)⟩,⟨(R Z2821 u117 117),Z7096,(R Z2821 u117 117),(R Z2821 u117 117)⟩,Z4369⟩,⟨⟨(R u20 Z973 20),(R (R Z5505 u117 117) u127 127),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u104 Z1963 104),Z6560,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z3047 121),(R (R Z7484 u80 80) u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R (R Z4796 u12 12) u76 76)⟩,⟨⟨(R u7 Z1145 7),(R Z5686 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2224,Z6796,Z2224,Z2224⟩,⟨Z3469,(R Z7710 u116 116),Z3469,Z3469⟩,(R (R (R Z4867 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87),Z5227,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87)⟩,⟨Z1485,Z6004,Z1485,Z1485⟩,⟨Z2605,(R Z6969 u116 116),Z2605,Z2605⟩,Z3801⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5395,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R (R Z1817 u67 67) u97 97),(R Z6324 u80 80),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),Z7138,(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩,(R Z4679 u117 117)⟩,⟨⟨(R u20 Z989 20),(R Z5558 u127 127),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u71 Z2019 71),(R Z6648 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3204 126),(R Z7520 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R (R Z4813 u12 12) u76 76)⟩,⟨⟨(R (R Z1229 u84 84) u87 87),Z5715,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u112 Z2269 112),(R Z6827 u116 116),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3531,(R Z7780 u116 116),Z3531,Z3531⟩,(R (R Z4891 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z395 1),Z5275,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1580,Z6076,Z1580,Z1580⟩,⟨(R Z2660 u116 116),(R Z7036 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3861⟩,⟨⟨(R u71 Z746 71),Z5431,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u104 Z1851 104),Z6404,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u57 Z2946 57),(R (R Z7200 u80 80) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4741 u12 12) u76 76)⟩,⟨⟨(R (R (R (R Z1075 u69 69) u81 81) u87 87) u117 117),Z5608,(R (R (R (R Z1075 u69 69) u81 81) u87 87) u117 117),(R (R (R (R Z1075 u69 69) u81 81) u87 87) u117 117)⟩,⟨Z2083,Z6721,Z2083,Z2083⟩,⟨Z3321,Z7588,Z3321,Z3321⟩,(R (R Z4832 u12 12) u76 76)⟩,⟨⟨(R (R Z1313 u30 30) u58 58),(R Z5767 u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2334,Z6859,Z2334,Z2334⟩,⟨Z3594,(R Z7849 u116 116),Z3594,Z3594⟩,Z4929⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4946,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1337 u94 94),Z5786,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2346,(R Z6872 u116 116),Z2346,Z2346⟩,Z3620⟩,⟨⟨(R (R Z461 u2 2) u12 12),Z5290,(R (R Z461 u2 2) u12 12),(R (R Z461 u2 2) u12 12)⟩,⟨(R (R Z1603 u87 87) u127 127),Z6104,(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨Z2665,Z7043,Z2665,Z2665⟩,Z3875⟩,⟨⟨(R Z779 u12 12),Z5438,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1873,Z6424,Z1873,Z1873⟩,⟨(R u121 Z2952 121),Z7220,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R (R Z4747 u12 12) u76 76) u117 117)⟩,⟨⟨Z1088,Z5617,Z1088,Z1088⟩,⟨(R u57 Z2095 57),Z6732,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3339,Z7594,Z3339,Z3339⟩,(R (R (R Z4837 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4999,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1393,(R (R Z5834 u117 117) u127 127),Z1393,Z1393⟩,⟨Z2427,Z6894,Z2427,Z2427⟩,Z3707⟩,⟨⟨(R (R (R Z543 u67 67) u73 73) u76 76),Z5324,(R (R (R Z543 u67 67) u73 73) u76 76),(R (R (R Z543 u67 67) u73 73) u76 76)⟩,⟨Z1712,Z6192,Z1712,Z1712⟩,⟨Z2735,(R Z7073 u80 80),Z2735,Z2735⟩,Z4243⟩,⟨⟨(R u66 Z910 66),(R Z5480 u127 127),(R u66 Z910 66),(R u66 Z910 66)⟩,⟨Z1931,Z6500,Z1931,Z1931⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7412 u80 80),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R (R Z4782 u12 12) u76 76)⟩,⟨⟨(R Z1123 u94 94),(R Z5659 u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2186,Z6757,Z2186,Z2186⟩,⟨Z3415,Z7644,Z3415,Z3415⟩,(R (R (R Z4855 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u66 Z291 66),Z5193,(R u66 Z291 66),(R u66 Z291 66)⟩,⟨(R (R Z1441 u76 76) u84 84),Z5960,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u121 Z2535 121),(R Z6938 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3763⟩,⟨⟨(R (R Z650 u69 69) u73 73),(R Z5372 u127 127),(R (R Z650 u69 69) u73 73),(R (R Z650 u69 69) u73 73)⟩,⟨Z1770,Z6272,Z1770,Z1770⟩,⟨Z2830,Z7111,Z2830,Z2830⟩,Z4531⟩,⟨⟨(R u20 Z978 20),Z5511,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u7 Z1992 7),Z6576,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z3069 u127 127),Z7497,(R Z3069 u127 127),(R Z3069 u127 127)⟩,(R (R Z4801 u12 12) u76 76)⟩,⟨⟨(R u20 Z1183 20),(R Z5698 u117 117),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2237,Z6805,Z2237,Z2237⟩,⟨Z3503,Z7734,Z3503,Z3503⟩,(R (R Z4873 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z5244,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1498 u94 94),Z6028,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2612 u116 116),Z6983,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3809⟩,⟨⟨(R u7 Z710 7),Z5415,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1826,Z6352,Z1826,Z1826⟩,⟨Z2885,(R Z7156 u116 116),Z2885,Z2885⟩,(R Z4715 u117 117)⟩,⟨⟨Z1024,(R Z5577 u117 117),Z1024,Z1024⟩,⟨(R u112 (R u104 Z2061 104) 112),Z6672,(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,⟨(R u64 Z3221 64),Z7540,(R u64 Z3221 64),(R u64 Z3221 64)⟩,(R (R Z4820 u12 12) u76 76)⟩,⟨⟨Z1235,(R Z5731 u127 127),Z1235,Z1235⟩,⟨(R u112 Z2279 112),Z6838,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3564,(R Z7813 u116 116),Z3564,Z3564⟩,(R (R (R Z4897 u12 12) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z4961,(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,⟨Z1341,(R Z5792 u117 117),Z1341,Z1341⟩,⟨(R u126 Z2384 126),(R Z6881 u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3644⟩,⟨⟨(R u66 Z484 66),(R Z5303 u117 117),(R u66 Z484 66),(R u66 Z484 66)⟩,⟨Z1611,Z6120,Z1611,Z1611⟩,⟨Z2672,(R Z7051 u116 116),Z2672,Z2672⟩,(R (R Z4003 u12 12) u76 76)⟩,⟨⟨(R (R Z784 u12 12) u48 48),Z5444,(R (R Z784 u12 12) u48 48),(R (R Z784 u12 12) u48 48)⟩,⟨Z1885,(R Z6444 u116 116),Z1885,Z1885⟩,⟨(R u121 Z2956 121),(R Z7270 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4768 u12 12) u76 76)⟩,⟨⟨(R (R Z1100 u30 30) u54 54),Z5629,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2136,Z6737,Z2136,Z2136⟩,⟨Z3355,Z7608,Z3355,Z3355⟩,(R (R Z4841 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u12 12),Z5021,(R (R Z163 u2 2) u12 12),(R (R Z163 u2 2) u12 12)⟩,⟨Z1398,Z5854,Z1398,Z1398⟩,⟨(R u112 Z2432 112),Z6900,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3713⟩,⟨⟨Z615,Z5340,Z615,Z615⟩,⟨Z1729,Z6212,Z1729,Z1729⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7080 u80 80) u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4291⟩,⟨⟨Z943,Z5485,Z943,Z943⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6520,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z3022 57),(R Z7444 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4787 u12 12) u76 76)⟩,⟨⟨(R Z1128 u94 94),Z5664,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2194,(R Z6782 u80 80),Z2194,Z2194⟩,⟨Z3427,(R Z7665 u116 116),Z3427,Z3427⟩,(R (R Z4859 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5209,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1447,Z5976,Z1447,Z1447⟩,⟨Z2576,Z6950,Z2576,Z2576⟩,Z3780⟩,⟨⟨Z654,Z5379,Z654,Z654⟩,⟨Z1789,(R Z6296 u80 80),Z1789,Z1789⟩,⟨Z2837,Z7125,Z2837,Z2837⟩,(R Z4551 u127 127)⟩,⟨⟨(R u20 Z982 20),(R Z5517 u117 117),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u7 Z1997 7),(R Z6596 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3119 u116 116) u128 128),Z7506,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,(R (R Z4805 u12 12) u76 76)⟩,⟨⟨(R u20 Z1199 20),(R Z5702 u117 117),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2242,Z6814,Z2242,Z2242⟩,⟨Z3515,(R Z7746 u116 116),Z3515,Z3515⟩,(R (R Z4878 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 Z363 71),Z5262,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1560,(R Z6044 u80 80),Z1560,Z1560⟩,⟨Z2623,Z6994,Z2623,Z2623⟩,Z3833⟩,⟨⟨(R u7 Z719 7),Z5419,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1833,Z6368,Z1833,Z1833⟩,⟨(R u104 Z2914 104),Z7167,(R u104 Z2914 104),(R u104 Z2914 104)⟩,(R Z4731 u127 127)⟩,⟨⟨Z1044,Z5590,Z1044,Z1044⟩,⟨(R u112 (R u104 Z2070 104) 112),(R Z6712 u116 116),(R u112 (R u104 Z2070 104) 112),(R u112 (R u104 Z2070 104) 112)⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z7566 u116 116),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩,(R (R Z4824 u12 12) u76 76)⟩,⟨⟨(R u121 Z1265 121),Z5750,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2292 u76 76),(R Z6846 u116 116),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3570,Z7827,Z3570,Z3570⟩,(R (R Z4901 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z4968,(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,⟨Z1365,Z5804,Z1365,Z1365⟩,⟨(R u126 Z2391 126),(R Z6886 u80 80),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3661⟩,⟨⟨Z493,(R (R Z5309 u117 117) u127 127),Z493,Z493⟩,⟨Z1637,Z6148,Z1637,Z1637⟩,⟨Z2678,Z7060,Z2678,Z2678⟩,(R (R (R Z4035 u12 12) u76 76) u117 117)⟩,⟨⟨Z864,Z5462,Z864,Z864⟩,⟨Z1895,Z6460,Z1895,Z1895⟩,⟨(R u121 Z2960 121),(R Z7298 u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4773 u12 12) u76 76)⟩,⟨⟨Z1105,(R Z5646 u127 127),Z1105,Z1105⟩,⟨(R Z2160 u58 58),Z6742,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3376,(R Z7616 u116 116),Z3376,Z3376⟩,(R (R Z4846 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5034,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u20 Z1405 20),(R Z5864 u117 117),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u112 (R u104 Z2482 104) 112),Z6923,(R u112 (R u104 Z2482 104) 112),(R u112 (R u104 Z2482 104) 112)⟩,Z3733⟩,⟨⟨Z623,(R Z5351 u127 127),Z623,Z623⟩,⟨Z1752,(R Z6236 u80 80),Z1752,Z1752⟩,⟨(R u126 Z2815 126),Z7089,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4311 u127 127)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R Z5499 u117 117),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z1960,Z6536,Z1960,Z1960⟩,⟨(R u57 Z3033 57),(R Z7461 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4793 u12 12) u76 76)⟩,⟨⟨(R u7 Z1139 7),(R Z5683 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2210,(R (R Z6791 u80 80) u116 116),Z2210,Z2210⟩,⟨Z3445,(R Z7685 u116 116),Z3445,Z3445⟩,(R (R (R Z4864 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5220,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5992,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6957 u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3786⟩,⟨⟨Z683,Z5387,Z683,Z683⟩,⟨(R (R Z1814 u67 67) u97 97),(R Z6312 u80 80),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨Z2857,Z7130,Z2857,Z2857⟩,(R Z4633 u117 117)⟩,⟨⟨(R u20 Z986 20),Z5534,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6632,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7513,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R (R Z4810 u12 12) u76 76)⟩,⟨⟨Z1223,(R Z5707 u127 127),Z1223,Z1223⟩,⟨Z2256,Z6821,Z2256,Z2256⟩,⟨Z3524,(R Z7757 u116 116),Z3524,Z3524⟩,(R (R (R Z4882 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u104 (R u71 Z370 71) 104),Z5269,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1574,Z6060,Z1574,Z1574⟩,⟨Z2655,(R Z7020 u116 116),Z2655,Z2655⟩,Z3854⟩,⟨⟨(R u7 Z725 7),Z5426,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u104 Z1845 104),Z6392,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u57 Z2940 57),(R Z7172 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4738 u12 12) u76 76)⟩,⟨⟨(R (R (R (R Z1072 u69 69) u81 81) u87 87) u117 117),Z5599,(R (R (R (R Z1072 u69 69) u81 81) u87 87) u117 117),(R (R (R (R Z1072 u69 69) u81 81) u87 87) u117 117)⟩,⟨(R u112 (R u104 Z2074 104) 112),Z6717,(R u112 (R u104 Z2074 104) 112),(R u112 (R u104 Z2074 104) 112)⟩,⟨Z3318,Z7581,Z3318,Z3318⟩,(R (R Z4828 u12 12) u76 76)⟩,⟨⟨(R (R Z1310 u30 30) u58 58),(R Z5760 u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6852,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3589,(R Z7832 u116 116),Z3589,Z3589⟩,Z4922⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),(R Z4987 u117 117),(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,⟨Z1384,(R Z5815 u127 127),Z1384,Z1384⟩,⟨Z2413,Z6890,Z2413,Z2413⟩,Z3674⟩,⟨⟨Z519,Z5314,Z519,Z519⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z6176 u80 80),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R u20 Z2682 20),(R Z7066 u116 116),(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z4191⟩,⟨⟨Z882,(R Z5472 u127 127),Z882,Z882⟩,⟨(R (R Z1921 u69 69) u117 117),Z6484,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R u121 Z2964 121),(R (R Z7305 u80 80) u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4778 u12 12) u76 76)⟩,⟨⟨Z1114,Z5650,Z1114,Z1114⟩,⟨Z2177,Z6748,Z2177,Z2177⟩,⟨Z3386,(R Z7632 u116 116),Z3386,Z3386⟩,(R (R Z4850 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z268 u2 2),(R Z5052 u117 117),(R Z268 u2 2),(R Z268 u2 2)⟩,⟨Z1421,(R (R Z5870 u117 117) u127 127),Z1421,Z1421⟩,⟨Z2507,Z6928,Z2507,Z2507⟩,Z3750⟩,⟨⟨Z635,Z5361,Z635,Z635⟩,⟨(R u66 Z1758 66),Z6252,(R u66 Z1758 66),(R u66 Z1758 66)⟩,⟨Z2825,Z7097,Z2825,Z2825⟩,Z4411⟩,⟨⟨(R u20 Z974 20),(R Z5507 u127 127),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u104 Z1966 104),(R Z6562 u116 116),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u121 Z3048 121),(R (R Z7488 u80 80) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4797 u12 12) u76 76)⟩,⟨⟨(R u7 Z1146 7),Z5693,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2226,Z6798,Z2226,Z2226⟩,⟨Z3470,(R Z7716 u116 116),Z3470,Z3470⟩,(R (R Z4868 u12 12) u76 76)⟩⟩,⟨⟨⟨Z334,(R Z5231 u117 117),Z334,Z334⟩,⟨Z1487,Z6008,Z1487,Z1487⟩,⟨(R Z2607 u116 116),Z6973,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3803⟩,⟨⟨(R Z703 u94 94),(R Z5396 u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1818,(R Z6328 u80 80),Z1818,Z1818⟩,⟨(R (R Z2876 u87 87) u127 127),(R Z7143 u116 116),(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,Z4683⟩,⟨⟨(R u20 Z990 20),Z5561,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u71 Z2021 71),Z6652,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3207 126),Z7521,(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R (R Z4814 u12 12) u76 76)⟩,⟨⟨(R (R Z1230 u84 84) u87 87),(R Z5716 u127 127),(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨Z2271,Z6829,Z2271,Z2271⟩,⟨Z3533,Z7799,Z3533,Z3533⟩,(R (R Z4892 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z398 1),(R Z5276 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1582,Z6080,Z1582,Z1582⟩,⟨(R Z2661 u116 116),Z7037,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3862⟩,⟨⟨(R u71 Z748 71),Z5432,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u104 Z1855 104),Z6408,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u57 Z2947 57),Z7202,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4742 u12 12) u76 76)⟩,⟨⟨Z1076,Z5609,Z1076,Z1076⟩,⟨(R u57 Z2086 57),Z6723,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3322,Z7589,Z3322,Z3322⟩,(R (R Z4833 u12 12) u76 76)⟩,⟨⟨(R (R Z1314 u30 30) u58 58),(R Z5778 u127 127),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2336,(R Z6861 u116 116),Z2336,Z2336⟩,⟨Z3596,(R Z7851 u116 116),Z3596,Z3596⟩,Z4931⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26489 ok26489)
