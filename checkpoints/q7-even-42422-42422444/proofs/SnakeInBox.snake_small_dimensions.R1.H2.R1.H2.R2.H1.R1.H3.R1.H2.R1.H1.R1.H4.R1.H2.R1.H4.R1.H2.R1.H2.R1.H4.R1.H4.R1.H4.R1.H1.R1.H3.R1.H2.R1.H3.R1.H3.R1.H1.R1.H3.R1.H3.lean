import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s12491 : Store4 := (node (node (node (node (node (lf 155659) (lf 990912328639266970) (lf 774704901304713244) (lf 981902372954128470)) (node (lf 15436529831) (lf 1958125) (lf 8043735273822407524396) (lf 828753594659684384)) (node (lf 16644513974) (lf 3408169) (lf 954863182198341686) (lf 16644513974)) (node (lf 1513262256791076936) (lf 3375481) (lf 1117004865827602496) (lf 1513262256791076936))) (node (node (lf 29139004497941) (lf 6510223393) (lf 85766739329052) (lf 1117021358502264928)) (node (lf 1933485) (lf 2007253) (lf 100060390408244) (lf 972886377069330468)) (node (lf 55531042021443) (lf 3350935) (lf 981884780768084022) (lf 55531042021443)) (node (lf 134155184308437) (lf 85768349646872) (lf 136347495694400) (lf 134155184308437))) (node (node (lf 1269787) (lf 13208400238163494748198) (lf 8043744272225569259548) (lf 118753161543692)) (node (lf 1387137825643986964) (lf 1693419988264353848) (lf 126450682822708) (lf 909828285167910968)) (node (lf 12101460473106039095364) (lf 3473749) (lf 963872580610621498) (lf 12101460473106039095364)) (node (lf 66526426882133) (lf 126450682724376) (lf 1117010363385823304) (lf 66526426882133))) (node (node (lf 2080595991) (lf 1071986469458690218) (lf 837764092986343468) (lf 2416181268)) (node (lf 35737953558553) (lf 3178765) (lf 1117010363385823284) (lf 35737953558553)) (node (lf 1495237412451287052) (lf 3359079) (lf 9150639005135377612858) (lf 1495237412451287052)) (node (lf 66526963769369) (lf 136347495432216) (lf 1053954470105055308) (lf 66526963769369)))) (node (node (node (lf 188423) (lf 14832853149) (lf 85766202359836) (lf 9150611998930776129622)) (node (lf 162731479318564) (lf 679987) (lf 8412679162496524402732) (lf 91264834125860)) (node (lf 1414162721943142426) (lf 3522861) (lf 1035927976698970166) (lf 1414162721943142426)) (node (lf 14430150867) (lf 3187075) (lf 1053958868151468096) (lf 14430150867))) (node (node (lf 10182836931263069331474) (lf 15772459235) (lf 1116978477548437532) (lf 82464848642060)) (node (lf 3288719405) (lf 7986798679) (lf 1116992771199516724) (lf 828753595062485030)) (node (lf 55531042086981) (lf 3293511) (lf 1053942375477149750) (lf 55531042086981)) (node (lf 122610110881991) (lf 94562832187416) (lf 1053968763756265536) (lf 122610110881991))) (node (node (lf 14631010459) (lf 16577781959) (lf 9150611967044938924060) (lf 84667764260876)) (node (lf 93696104703966975552176150) (lf 2007261) (lf 119852807815220) (lf 93696104703966975552176150)) (node (lf 99739700883462732043010058) (lf 3359067) (lf 1035930175722291258) (lf 99739700883462732043010058)) (node (lf 53332287348761) (lf 1116992771199516696) (lf 126450683084872) (lf 53332287348761))) (node (node (lf 53330676293661) (lf 15906726093) (lf 954857684640202796) (lf 5368971284)) (node (lf 66524279136281) (lf 3211535) (lf 1117012562409111604) (lf 66524279136281)) (node (lf 129757137707210) (lf 3359083) (lf 119852807815232) (lf 129757137707210)) (node (lf 14564376788) (lf 128649974579224) (lf 9150639015030982262860) (lf 14564376788)))) (node (node (node (lf 221195) (lf 995415378645057692) (lf 1026906483658752028) (lf 9150612001129799385178)) (node (lf 129205167038635) (lf 2023651) (lf 9150566939844758159404) (lf 118753161773092)) (node (lf 12550750362) (lf 3473717) (lf 1116992771199664182) (lf 12550750362)) (node (lf 1744981) (lf 6442647559) (lf 1026938369496236096) (lf 1744981))) (node (node (lf 84023517546408279781031942) (lf 195719848542244) (lf 85768350007324) (lf 91262015406092)) (node (lf 3959857203) (lf 16712130791) (lf 1116994970222805044) (lf 828753596270444582)) (node (lf 1753287) (lf 3457357) (lf 102259413745722) (lf 1753287)) (node (lf 118211661586583) (lf 4295393304) (lf 1053954470104891464) (lf 118211661586583))) (node (node (lf 15944730714125) (lf 2040037) (lf 981879282806980652) (lf 118753161641996)) (node (lf 1107986675685179542) (lf 2015470) (lf 112156629106740) (lf 1107986675685179542)) (node (lf 128657491853515) (lf 3318163) (lf 8043735281518988918842) (lf 128657491853515)) (node (lf 53332287332425) (lf 112155286831128) (lf 1117019159478976584) (lf 53332287332425))) (node (node (lf 10625756967207516225560) (lf 1941677) (lf 1116987273641459756) (lf 828744798566613014)) (node (lf 3825639449) (lf 3227927) (lf 136347495694388) (lf 3825639449)) (node (lf 5436465223) (lf 3309935) (lf 128649974579264) (lf 5436465223)) (node (lf 1558297154224209946) (lf 116554675683352) (lf 9150566961834990714964) (lf 1558297154224209946)))) (node (node (node (lf 1207006484530044938) (lf 14967070935) (lf 819740900531290140) (lf 1053967664244621408)) (node (lf 24741897609229) (lf 1728691) (lf 1116987273641721900) (lf 111055641018404)) (node (lf 35737953509409) (lf 3359035) (lf 954863183003811894) (lf 35737953509409)) (node (lf 1531272257522401300) (lf 6443040775) (lf 1053962166686400576) (lf 1531272257522401300))) (node (node (lf 48930482233367) (lf 134156258156770) (lf 8043699236229295472668) (lf 4563566604)) (node (lf 12483739827) (lf 2023639) (lf 117653516058676) (lf 7969885243834116915238)) (node (lf 44535120453701) (lf 3342673) (lf 1026922976333267002) (lf 44535120453701)) (node (lf 9076798001593970114710) (lf 117653515960344) (lf 1053958868151468104) (lf 9076798001593970114710))) (node (node (lf 1802397) (lf 1630363545429098538) (lf 819749695013699628) (lf 101160438923276)) (node (lf 3825655861) (lf 991297) (lf 981901273039798324) (lf 3825655861)) (node (lf 44535388921869) (lf 3424613) (lf 1026922976333529146) (lf 44535388921869)) (node (lf 48933972287513) (lf 6442975256) (lf 9150548943038434689100) (lf 48933972287513))) (node (node (lf 55528894341157) (lf 61030076833871) (lf 918828888426643500) (lf 84667764310042)) (node (lf 8120705081) (lf 3178785) (lf 837769592691966006) (lf 8120705081)) (node (lf 53331750395977) (lf 3424627) (lf 112156629106752) (lf 53331750395977)) (node (lf 122610245066907) (lf 125351037239320) (lf 1117009263874277460) (lf 122610245066907))))) (node (node (node (node (lf 286731) (lf 999919527894007962) (lf 774704902646890524) (lf 9150566962934502342742)) (node (lf 15436529831) (lf 1949932) (lf 954857685445673004) (lf 891813885987192864)) (node (lf 16644513974) (lf 3457321) (lf 981884780365217846) (lf 16644513974)) (node (lf 5839167571) (lf 3408249) (lf 981901273039798336) (lf 5839167571))) (node (node (lf 46731190542357) (lf 6913040483) (lf 954848888547180572) (lf 9150639028225121796196)) (node (lf 3288719399) (lf 2023543) (lf 918834384642424884) (lf 118753162035236)) (node (lf 46734412161093) (lf 3547567) (lf 9150566945342316298294) (lf 46734412161093)) (node (lf 1761367) (lf 1116978477548142616) (lf 1035953265466703936) (lf 1761367))) (node (node (lf 50031738724379) (lf 15504007367) (lf 981870487116922908) (lf 122052099080204)) (node (lf 1387139475112755220) (lf 16711884985) (lf 128649974513716) (lf 1387139475112755220)) (node (lf 1477229061658452036) (lf 3490133) (lf 981886979388538938) (lf 1477229061658452036)) (node (lf 48934106603545) (lf 136347495333912) (lf 119853210615880) (lf 48934106603545))) (node (node (lf 4228112407) (lf 1071986469458493610) (lf 837764095133827116) (lf 3221487636)) (node (lf 66524816023607) (lf 3260685) (lf 119853210615860) (lf 66524816023607)) (node (lf 1495239061920055308) (lf 3408231) (lf 112155286896704) (lf 1495239061920055308)) (node (lf 66526426767385) (lf 117653516124184) (lf 1117004865827766348) (lf 66526426767385)))) (node (node (node (lf 319495) (lf 14832804045) (lf 85766739230748) (lf 9150639020528540401750)) (node (lf 162731479400484) (lf 1666396739890462770) (lf 9150548925446248644652) (lf 101158828245028)) (node (lf 102816351084699) (lf 3375413) (lf 1116992771199598646) (lf 102816351084699)) (node (lf 14698586323) (lf 3219847) (lf 1117009263874179136) (lf 14698586323))) (node (node (lf 47832447000599) (lf 128658297356515) (lf 918820090991411228) (lf 84664140333068)) (node (lf 4362477613) (lf 7986798647) (lf 102258876825652) (lf 828753595465138214)) (node (lf 56630687899719) (lf 3408201) (lf 1116992771199860790) (lf 56630687899719)) (node (lf 122610110881943) (lf 981879282806915096) (lf 1117019159478976576) (lf 122610110881943))) (node (node (lf 1286173) (lf 15503777959) (lf 94562295382060) (lf 972862187813158924)) (node (lf 101717107957911) (lf 1941725) (lf 6443040820) (lf 101717107957911)) (node (lf 129207314784459) (lf 3440987) (lf 1053944574500208698) (lf 129207314784459)) (node (lf 66526426882121) (lf 981886979388424216) (lf 128649974775880) (lf 66526426882121))) (node (node (lf 53330676293657) (lf 15906726061) (lf 981879282807078956) (lf 118753161642004)) (node (lf 4362543157) (lf 3244303) (lf 125351037239348) (lf 4362543157)) (node (lf 129757137707210) (lf 3441003) (lf 6443040832) (lf 129757137707210)) (node (lf 1794139) (lf 136347495497752) (lf 963886874932985940) (lf 1794139)))) (node (node (node (lf 614411) (lf 1826911) (lf 1116978477548339228) (lf 9150621008329054142554)) (node (lf 15704883371) (lf 2023635) (lf 1026915279752134700) (lf 909828284765110308)) (node (lf 102816283967642) (lf 3506485) (lf 918834385984782390) (lf 102816283967642)) (node (lf 1531272257522516036) (lf 6442647563) (lf 119853210615872) (lf 1531272257522516036))) (node (node (lf 1491095) (lf 1603336999258325028) (lf 1026906483658915868) (lf 3221389324)) (node (lf 3959873587) (lf 16712130775) (lf 4832362548) (lf 7969822193439333613606)) (node (lf 1884359) (lf 3490125) (lf 918836583665762362) (lf 1884359)) (node (lf 122609976533143) (lf 4832264216) (lf 1117004865827602504) (lf 122609976533143))) (node (node (lf 18143888187405) (lf 16644882660) (lf 94564442865708) (lf 828753594659684364)) (node (lf 1107986125593821334) (lf 2015454) (lf 1026932871938015284) (lf 1107986125593821334)) (node (lf 15705260235) (lf 3514795) (lf 954865382027067450) (lf 15705260235)) (node (lf 66526963769429) (lf 116553870213144) (lf 1117021358502264904) (lf 66526963769429))) (node (node (lf 3557138469) (lf 15906676941) (lf 963864884029227052) (lf 6789149499130388987926)) (node (lf 8120639541) (lf 3277079) (lf 1117018059967332404) (lf 8120639541)) (node (lf 6376005711) (lf 3482023) (lf 136347495497792) (lf 6376005711)) (node (lf 1558295504352788506) (lf 1117009263874179096) (lf 1026937269984690260) (lf 1558295504352788506)))) (node (node (node (lf 647199) (lf 14967062742) (lf 9150404801462079504412) (lf 1117018059967332448)) (node (lf 26941055082509) (lf 1108019663920054450) (lf 9150611975841031946284) (lf 5369266212)) (node (lf 4765294659) (lf 3440955) (lf 9150539923744552026166) (lf 4765294659)) (node (lf 1098999269854716114) (lf 85765396856856) (lf 1117012562409111616) (lf 1098999269854716114))) (node (node (lf 48932092911641) (lf 1892455) (lf 8043735265026314502172) (lf 108856348934156)) (node (lf 1387139475112869924) (lf 2023607) (lf 119852807749684) (lf 909828284765208632)) (node (lf 48933166964805) (lf 3375445) (lf 1035930175722225722) (lf 48933166964805)) (node (lf 1777753) (lf 119852807651352) (lf 1117009263874179144) (lf 1777753))) (node (node (lf 2214846487) (lf 1630361895557480490) (lf 7527091331768779194412) (lf 891797393312530452)) (node (lf 31339772813337) (lf 794689) (lf 116554675683380) (lf 31339772813337)) (node (lf 42336231399437) (lf 3457381) (lf 1035930175722487866) (lf 42336231399437)) (node (lf 66526426865689) (lf 125351036977176) (lf 981896875395989580) (lf 66526426865689))) (node (node (lf 6912663591) (lf 13503516619794991923246) (lf 8412634126500250615852) (lf 972862187813208090)) (node (lf 8120639513) (lf 3277089) (lf 9150422830154240180278) (lf 8120639513)) (node (lf 12396644407632502292552) (lf 3506547) (lf 1026932871938015296) (lf 12396644407632502292552)) (node (lf 122610245001371) (lf 136347495694360) (lf 9150611997831264501844) (lf 122610245001371))))) (node (node (node (node (lf 286739) (lf 14832853205) (lf 8412490002516081475612) (lf 1053959967663194198)) (node (lf 3288653861) (lf 811091) (lf 9150539918246993887276) (lf 111055641018400)) (node (lf 2031801) (lf 3522857) (lf 100062001102902) (lf 2031801)) (node (lf 6107603027) (lf 3449251) (lf 116554675683392) (lf 6107603027))) (node (node (lf 46732801155093) (lf 7181475939) (lf 981870486714056732) (lf 16441835532)) (node (lf 4228259887) (lf 8121147479) (lf 981884780365135924) (lf 765703200681836582)) (node (lf 55530505183301) (lf 3227975) (lf 1026920777310273590) (lf 55530505183301)) (node (lf 103367511432038939215151126) (lf 94561490010136) (lf 1053967664244621376) (lf 103367511432038939215151126))) (node (node (lf 120409073885339) (lf 16040911047) (lf 8486484144393913319452) (lf 130849265844236)) (node (lf 1499191) (lf 1121531563521802424) (lf 136347495432244) (lf 1499191)) (node (lf 1663051) (lf 3539285) (lf 102261024423994) (lf 1663051)) (node (lf 53332287348809) (lf 100059853537304) (lf 1053962166686400584) (lf 53332287348809))) (node (node (lf 35736342732825) (lf 1941739) (lf 9150422824656682041388) (lf 101158828113940)) (node (lf 3825655833) (lf 3326221) (lf 1026940568519524404) (lf 3825655833)) (node (lf 14765629642) (lf 3424615) (lf 116553870278720) (lf 14765629642)) (node (lf 136903762043093) (lf 6443040792) (lf 8486529206778466173004) (lf 136903762043093)))) (node (node (node (lf 581639) (lf 14832803997) (lf 981870486713958428) (lf 1026940568519573594)) (node (lf 1400875) (lf 2023669) (lf 981879283209945132) (lf 108856349163556)) (node (lf 12550815914) (lf 3391797) (lf 100062001168438) (lf 12550815914)) (node (lf 14698602707) (lf 3416479) (lf 981902372551442496) (lf 14698602707))) (node (node (lf 47832446984211) (lf 1876069) (lf 963856087936204828) (lf 2147647500)) (node (lf 1466419) (lf 7986667575) (lf 102259413696564) (lf 7305739406784581795878)) (node (lf 98530627489893313900199942) (lf 3490121) (lf 9150611981338590085174) (lf 98530627489893313900199942)) (node (lf 119311441649815) (lf 94564442800152) (lf 1117021358502264896) (lf 119311441649815))) (node (node (lf 18143888236565) (lf 1892581) (lf 94562832252972) (lf 108856349032460)) (node (lf 828762948696850582) (lf 16376496348) (lf 125351037042740) (lf 828762948696850582)) (node (lf 14631403723) (lf 3473755) (lf 1116994970222919738) (lf 14631403723)) (node (lf 48934106505241) (lf 102261024309272) (lf 136347495694408) (lf 48934106505241))) (node (node (lf 10625756950164884652056) (lf 1941733) (lf 94564442964012) (lf 828753594659684372)) (node (lf 35737953542169) (lf 3260687) (lf 126450683084852) (lf 35737953542169)) (node (lf 15839494349) (lf 3457387) (lf 125351037042752) (lf 15839494349)) (node (lf 1558297154224275530) (lf 1117004865827602456) (lf 9150548947436481200212) (lf 1558297154224275530)))) (node (node (node (lf 42334217805837) (lf 53332690034775) (lf 819740898383806492) (lf 9150639022727563657306)) (node (lf 128655344107691) (lf 2023603) (lf 1035922479141093420) (lf 101160438923300)) (node (lf 96111964126363120197550110) (lf 3522869) (lf 8412634131997808754742) (lf 96111964126363120197550110)) (node (lf 1531272257522515988) (lf 136347495333895) (lf 1026940568519524416) (lf 1531272257522515988))) (node (node (lf 1753239) (lf 1603336999258325028) (lf 1035913683047874588) (lf 101158828015628)) (node (lf 3691405347) (lf 16712130743) (lf 112155286831156) (lf 8191183122324250886182)) (node (lf 15436792007) (lf 3178833) (lf 963872580610555962) (lf 15436792007)) (node (lf 9076798002144061571270) (lf 112155286732824) (lf 116554675683400) (lf 9076798002144061571270))) (node (node (lf 1279039888305635348) (lf 1925227) (lf 1116987273641361452) (lf 101159633616908)) (node (lf 1515577) (lf 1949918) (lf 1035940071326974004) (lf 1515577)) (node (lf 1679437) (lf 3375461) (lf 963872581281824826) (lf 1679437)) (node (lf 53332287332377) (lf 117653516058648) (lf 954875277631717452) (lf 53332287332377))) (node (node (lf 6778363941) (lf 15906480301) (lf 94564443029548) (lf 7453232285785140805654)) (node (lf 66524279119897) (lf 3408153) (lf 1117021358502264884) (lf 66524279119897)) (node (lf 7449747535) (lf 3359091) (lf 954875276826345536) (lf 7449747535)) (node (lf 122610379350171) (lf 981902372551442456) (lf 1035944469373648980) (lf 122610379350171)))) (node (node (node (lf 9961593105864873558022) (lf 53332689952801) (lf 837755297430192156) (lf 1053968763756265568)) (node (lf 1351106279510458404) (lf 2040053) (lf 9150638997438796218412) (lf 118753161936932)) (node (lf 5033730115) (lf 3473723) (lf 963870382258569270) (lf 5033730115)) (node (lf 134154915848402) (lf 85766202163224) (lf 125351037239360) (lf 134154915848402))) (node (node (lf 84628054252200188107210772) (lf 13208400242012121219142) (lf 954848889352650780) (lf 111055640625164)) (node (lf 1387139475112869908) (lf 16577650871) (lf 6442975284) (lf 101160439021624)) (node (lf 48933703852103) (lf 3391829) (lf 918836583665827898) (lf 48933703852103)) (node (lf 53332287348821) (lf 6442876952) (lf 117654187327560) (lf 53332287348821))) (node (node (lf 4228128799) (lf 131407411962027) (lf 819749696624312364) (lf 84667764260884)) (node (lf 66524279136309) (lf 3260675) (lf 1117009263874179124) (lf 66524279136309)) (node (lf 44535388872717) (lf 3506533) (lf 1116994970223116346) (lf 44535388872717)) (node (lf 66526963769417) (lf 126450682822680) (lf 1026932871938179148) (lf 66526963769417))) (node (node (lf 88859811120685952352403462) (lf 1958123) (lf 8486421102795223040044) (lf 101158828146720)) (node (lf 1515702) (lf 3227943) (lf 100060390490166) (lf 1515702)) (node (lf 1513254010252525640) (lf 3539315) (lf 1035940071326974016) (lf 1513254010252525640)) (node (lf 999920078253867210) (lf 1117018059967332376) (lf 9150621005030519259220) (lf 999920078253867210))))) (node (node (node (node (lf 9518817198302440800262) (lf 14832853197) (lf 9150359765465805717532) (lf 1117010363385905238)) (node (lf 1333096279248781348) (lf 811059) (lf 963864884700430380) (lf 828753594659684388)) (node (lf 1531963) (lf 3457325) (lf 1026920777310011446) (lf 1531963)) (node (lf 6107619411) (lf 3506553) (lf 1026937269984591936) (lf 6107619411))) (node (node (lf 46732801187861) (lf 7181492323) (lf 85768349941788) (lf 16441966612)) (node (lf 7449485359) (lf 8121147447) (lf 100062001020980) (lf 828753594659766310)) (node (lf 55531042054213) (lf 3260743) (lf 1035927976699232310) (lf 55531042054213)) (node (lf 122610110882003) (lf 94562295316504) (lf 1117018059967332416) (lf 122610110882003))) (node (node (lf 12483526811) (lf 16040911015) (lf 1116978477548699676) (lf 891797393312530444)) (node (lf 34638307581975) (lf 2007277) (lf 116553870278708) (lf 34638307581975)) (node (lf 58829979623499) (lf 3424599) (lf 1026922976333332538) (lf 58829979623499)) (node (lf 66526963769431) (lf 100062001020952) (lf 125351037239368) (lf 66526963769431))) (node (node (lf 53328528777241) (lf 15906726117) (lf 94562832351276) (lf 108856349032468)) (node (lf 8120639543) (lf 3162383) (lf 1035947767908483124) (lf 8120639543)) (node (lf 15839371466) (lf 3457383) (lf 117653516124224) (lf 15839371466)) (node (lf 136354006221012) (lf 125351037042712) (lf 9150621000632472748108) (lf 136354006221012)))) (node (node (node (lf 106507) (lf 14832738461) (lf 85768349843484) (lf 1117012562409160794)) (node (lf 58827831877675) (lf 2007219) (lf 8486484153190006341676) (lf 111055640854564)) (node (lf 12550815898) (lf 3424565) (lf 1026920777310076982) (lf 12550815898)) (node (lf 119861130461395) (lf 3383707) (lf 117654187327552) (lf 119861130461395))) (node (node (lf 84023517438318590189256710) (lf 195719848542276) (lf 981870486714122268) (lf 2416082956)) (node (lf 3691421747) (lf 2040055) (lf 102261024309300) (lf 7453313359374526644262)) (node (lf 98531217785703672605851654) (lf 3195211) (lf 9150639002936354357302) (lf 98531217785703672605851654)) (node (lf 122609976631447) (lf 100059182432280) (lf 112156629106760) (lf 122609976631447))) (node (node (lf 18143888236557) (lf 2040039) (lf 918828887084269612) (lf 5368971276)) (node (lf 1107986675685277862) (lf 16510730462) (lf 136347495497780) (lf 1107986675685277862)) (node (lf 15705145547) (lf 3277151) (lf 918836585008037946) (lf 15705145547)) (node (lf 66526426882073) (lf 4832362520) (lf 1053968763756265544) (lf 66526426882073))) (node (node (lf 10625756967207516225564) (lf 1941709) (lf 1026915279751872556) (lf 747680004065984534)) (node (lf 66524816023605) (lf 3277077) (lf 128649974775860) (lf 66524816023605)) (node (lf 5436465227) (lf 3285391) (lf 126450682888256) (lf 5436465227)) (node (lf 1558297154224275482) (lf 981901273039798296) (lf 981901273442500692) (lf 1558297154224275482)))) (node (node (node (lf 1207006483456303114) (lf 105784551419033653416149022) (lf 819740898920677404) (lf 1035953265466703968)) (node (lf 1417261) (lf 1859763) (lf 1053936877919010860) (lf 108856349327396)) (node (lf 35738356162593) (lf 3359031) (lf 9150503894947532996662) (lf 35738356162593)) (node (lf 1531270608053633044) (lf 136347495333899) (lf 1035947767908483136) (lf 1531270608053633044))) (node (node (lf 14362787991) (lf 195719848296484) (lf 1053928081825792028) (lf 4160913420)) (node (lf 12550856883) (lf 2023655) (lf 116553870213172) (lf 8781478932684030279718)) (node (lf 15436792007) (lf 3244369) (lf 102261024358458) (lf 15436792007)) (node (lf 9076770979996205891734) (lf 116553870114840) (lf 1026937269984591944) (lf 9076770979996205891734))) (node (node (lf 14765236378) (lf 1630363545429098570) (lf 819749694476828716) (lf 909828284765110284)) (node (lf 35737953558581) (lf 991329) (lf 1117004865827602484) (lf 35737953558581)) (node (lf 44535388921925) (lf 3391845) (lf 9150548933142830039098) (lf 44535388921925)) (node (lf 66526426865737) (lf 119852807749656) (lf 963882476886474828) (lf 66526426865737))) (node (node (lf 6778429477) (lf 1957999) (lf 1116987273641525292) (lf 891797393312579610)) (node (lf 4362543129) (lf 3440925) (lf 837769591081353270) (lf 4362543129)) (node (lf 5302214727) (lf 3391859) (lf 981896874993221696) (lf 5302214727)) (node (lf 121510733373595) (lf 1117010363385823256) (lf 1053958868151566420) (lf 121510733373595)))) (node (node (node (lf 1812127763) (lf 53332287299617) (lf 837755299040804892) (lf 1117019159478976608)) (node (lf 1351106279510409228) (lf 2007269) (lf 100059853537332) (lf 108857020432420)) (node (lf 5033746499) (lf 3277119) (lf 9150548930943806783542) (lf 5033746499)) (node (lf 134155184283858) (lf 85766739034136) (lf 128649974775872) (lf 134155184283858))) (node (node (lf 10330573028833030774804) (lf 13208400242012121219110) (lf 9150539909450900865052) (lf 5368872972)) (node (lf 11363446580124630417428) (lf 2039929) (lf 125351036977204) (lf 7969885253729721565240)) (node (lf 48933703852101) (lf 3424597) (lf 954865381221662778) (lf 48933703852101)) (node (lf 48934106603593) (lf 125351036878872) (lf 1026938369496236104) (lf 48934106603593))) (node (node (lf 6375612447) (lf 1071986469458690250) (lf 9150404810258172526636) (lf 972862187813158932)) (node (lf 4362543159) (lf 3383707) (lf 117654187327540) (lf 4362543159)) (node (lf 1495239061920104516) (lf 3539301) (lf 9150611983537613340730) (lf 1495239061920104516)) (node (lf 53332287234073) (lf 128649974513688) (lf 1035940071327137868) (lf 53332287234073))) (node (node (lf 1884327) (lf 1958119) (lf 9150503889449974857772) (lf 118753161674784)) (node (lf 16644513974) (lf 3260711) (lf 918834384642506806) (lf 16644513974)) (node (lf 1513262256791076940) (lf 3252619) (lf 1053954470104891456) (lf 1513262256791076940)) (node (lf 999920078253867162) (lf 1117021358502264856) (lf 9150639019429028773972) (lf 999920078253867162))))))
set_option maxRecDepth 524288 in
private def p12491 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1e4e3c9835c8f6f04a411747b3844e1eca3dac31106b61c1a3d9c2ab05b91ec622f80790e251ebe1b583230e2903a607483b08f5b02bc05d47ab8a561e7c24c47878f0e03023d4c0f1074d1e9e034806507791e9615782ce8f3301e4057879906221e8e06c80ba8f4302bc06b80ba8f3308943cc479f815e035c03c80ba8f3b0d6c3a5479b815e037405d479986b608c2213c2d705b2109a3cbc35d06be0c541a180c10f2b0a240cb4793868606623c7c4dd05ae136a3bcc78f05ae1de23b8c58105b6178a0fbc77105a607dc14a810e849304a412447258e4a0b4a3c8c58b0ef91e3e2d682db0c411e2e3c5878d85ae0b6425e478b89e20b6c262478986860d723c3c28903291dae075876b0329104611284108dbf06140f986df03251e16013802507391876111861c8dcf043c14a82d286331b9c18c837e8f070d641b5825a8f03049c369477f81ae1caa3bec5f905b216123bdc5cd05b215aa3bcc2d90b3d1dde3b581988b170b6c16b858a8eeb07440de85668ee701ac1cd45c1855e0b4a0e9c1d103a606f42e04771859a0a34169476f83a606f4270476d83a607541e1411d82de047237cc2090df1097612e80928e4b0a54086467b816e033a328c0250e49104603b8230880b0d5c18041b58572063410c81b483ff08640ff416982521c420a4c1690ca219ea08ec11d02ae0522200c2450265073e0e7840100ee10120e7c07300ea10420e1c1c30392073c2fc464b830a064a0b4c053009a192a04dc20702d1006604d80188ed70d1418a80c28cef1cbc11b4273853e09cc365438185820b741c0464d861a030a323c6470cee0144326464780a601343234735853e1cd2030c14b04bd007e030801e8ed301dc1bf476780f208da3b2c223045d1d8e01281988ec30c5c05d46ff80ee0bce37f87068063002c17980308ebf0824166475d804a1bac18983430e49045602e81148eb702dc087475985760b423abc36906991d561b0830a8ea700d4069475185020d223a7c27f056e0b3a05fc12703320d041a2835b062a08d414380be8e9b049c3a5c225045d1d2615d82d28373063409981b88e8f0494117474586660d72380c2250e02095a3a1c22506aa0d8412b4741844a1cfe11886ff8dfe0d7a39ec20b05420dba371c2b70dc51cee03a82368e730dd439bc34303251cd613682cc8e6709dc168473184621cbe1ad83108e5b02bc01080bc8e5702bc05e438786860e1c1604729844a023c12c472783aa1b82392c18303860652391c14704b51c860c281d5004a065438fc0bd0e3b0c541a2471b84260b4a38cc21303dd0c76047810904b20da418e471786b608ba38ac0750e0d1c4e112823085670acc162464980a60134324428384fa0a0a328c0510ca100be15c82d2803f007c01746f9831a1be2388c22504691c3e0ac81570c711c3607e82c4805f0024017470b835204da384c0b702191c1e11182308e0b060c0de81948e070ce41aa41ff831a07fa380c22f06460daa37fc31501751bf619e8357045e0a140c9419d8312067237dc09102251be602281fe8def062c0fe42618122098237ac09102191bce13e82d08dcf02c408446cd844a096a1c7c271059907ce0c281f2871b081c1004115814a045c08a41f983f201221c4c2b905a10e1615082cc86fb0834166437b82e60b9a1bcc2650599098e132827d04c50dce13786ca86e3087c0bd436f84de0b3200bc15d002d01b610f806c86db0a7416642ef8346086a003c2ef000d0d9610582cc862f0b74185412f85720b3a068c31706150336066829501a100660078018825b0034097407d801a04b2005c00b00f900c600480308293004c0a44017801e005a1acc38506f10d4e1c28364868f0e141a34323870a0d62173c38905cd0c56191831486130c8c184430586460c121a1c35306850cce1a98332865b0d4c196436986e60db21b3c37306cd0cc61b9833086b70dcc1ad42dd871e0b721b0c38f06d10ce61c7836086430c8419c435186a20dc21a7c36f069d0bee1b782fa85170df4145437586f60a2a16ec3750515001e16e800687170acc3734239853e08e20d0c2a103410676150819c83370a840cd419f8542067a162c29d05890c1e13482cc85db0c441b9830685ab09f416a401d85da0072177c36f05dd0cbe123807e85e30e2c197402f803a0bc40174377843a1b32173c2e700390c7e1c6837705150be61b7831e80e3007417c80708de306ac01a42e985d20072366c01d03021b3417346ef830e08540f746ed86720c84172430386220dcc181433d871a0cf2375c0b101790dfe05880ba85fb0dfc17e46e9801200741788030864b0a2c375835485d70bac00e42ff86fe0c92178c2f106fe0baa17cc6e905f10bce179836f05fd1bae1c783748dd30e2417346e384fe0b4218cc6e306311b9e15081e505891b960218054861b0e341864317871e0c5a371c38f06151b860c2819486f30de414542f785ee0cfe1c2833e86930abc16842df85be0d240f646df86761b761c783488db70a2c1a5838506f1044604981108db30bdc187c385061d1b5e14082cc8dab0ab40e4802b03491b4e0df82498306064a121c1330486092414d46d184ea0b32367c29d055e0b12366c38906691b2e10782cc86af0e341ab46c9828e07ca363c215030e07b2361c1c502f21b0a362c07b01be021a361c12b0281) (ReplayFast.packedGroup 6 0x8943ea846900ae114c246848708ba11d405782ad030e049416e83550e95015e0a18757012608943ea8469013208341928521094e143403c81250e220d54074804100ad0c960a18757012608943ea8469064a05442c445b389c61fb403c87a10e5e1c422c4c0750b12051c03a80ab0d1d16263df84e288d311e41a785d70a26176c3f384d0864b08942368579097a163c282856b08d201e41568187015e049419240998eae050c04980990667125c2cf85f70bc213bc294812900f202d63d0831106b61d9a04cc0b502861d5c0498151044a1cd43f4873f0132114c243845d00ee16ca04cc6db044a16243a5835506ba0d8419985d1028e026434c45d18c0206fc2e145898db608942c485d1028e02b434c80790e711cfe28984d100ee1efa36dc1290db51cd623684bd0b1e161428280790b6506960d281ee8b1318042ed81830252162236dc1270b5d1b1615782c501aa1cfa2d9c0af044a060c15687ea8b330d7c18286c48b1301d40c987890e21050e0a187710aef1f543f04501855a061c36d44698aee140c2358599097615a403c8225015e049411a835f062a02ec06d83d685bf0b7c1aa4143816a11a43ab82db02860b6c11287350b12061428045898b6615da05ac7570169140616d82010f82158a234c2db0b1211a404985010f3212da3eac045022107ce0a381f28f3f1c4409285b4869f13442bc879f0a25085e3ea84da803b00741a782168f7700943dd47ed8bb604942e147eb85ba0d5438947e98bde136c2f585190faa1f9e0c387d7855a02bc18b47d5890616143cf85188e73138c25384df09b6132c0c382ad037e049c39c47bd804a02f23d9c0af055a0d623d1c5e70e750cb6196835c8db71b6c36345b38b6615a23b8c20d0fb10f1607583c48edb0c241af4757853a0dca39ac1d10e4f07541e7471f84b2089411385a28dfb0c3417a46e780f608fa36fc02b055a061c364c2150dde06963ea81a483e707cc12bc75704ad17a605780db0e41075e0eb86f88ba7010437745b180f21eb22bfc57b0ada1f8c2d241438b62174c2b8857f02f21bf419581428b6705e409283d70b66077c11a85e786ba0cb40a145d383a207541f445d1828e04a432586df068201041b487bd022508060e88736816b011410480b5029e08021a3c187068d16ce03a846a868f08541a386ee81d31b741b080e88a2304a432583ed8f1208da014c25100510fae3b882d90af10f8e012871e870f0aa40c1873886630764265429984ee084c3d241f184ee0d220eec6dd03dd075e1a5833f0c95074e05780730f4502d602280b481d3051c36481f1050a084c12b82770f4902d614c810e805303a41048734800f02d4003802882c3009439340e984e61f7407481dd0f1e074c16b84d702c2133a0e9c4d10996138c2778123030a051c373416189d213d40c2833082bf084c01740e9812609cc3b680e905ae1f4416b87dd030a05840eb81d3015e061416b8387028e057c37185d10556089c1f14387815e174c24e812303260d1418a80730176036c1ff41d7830a14bc28887d70661058616b85e90b66145c0e880af0dc6179c155822705ba0cec0ca802507d903a63b6827301261f74074852b0bc61734285860f0c4202bc09181d703a6192a04cc1610132096a0ebc5e3028e0cec36e81ed04261d3c3d9861e81d303a42e18521091a075c05782a701ba0b041c1830d0fb503a63ee81850fce0fac05782a701ba03a40c287e9070e048c1f1824d044e17223f4c5cb02460e1e1c3864a87d706141f585290a1a051c09186e783261b7c19d80410dba1b9c10981ec8fcf17842d7851303ae02bc15380dd0dc6177c11383808edb1f742c5876c87c7051c1ac834b07c51db604987dd0bf214642da80af054e03743b683830582078c1f8476d861a1db405d47e3830a051c0e8815f824605e40af43e387c61b22198c12302f2051c0afc19302be0cc41a046f9830a07ba0edc2190df1074e3f181d281d3075c0ed83e481c71f9c07180e88fcf03e424f47e5897a038c25347e383aa07642e647d78a560744288476d80e6120a285c60f030a17e20eec1dd099e13c40e884dc83bb142c3b681dd098d142e26581d709b50fae28c81d70a19074e1fd83eb03a20fca0e5c7d70fbd071e0e581d3038e0fcc0e185ec8397072c28587e2839717ac2fc81cb0b69142e0e081d70b7903be07a80ef0a151f8e2e681bf0c0d1f86157821b05a50f8e0f6804104261b9a0e3c1e1038e07741f143c989221bbc24543c581e203641e240ef81de035c07683c88a17036428540f581ba03d407783c48fbf14ac06b85a0854b0a94153851c84bb043412e829a8fbb083439a47db80e602ea3ecc18903ca066a3ebc0dd01de1412049c0b701251b560468708868f0d2c1a386d48fab0d1c1a547d384de0db23d5c7ab0b411f4630782db0b35024e049810c86cb09bc1b24385840a0e12202c405010d1f3e2f9871509051f3614e80b7056a0a6a3dfc7bf0e25130e16d84c28f9702bc3b04737824e1d3439b835c8b4f186c16d85a683ef07dc0a9416d841e05b23e4c2d705b21672192c3250e2116c609481270b611f1e01281948f8b06143e1c1d1024e064a3e0c1290f3b1e741a081928e4b1d5405d41f78e4a07da3dfc72f0f411c9613880930e491ef604686cc8f77076405f471f8e3e06623dcc0850c61)) (q (ReplayFast.packedGroup 6 0x17405282e680b718ac0838046802709ec006816f002618cc051811d066e0bac02f805b0c8618a40c0811f8de2190208ec16f001a004c051811d0c86017c1bb411d85fe047c0d1811d00b600d4314411d81460034009816f05d20bc4173833505fe04740b786410e1e077208ec62f06d218ec31c8139023a047c0f582ee86d31c2c12587b88147028c0538631065e191213dc1390c710986042862e84af09ec0aa8255029d085616b8260830305c410f813d030105260a4821483db051c12b81ec869f09d4365434d80ca0084331434780ca008433042ed81ea0bb404e433f86060dfa0f9c64703e5080e0c68202866709c41b6412f843204ba195c2d70a090c96275807508a50c6603b807309250c3e14380ba85ef16d4013843083fb07dc0fe42df887e009420942cb85b6187a084c08f021107e615586e682030c0c080410b821607e412e423f815e0aac03d80d90fb608fc19c830a854b0a841be41a9835204c2130c2d907b108be0c28225025208bc0a382de842f082c0d041f383e618ea10ac6410cbe013c33541f38cce013c32d41ef80e601d427941dd827a0dc20ebc20906d9070e134836c82ef0864074411f82ee047c03e41c1867a0caa0d2c72b033f1c743824187871e001a0bfc0b105b905a6032866e82cf09ac130416582ce0b2c0b2401f8022007a0b0c12b0d7d057e01386ea82870614011819505ee1b9207cc1cb0fc903ce13680a08127024c07c80f2813b023c04e4121811e03d43aa8258821b023c18c40fb80f617d2077c0ef08a903ce07980fb07610406039808681eb01cc1bf40ef8962023c27a40e9831a03a2049c09301d603c41f040e9841207f2071c0b1015e13e206ec0f501c502fe0578079015b19dc05d409f8ace13f401583ce8127131407b83c2811b009405f40578dda05fa016c76d013d00a60c187c0800f001c014802d00ae1f2430d402d85ae001c02b80290b4d001e02b8779011a0b640748225005a001c05b828f015a015c0e5846d06e601e41f580bb06220d6c3a3877a811b00b402b87d50c1e001c278849900f202dc14787df06e6178c0a88101028e1a4a016c02d00ae1de2016c2d700ae03a416d8471000e02b403c80b700ae03bc3a0400780ae1de40038143011a00b41068057044a024c16c846d00f2037416c859302d2163c0c381208127001c0a1808d005a083402b809301bb06240cf40938c1e08943038169030e070a046c02d09de001c150802d08a6043c1b9810d0dc60114268808d09da138c0a387af0d9900b616b800705420374049802d03d6001c02b810f0082057c0b0849d08be122c1e48225030e07720b0c04100f20584305851f044a02bc39e810d0bb202340a383f704b6036c39241618dde0d2c1a6836902c214bc1a383fe82c3061c11287b30e7a043428b808d0e45057e25484e1068e0f0a074c0570f1503760c482b904ba0e2205ac02b0ce100b602b81430fa1001e00380290f92001c02b80290c3617ec279811100820114308802d06960cfc0b083fc805b1bbc37c815f0c11001e05a802d01d200b406e80b5000e076c02b877905b21e2c112859300f2061404981218a0a072c15387ca81d30b6423640dd805a015c3be40b5800e076c01682b900ae183c28580570c42089427882d105a609dc1098111008207bc1a5834d061e0da43d586d504b100b616b8007005a0b6c06e818500ae076c15c80290b5a0b4416986e304ee084c088804103de02d41a6828f06d20434046871e81bb015c0ed87d0816b08942cd837305a2160413b81f2805b015c2c54007822201140498007005a02d415280e90c0a121c26f851d0c02089403c80af01ba06143b040e98126001c05a82a5005a07040c180e9034a14a409086e30c390696003802d016a03a40c181c101260a9411281210f3a049c2864121815e03741c040e983060704277879d024e132a05ac02d02220114003809300ae1884303850b0a56089415684f1015e0dd41a1865107f500b60888045000e024c02b85f70bf2120c2f585ef0a320894152818709b601e405780dd0ec1001e0498111008a010402b804b05ae00b400380b50c06147c2f483f6816b04440228041016a185429785e907fd02d60c18225016a1bbc1a583230f661ec205ac1830922148c15680af0dc60b7430983550e2900b616b80b50a35001e27084e9072e0e5427a84a90ede060c10a86ef044a0ab407481d7034a0d2c090802d067e0d64003870483bb1ecc1a541c38a561f5c3d5416984361d220a1c045021d03a6156802b0d9102d62f685f107e6070c36f409983ba0c2a02bc5770ee2015c04c80290eae177430c857703b618340a385c702a2124c2f9812309d601cc34c40998052015c16d8757016a076c3b88098816b00a402b809305b6141c25f80af0eae15ec2d285910faa16540a38501044e093c2d140998b2a15fc2c3405780ae076c3ab8143012605443b883330ee202d404c8453091a120c03b80e881331dc405a8099064a01e41a7816906be0c54074821682d305a43cf434f8b661482192c771016a138c26d807501d304a40a38698816b11e41a785d509a201e418886db06b61c4204cc22508da15e425e85850a0a164c03c8129015e05a4362835d03760d0c32540578eae050c0498057092e167c2f084ef0a52172c03c81250169015e3ab80930286) (q (ReplayFast.packedGroup 6 0x2b6181805503761b3c06a824f05b6171c36d811306ba0d7c1a18315099609ac1f2405586060a74014805501f20b6c2e384cb05ee05ac0b384cb055e02b41a0835b0de610442e5416b8b7a060c03b876a82cf086410381cb031a07f2056c4cb0b860bdc3704055860600a416d85c7099616bc36d80ad00aa076c10c843105ee1d2408f850d068a0c543bf40558b5e171c02a85c30122013428840ad8b7a09241a0835b0eca02b208dc265030d044e36d87650b91015602a85ae8123024418740ad8dc61722042c27d02ce024414b829104c6044c10d82ce80ab172c11785c280530c9c02a830304fe0c640568303010a0a9402a80ad06060c640148207063e05bc0424029853201540ff8319015a0154181811b010a00a4127826f053a0b6c2b8856f044a09ec233808f0e2a0d541b0825b028a05aa014c0ad06060c6408d8029010905be0de818305b605bc2b14085849e021208dc319015a0a6402a83030372093c042811b054b0b6c2b3411b837a0b6c2b18421096604a4013807702350216042856a85330c0c02a82090ea20db213fc2190b8100a616d85630ace15c43ba8028810b16f42658183010906e613e830700b900ce15c82190e9e1d2401981b884f7081c368416f8f8215c2056c055053202b408bc2070fa502b614c80550a7e151c29e84ad00ee1514094823706aa0d7419c8343015a150410c874909ee1e943a7827702de152202ac303055e015429f85b70aca131c058807701d61d0437985b880ab045c19681d504f609fc16d84cb00aa0f9213fc40b054a10c213dc56b0842050c1e7420f85b610c208bc303053a0c941a7832d0632045c0eac27b0ad1045e13f811700f2093c0ea40858162172404285bc83ab02c415682db079e075410742ad8b920f9411182fe810b0ab418a8084865b14c4194c2db0a89083e0c2802501821f1a0e1c34f051a1bca076c20f03850156076806500a90c961928328813b1c5403a80ab013a0d7a194c56305b616ba192c325064f159416d85b4864b0c2418c831f064a0c9c2b485c502521d2c1af8315055a1322193c129045e15c4193824f0b9d0c9e1f480f70eca0d741af8343062a09ac0d643258a8608bc2a5431f855e1bca18cc56d05b6171a187c14d04c50c26371825286070c0c2b982d70ad50c1e14886f286070b6c16c85cc85330c0c2a6422f8252051c11782990e010c0e16b854485ff009408e42e988ce0ea4174806508050bf6103830685f3086c12f42f381620bca178c379000d09ae01287950179001613580050df50bbe0a286c6834301fc33d40d18d160b0c34840a7814e1702064c20d0341013e15d804e80a30344064404f8de6001a026c319064900060008051009e19a2000c001009a193a04ec30901390bae08f8027018108ce1118077046509160fb824485d311cc1d48459089a00f420142df8606022a016c0ab00ea00b20e0c0770f6a0ab20a0c1bf0da607040a042cd84461d1a156c0eb0ed10a961cf841d016203b439041b7844606da0a1c06703aa050a147c2a5051e0cc426d42a587660ef40e883b6851f077c0ea84c685170b6c1d8427f89960b6c259427b85b6170a13ac2db0c1909a607e838a84cf0b6429b415f884200841e740558086057c36c80548017002c1f780270775098613082df0046008426e426187e60e8c01383c2802702c400941b780ee0472065c0cb036d091e12384bf01e20f6a12bc06b00ca107a0ffc04703fd092e1cf842100d610c208dc1990e3a046a060c71d0181091e07b80eb077d072e13e812e81f303e40e5417d82ea05f2122c2050ded090e13880a0843707ec10d4229865a1b0a0c3c209030d077613882a483970d3c00341b1855a04ac111807b048106b626184ee830305e40c041ab84fe1d620c0c747024a179a0b7c22303f104b609482490e2e0d0208fc027033101560138054823b08c4397811a807b00ac01e411b8162030208cc0770f6a030a038c0710691045e23382db08e9045611187b681f309a4365400984ce0022063c0b3063d031603c8357061a0c3c11840ad837a0922053c1ab006d028e01080250845021611182a9051501f605880ac80e3091c041406f84fa1d6201ec02101b600f437e872a80c709f41c4406181f2072c278405d84d20182018c0770062030a016c02d0461016e10587d280771394228871509cd00c63978232802701dc3a0401184ea0282005c00b0876008426c400b804600942064005851e0b32001c245026d000600086450c6618bc0428002800318cc000863b0c7e002c00240018c7e05d431980a3002218a408e8631026204cc0d1823b0001004631f862d00ba18cc00980a30c5a1894008863b006218d408c862d006a06b40d986410c8600ec0b98393072201c2018c131006606c406582428023004431c40138c5a087410f811f0c8500460b880a30c5a04e408d80130de2190c10e80108027046c09c862d02e2028c320821f0023003431680350066068c062863700fa045c19382ff05f60be4175806f022a0044025805a801718b4009863d02e2002c319863906520bfc053813900fe0d4419b817d0476095a005c1710c7204e408d807f047604b2004c22904710016130863080070cbc31840018c6e018c00480c700020bac37482fd000a002a000c001000600c202ec05d0c6d04761258132820f) (ReplayFast.packedGroup 6 0x7435686530d02003c00686b102e6015c05280e100bd007600e80a58d4e0294354401d803a194a02fc33502f60574355401d8d0200740d18130803b1ad402f800f0d6205cc02b817505ce007419a81eb02f605540ac814c82eb0e6402bc6b100ae1acc09f86aa829b053435740578342100435b86ab03721ad435881750d4e194c340815d0032087402b41b98352068635886ad02721aaa00cc0190d0d011615d8752800b01140024109868604220ccc41b004e146a06dc0db08a906060c081ef00ee11520c0c1ef09350146057807b00a2074a080c07b01af035c0e980ab020102f6186833d017a0a243e34177875e037c1d8416d80460f1208cc119097e01cc237402984a200a208ec1790239000600086790002192432e4143853a0d3a011c09300460944123412f8ba613a206dc485004e101a011c0230125028e05180f101d60f5a051c4bb01ee0eea011c0db004609c40bb816d01aa0ad4127802301b60b140ff827102ee028c111812f0376066407b8181096a06e40d68143034212aa0dcc0f702b61cdc0fe818503ae12ea0a1c29d05fa1d5c25d81430811066601180db03fe09c4145817781aa0ad412782c5037603c407583cf07a60f74093823306ba0d0c0cc864b0f0a075c1eb416d83da12ca097c4b701ee0eda051c0a301ee0f0206dc29d045a0354014838b03fe093c09780db02da03dc11280a282db07fc1168029078207241b283b4825f0354127838b045a00a414e80f101d6085206dc3b901ee12e2051c3dd01e2130203cc07700ea1142011c079056a03540ff82c50376093c10d81e9040e0b6c0f180a301e212dc26081270e0e1e8c1ae8179068612d40cc826f004605b40fe40a387620f4c0dc812706ba1e5c1a180a30c960f5c0bb81cb025e051406d83de8437035412781ff045a0a741c58207005204dc10d80f701d602ac1dc83c1045304ac346421b845a00a410d80f109721304112c1c906ca12d210dc22d005208561ea83dd03920d941e84207840e083e07b80eb0749081e3d4844a8407077c0e883d283ff07fc07b80eb077907fe25e80f107b107f60fe80f701d60e6a0fec39d01e210220f6c0f70765078e25980f1079d01e6116811905b60132021c04309d1019e03c806683c30d5c38341db83b21d8a0e4c12504520b320dfc1bf070d06f605b86f483730e9c38a83dc836f049c092857482d308b40db40db84ee05a2025c0d901b5002e025800a836f0afc129416b82d6086412241a185760682085c18302fd0336085875a806b00d406641af8aa200941e5416f844e0c5a069c2bb02de034a0cbc20706dd0656132828280cf04ac033418d8bda17f409585ba830f0b2c2d5416f835e0b4a0b5c20503fd0196032816b00d6111a0b5c3e100ca10a2034c0690745019e111823d0e0608c2032c06700ca1682034c3fb00d20f820b4c7430e25057e19c833a82b7008c09387930e99055e09383ed0f010506180808a823b048c095814082130a140cb40e7844e039a074c367048103760038552814f085416c80a703c2078c2b540db80ee1eb2053c0a701ba036a051c78501460f4a073c12b0481036e15f80e70f160a9c1608383061a109c06d821481bb0b6415f810901ba1f7415382c107060c34074410981ba0a9c1608383061a042208cc07700ea112a084c2bf0f161f2403b879a81d30b5c3c8878b07b202bc3de40c18f4e030206dc0db0e59038602f837a81831dcc20740b581660422053c2d90655023e059808e813f0b6c2924099844e07b202ac0e9008e080a01ec0990dd500de0c1802701820652015c281070900a618482af00520a8402a802b016e0d243718037007a062412e403d816e0abc01a807f01a500de05b827103ba043c1c2804880570c2415780290e1a079418482af005200ac1508055040a0e3c01b402b861200a4134802b00aa0c241578029006f1c340dd80a7023600dc174811901fa038403a867d049601a405a40378a1e0f9c21985c7099a00f42df402b861200a4134830900aa00a4127808305420e3c105809102a2077401b811d005615a42b784fd0ae2027c2b1807b028e19d2015c2db0b9216f428683e500f600ac0b4411d823a10ba08cc4fd02ae108202ac3090632046402a411f84461b1202ac31f049e047c29884b300aa15c41e780b101e21d0208fc32905b611d42e4809d0b950466014830903ba0c64127832d023e056c16d85c907ca132c03b82230231056e259856f02be06da0abc567096615ac01e83ce823f083c210410b85761d24085875880c709f413280630de60b5414a829105f2043a085c10b0e1104762158435082e10dc216839f028e00ac03d8674811f023c3c1411b83ba0a8410682f0807b019c0e4803c8233008408e409980860262070c0eb094203841d940b587ca16f42868065016902b6056811902b2055c32a41198d76057432b40ad8cb21b040ad86bc80ab01dc259402980520c9a016c015005900a601480550ada15ac181829d0e4e12cc056856301f2093c210856f004e01dc383835d06be0d0c18a8786815b04a40568421023e0d041ad8077046a0a1c17540ad853a03e4056811b03ad02b62b181290ad208bc3258571068202441ad873b08cd01560148303053a01540dd86cf049e035405680f905b6171c2e484310996009c08c416780ea044e38a80ab0b31)))) (q (q (ReplayFast.packedGroup 6 0x14e0c1807b001e03d406b830b02fe089c2d640378a3e13ec007852f01e6089c22f80c3061603d2003c03101e6002400382af00c900c615780d1006217ec1578053057218240c182bb0a5a02bc15b8187054600dc0428623044e0dd41a1865100d100de15782bb0a5a02bc15c8609030200dc00d844880a70abc00782b90c1202f42af403180a60abc15b8031030d014e15782b7030e088c06882bb05720a3428d852b0a3e003c03b812d0a2e014c07c80f080a7146c02980ec81a30abc15c81c6819b013406a40c9801a0b6c04e40c38552042a056c07b09510226007833f0111027605687908137088c04d8363013902b62b28251096e161c03b800d040602b416186a3044219fa056c00d096e161c03b800f0d2a088433e407981fe01e2049c0170c421264176802080cb024c08280648147094400e8009014e1cf41268081029e02b2046c2d705b2007406c859c80f303940c3406b80e6043201dc1b102be1e02005c243045a093c00584bb08a201ac252802300f200ec1af80ab060a022a035c24300f2090c00584510976044c075400b8016090c03c80eb00d61c1c1af8315014603f42d8868b0156140a005c24300f203ac0ea806b049e008c099800b011a030c0e680cf0b19030e1eb83f5015608a2046c00b0376090c03c806b0046033c061400b83aa093c121807901d601ac011813301a2002c350812b011a02ac061c1d5019a06742c1400b8486008c03c80eb0e0e0d7c18a80c306fe002a046c0ab0b19002e12187e103ca06bc005806f000e041a035c24f048602341d582c3048611ac10780790cfa01ac246408d84860424235820f00f207541d5808d090206741a38217019203ea084c1d50756077c24640eb849e139c1218597091e03ac06740678552019a083c44305b6109207dc441088a110c0e4843881ef07641f14097812e0232066c3d702da1eea05ec75d00d101fe02780cc806b01fc01a4025804a02f2078c1870a5a12a427d807705e503b60cf80c281cb147c03684e0801f025c007406987c20b6c1fd406580ca01a2070c2db002d037e3ad81f50e9102460e1809081bb0b6c2ef40d9814e06ac0b440978046025a021c043096102b604980ff030e02b426b806d0a2d01a6130866480cb019403440d5802e0dfc01040558432015200ec2bb04da08e414b8251049a01fc00e40c1827a052205bc6a10d3a04e4351406d80f60364001405b86b608ca025c2c3000500fe02d803f05660b1428e82b10a4e01b408d800d02ae143201fc0b70a26012c0068129046e0d741a1850d007e0f1a025c0d5009602dc289807d024a143205bc05b053a03e4071806d0a4e0ac416280d50e8203b4294406d81c6047c02dc50d00b606ec1e3806d03d2083402c406d83ca0234006405b81e20f1a025c11b004100c6111804b00ee1cc2013c02700ee030c0188109062500f60ef81d90019006e03180068033009c0c2871b0079005e3c58017049e13b200bc4cb0f1602dc3c5801700b6045c006812709c6061415786f3035a0a3c3ce40178f160abc3798017094e1e2c0ff8018802f1e2c12881ad09a21e2c275806d001a08bc27184cb001a006c13881d7002e0a3c0ad840e80db13ac3c5802309a208ec25e801b03ba0304265812501ba05ac102818b09be066c095806c81bb06b426884e302a2051c342401b8f1a13c412884eb01ba13b4229871506be0c14026801b097a02ac045401b8046006c25340dd8f1a093c27840b784a213aa052c07305be1f6a04ec1f103f1008605b8251004202da01fc00d024e076a010c24f0a8a156425780a5013a008c29b855b044601dc1e680cf08c6050c20f8257004200c4093864d001a0bd410587d9007e07342aa40cf80ee02ac0628140814b099c2ae85450ab2153c09284af019e037429b802300ee08dc1af8305062a030c1e6802501160034055820d014903762a285590a9e037425740cf8a8a15642a784af019e037627c80d3824a01dc33b804a819f107c2a285590a9e0494257802300ee08dc1af8315018600841e6409d895e029c2ae824f013a156a05bc53705b21572052c33308c5027627c80e301b21bfa04dc07703c1025e1e280f701ca127a00cc0fd00e20062022c7cd016e034c02240758f120b32036c13501820b0c341405f82f2058c3a282cc80af1ca40d64053833212a201cc2270241007608280ce802300740a580390022044201cc1fb03ed0076137809a803703941de400f8046003a00cc07b0005005e1d882db0779003e1e28176801b136c00680190be5003603b801700461e4414e800d0906161412785f5003617dc3a0871303820a241aa85530dba0e3c3ad8749008207d4007401b802e003424181bd0382154a00bc51909b6036405780170bea006437f85f2803309443c84017849e1e42007c7190bdd00362c287910156003428c80df012e094412785f30bea03ec03a84050f9d0036006806f0bed00363c8800d04a2093c2f9809d0be9003612a809701ba02ac21e83f1069a136a002c2090009000e32986810006014c33640038ca61ac4355815d001a1ab400786b30d02087c00e8057002e0b8c17282fb064205ec0be801b0d6e01b401c8003036619ca007c05f0d5a003632986ab001a1ac40b8815d0d521a04353800f020e0b8400c405f8352007600e86b10d6a0874340401d8d6a) (ReplayFast.packedGroup 6 0x8041a0805b0b51005600b82010359004e000801103ba0164014800f036e09c4034800b013a06143718013098212d403a80528027004c3e181db07b1004e1a0834506b60c543b4853b022a14ca007c0010022077404e827100d2002c1288059005212fc2ce801f0fc6003c2d2809100320f6a008c00900fe004401182af04a21d643798277002614e425f846f00721692009c00900fe094415786f30eb209dc00881190e0e0d541b080130956015c2254013801201fc011825102320044383835f062a03341ae83430eb209dc014800106fe02ec230828900ce1f0c29a877101390046004807f00460abc12886e30de613042d1853b002616a2004c0010036000a000c6e30486000401480150022007412880710012168c08c859d0a0e05e403d8688803b00a40078001003a1b8c06a825301fe028c041803300f204dc0f381c702c1002600a8029003a090c00086e304a201c400480e1013e00ac16d80a68057003c03d806d02020b0c24981b5006e1222008c0150002000c00e801104861b8c00f802b01860944269402b8056094406a80c702020322015c5e508f6040428a401f818209442bd40158002000c00e801104861b8c1168253002a007c016802b0afa026c27f402d88fa026c22d402b8dc6090c0008003003a004400a801f00ee003c06280ab0602021c015807b01b900ae16d8512803f12d426a84a302ce113a00ac0290002090c371801f002e00ac204844b002a1302015c0290dc6090c00080e1003f0494007807701a608dc1af831501760a1c00f82db08ba00b420c401f8a12028422b801508290076000800300c60124000800304860442000c001010a1d6200ac125002a017a000c0010dc6007412982c3003e00d2000c6e3003e04dc0378243003a1d640148253011a08ac0e7832f008a011c000401f803e1b8c0994027803a0c2200fc027003e0592013c6e300de007400f802704220624115830903ca01741c5402781be015200fc03300de054a00cc72105b602c429c4009806604da001c003055e007c00c86e304a2009c0048088803f000c157870d003e069c017401f80060abc3718251032a007a013c003055e009c0f2870c804f000c00c87e0803f08ac013401980060abc3868003069200ac004803b029e01540f44009863e000e04c800300120c22001c0030dc603543bc8227003202e405e804101a20aac059804b007e1cf4003878f05a209dc18e825900860dac01983590306032a00cc779007a001c001800f003e022c05a806500960b4c05b800701ae02fc0d28019009e0864005401f801e1b8c06a8227003e00c403e401f8dc603540e9831106ce1ccc0fc40038dc6035400180c30192007c07f806c80631ccc01c401f8dc6020a001c6e301060c240ca80f30052028c04a86e301aa1e440918003015a034435240038612065407980290dc6028c3c88123000603543bc822700620184057802101c602d404982ab037e03dc11f806b0152014413c801e80630c240ca80a30f2200a43bc87e3001600a40e883090052048c001826d00d2003c018877680071b8c06a830901e60204081800f000602b4039806d00c902660798308806300c404c40978062025a056c0310159024e018809280f300c403c40438062010a06bc03101b50356018818681a300c407740cb80621382064c0310a2d031e018847e818700c426b40c18062160205fc031080d02f601884b0817300c425440b78062121205ac031093102be018852a811700c4232407d806213ea032c03108bd013e018848a808300c422a403f8062104a01ec0a30611009e05c8064804b0034128804d002e00f400780250082049c0138017075a0e8405f807d007e013c0104025801a09440268017007a003c24983f9004a0c0404580ab0b3900f612880af002e00f400783ad07b2033c1fc40af83a2032201bc1a30256071409b8036814f094430b40a188da074c28240998146098204bc6e305a60b440c3821304ee0262047c27100d1000600080c103e5023605b808d0d3604ec34f408d827a04fc34b4089845602e40c78064807700ec0cb407f807601fa042c03b0dad01a601d875e80cb00ec14d405d80760af4065829a80b300ec1a74053802e07440c9404b80760dca005c0530096094413a800b0095014e025825100161652025c04b0b260b5c2cd404b85b60b64307404180ee025a01dc03105920a7c14e82a1058e016405082610302189a014c029060500de02586b8806302340534005800a0242003c0070576029a003c2af000e1374018803701e613ca01bc2af05760adc0c382b909c212a401d84ce80630ae415784e10306005c15b81870062135c08e84ce80630abc22a82bb056e061c05682b909c20a8c018832306a61c542798009035a039c2674031855e115415d84a9002e0adc0c382a305260c6c1a58031035a089c01b84b10166023c05a82dd028a01041aa838d0e2a010c2798273082500de15c82af09c20a54008812f021d00c613782b9055e1384148827d00ba097c17784e8800f00c40038195055e0adc0c382bb0a3601ec15c82a301e617fc242822703a60c440c680e8800f00c415782b7030e0aec15c82a3000e0654079803700f6014c2ab848b00e60222029c0af0306014c232856102de074a029c18300f6014c23b849d0256089c06383630481)) (q (ReplayFast.packedGroup 2 0x90c0c880030052001416d80248007001c0138002800f026400d8000800b0004008801b001e0004008811b013a001c02580c1011e00140058779030a025a008c003004e003e0088271000201a400581dd00b200a4371809d001e06dc00a80910006008c0094015830a005400c8579045e167a00cc1850f8a) (q (ReplayFast.packedGroup 1 0x22000c00304a2001400086e30046001c0058017001a046c0ee8021009a0334058831106b6003c24980ab0149003e38380cf0929002e16d8004800f) (ReplayFast.packedGroup 0 0x10486)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12491 : (runProg 5 (evenMask 217) (s12491,get4 s12491 0) p12491).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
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
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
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
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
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
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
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
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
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
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  intro h20 h64 h68 h76 h84 h90 h94 h95 h100 h112 h116 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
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
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u66 := (R (R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84) u100 100)
  have u72 := (R (R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84) u100 100)
  have u69 := (R u72 (R u71 Z318 71) 72)
  have u79 := (R u72 (R u71 Z320 71) 72)
  have u87 := (R u72 (R u71 Z321 71) 72)
  have u103 := (R u72 (R u71 Z322 71) 72)
  have u8 := (R u72 Z334 72)
  have u70 := (R u72 (R u71 (R u68 Z361 68) 71) 72)
  have u80 := (R u72 (R u71 (R u68 Z365 68) 71) 72)
  have u88 := (R u72 (R u71 (R u68 Z366 68) 71) 72)
  have u104 := (R u72 (R u71 (R u68 Z367 68) 71) 72)
  have u96 := (R (R (R (R (R Z1656 u80 80) u88 88) u94 94) u95 95) u128 128)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u74 := (R u68 (R u66 (R u65 Z63 65) 66) 68)
  have u82 := (R u68 (R u66 (R u65 Z64 65) 66) 68)
  have u98 := (R u68 (R u66 (R u65 Z65 65) 66) 68)
  have good : Claims4 f s12491 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z2346 u125 125),(R Z4921 u90 90),(R Z5789 u112 112)⟩,⟨(R (R (R Z967 u67 67) u81 81) u84 84),(R u120 (R u116 Z2905 116) 120),Z5269,(R Z7413 u80 80)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z3509,(R Z5433 u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R (R Z2055 u8 8) u56 56),Z3858,(R Z5606 u96 96),(R (R Z2055 u8 8) u56 56)⟩⟩,⟨⟨Z452,(R u64 Z2474 64),(R (R Z4979 u96 96) u100 100),(R Z5848 u112 112)⟩,⟨(R (R (R (R Z1128 u70 70) u82 82) u88 88) u94 94),(R u126 (R u121 Z2997 121) 126),(R (R Z5315 u90 90) u100 100),(R Z7548 u82 82)⟩,⟨Z1720,Z3613,(R Z5481 u112 112),Z1720⟩,⟨(R (R Z2188 u74 74) u98 98),(R (R Z4744 u76 76) u112 112),(R (R Z5636 u96 96) u112 112),(R (R Z2188 u74 74) u98 98)⟩⟩,⟨⟨Z599,(R Z2637 u52 52),Z5021,(R (R Z6897 u70 70) u74 74)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z3095 u52 52) u58 58),(R (R Z5347 u90 90) u96 96),(R Z7754 u104 104)⟩,⟨(R Z1839 u52 52),Z3712,(R Z5523 u100 100),(R Z1839 u52 52)⟩,⟨Z2245,(R (R Z4794 u76 76) u90 90),(R Z5678 u100 100),Z2245⟩⟩,⟨⟨(R u7 Z716 7),(R Z2767 u125 125),(R Z5222 u96 96),(R (R (R Z7068 u74 74) u80 80) u82 82)⟩,⟨Z1400,Z3372,(R Z5388 u90 90),Z1400⟩,⟨(R (R Z1949 u46 46) u54 54),Z3784,Z5582,(R (R Z1949 u46 46) u54 54)⟩,⟨Z2261,(R (R Z4836 u76 76) u96 96),(R Z5734 u112 112),Z2261⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u126 Z2384 126),(R (R Z4939 u90 90) u96 96),Z5805⟩,⟨(R (R u20 (R Z994 u4 4) 20) u52 52),(R u57 Z2947 57),Z5279,(R (R Z7496 u82 82) u104 104)⟩,⟨(R (R Z1472 u30 30) u61 61),Z3534,(R Z5438 u96 96),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2112 121),Z3866,(R Z5613 u96 96),(R u121 Z2112 121)⟩⟩,⟨⟨(R Z461 u2 2),(R u121 Z2538 121),(R Z4989 u96 96),(R (R Z6884 u70 70) u74 74)⟩,⟨(R u20 Z1183 20),(R u57 Z3032 57),(R Z5325 u90 90),(R Z7588 u95 95)⟩,⟨Z1729,Z3649,(R Z5490 u112 112),Z1729⟩,⟨Z2220,(R (R Z4772 u76 76) u100 100),(R Z5643 u96 96),Z2220⟩⟩,⟨⟨(R (R (R Z647 u69 69) u73 73) u79 79),(R u116 Z2647 116),Z5045,(R (R Z6927 u70 70) u104 104)⟩,⟨Z1365,(R u126 Z3205 126),(R (R Z5355 u90 90) u100 100),Z1365⟩,⟨Z1893,Z3733,(R Z5527 u100 100),Z1893⟩,⟨Z2249,(R Z4811 u76 76),(R (R Z5688 u100 100) u112 112),Z2249⟩⟩,⟨⟨Z774,(R u126 Z2806 126),(R Z5237 u96 96),(R (R (R Z7077 u74 74) u80 80) u104 104)⟩,⟨Z1404,Z3384,(R Z5395 u90 90),Z1404⟩,⟨(R (R Z1974 u70 70) u104 104),Z3801,(R (R Z5590 u96 96) u100 100),(R (R Z1974 u70 70) u104 104)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R Z4845 u76 76) u100 100),Z5748,(R (R (R Z2290 u76 76) u100 100) u112 112)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z2396 u112 112),(R Z4946 u90 90),Z5826⟩,⟨Z1058,(R u121 Z2955 121),Z5290,(R (R Z7518 u82 82) u88 88)⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),Z3568,(R Z5452 u100 100),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨Z2136,(R (R Z4021 u76 76) u112 112),(R Z5619 u96 96),Z2136⟩⟩,⟨⟨Z519,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z4995 u100 100) u112 112),(R (R Z6888 u70 70) u74 74)⟩,⟨(R u57 Z1242 57),(R u121 Z3046 121),(R Z5338 u90 90),(R Z7592 u104 104)⟩,⟨(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),Z3675,(R (R Z5509 u96 96) u100 100),(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103)⟩,⟨Z2230,(R (R (R Z4786 u76 76) u90 90) u96 96),(R Z5659 u100 100),Z2230⟩⟩,⟨⟨Z657,(R u120 (R u116 Z2703 116) 120),(R Z5200 u90 90),(R (R Z6942 u70 70) u80 80)⟩,⟨(R Z1392 u95 95),(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128),(R (R Z5366 u90 90) u112 112),(R Z1392 u95 95)⟩,⟨(R (R Z1921 u69 69) u103 103),Z3756,Z5543,(R (R Z1921 u69 69) u103 103)⟩,⟨Z2253,(R (R Z4827 u76 76) u96 96),(R Z5700 u100 100),Z2253⟩⟩,⟨⟨(R Z783 u8 8),(R u126 (R u120 Z2813 120) 126),(R Z5245 u96 96),(R Z7192 u80 80)⟩,⟨(R u20 Z1408 20),Z3425,(R (R Z5401 u90 90) u112 112),(R u20 Z1408 20)⟩,⟨(R u7 Z1984 7),Z3824,(R (R Z5594 u96 96) u100 100),(R u7 Z1984 7)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z4861 u76 76) u112 112),Z5766,(R (R Z2319 u46 46) u61 61)⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u8 8),(R u127 Z2439 127),(R Z4959 u112 112),(R Z5839 u112 112)⟩,⟨Z1082,(R u121 Z2963 121),(R Z5296 u112 112),(R (R Z7540 u82 82) u98 98)⟩,⟨Z1623,Z3589,(R Z5466 u112 112),Z1623⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z4485 u100 100) u112 112),(R Z5628 u96 96),(R (R Z2162 u46 46) u58 58)⟩⟩,⟨⟨Z553,(R (R Z2611 u82 82) u98 98),Z5004,(R (R (R Z6893 u70 70) u74 74) u98 98)⟩,⟨(R (R (R Z1282 u73 73) u81 81) u90 90),(R u127 (R u121 Z3056 121) 127),(R (R Z5343 u90 90) u96 96),Z7614⟩,⟨Z1819,Z3696,(R Z5515 u96 96),Z1819⟩,⟨Z2241,(R (R Z4790 u76 76) u90 90),(R Z5668 u100 100),Z2241⟩⟩,⟨⟨(R (R (R (R Z704 u70 70) u74 74) u80 80) u94 94),(R (R Z2741 u54 54) u61 61),(R Z5210 u100 100),(R (R Z6996 u70 70) u104 104)⟩,⟨(R u20 Z1396 20),(R u64 (R u62 Z3277 62) 64),(R Z5374 u90 90),(R u20 Z1396 20)⟩,⟨Z1928,Z3778,(R Z5566 u112 112),Z1928⟩,⟨Z2257,(R (R (R Z4831 u76 76) u96 96) u112 112),Z5723,Z2257⟩⟩,⟨⟨Z882,Z2837,(R Z5261 u112 112),(R (R Z7302 u80 80) u104 104)⟩,⟨(R u20 Z1412 20),Z3469,(R Z5424 u112 112),(R u20 Z1412 20)⟩,⟨Z2041,Z3837,(R (R Z5601 u96 96) u112 112),Z2041⟩,⟨Z2334,(R (R Z4883 u76 76) u112 112),(R Z5772 u112 112),Z2334⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z2347 u125 125),(R Z4925 u100 100),Z5794⟩,⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R (R u120 (R (R Z2928 u88 88) u104 104) 120) u128 128),(R Z5270 u112 112),(R Z7446 u80 80)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z3512,(R Z5435 u96 96),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u57 Z2086 57),Z3859,(R Z5609 u96 96),(R u57 Z2086 57)⟩⟩,⟨⟨Z453,(R u57 Z2509 57),(R Z4981 u96 96),Z5858⟩,⟨(R u7 Z1135 7),Z3018,(R Z5316 u90 90),(R (R Z7557 u82 82) u104 104)⟩,⟨Z1723,Z3620,Z5486,Z1723⟩,⟨Z2189,(R Z4749 u76 76),(R Z5638 u96 96),Z2189⟩⟩,⟨⟨Z609,(R u116 Z2642 116),(R Z5029 u112 112),(R (R Z6898 u70 70) u74 74)⟩,⟨(R (R Z1314 u30 30) u58 58),(R u116 Z3117 116),(R (R Z5348 u90 90) u96 96),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R Z1844 u4 4) u52 52),Z3713,(R Z5524 u100 100),(R (R Z1844 u4 4) u52 52)⟩,⟨Z2246,(R (R Z4797 u76 76) u90 90),(R (R Z5680 u100 100) u112 112),Z2246⟩⟩,⟨⟨(R u7 Z722 7),(R Z2769 u125 125),(R Z5228 u112 112),(R (R (R Z7071 u74 74) u80 80) u88 88)⟩,⟨Z1401,Z3376,(R (R Z5390 u90 90) u112 112),Z1401⟩,⟨(R (R Z1950 u46 46) u54 54),Z3786,(R (R Z5587 u96 96) u100 100),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2262,(R (R Z4840 u76 76) u100 100),(R Z5736 u112 112),Z2262⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u126 Z2391 126),(R (R Z4940 u90 90) u100 100),Z5812⟩,⟨(R (R u20 (R Z996 u4 4) 20) u52 52),(R (R (R u57 Z2948 57) u58 58) u61 61),Z5283,(R (R Z7512 u82 82) u88 88)⟩,⟨Z1490,Z3563,(R Z5441 u96 96),Z1490⟩,⟨(R u121 Z2115 121),Z3868,(R Z5615 u96 96),(R u121 Z2115 121)⟩⟩,⟨⟨Z503,(R (R Z2556 u81 81) u97 97),(R Z4991 u100 100),(R (R Z6885 u70 70) u74 74)⟩,⟨(R u20 Z1193 20),(R u57 Z3033 57),(R (R Z5327 u90 90) u96 96),(R Z7589 u98 98)⟩,⟨Z1773,Z3653,(R Z5492 u112 112),Z1773⟩,⟨Z2222,(R Z4776 u76 76),(R Z5645 u96 96),Z2222⟩⟩,⟨⟨Z652,(R u116 Z2649 116),(R (R Z5195 u90 90) u96 96),(R Z6928 u70 70)⟩,⟨Z1370,(R u126 Z3207 126),(R (R (R Z5356 u90 90) u100 100) u112 112),Z1370⟩,⟨Z1905,Z3737,(R Z5528 u100 100),Z1905⟩,⟨Z2250,(R Z4818 u76 76),(R (R Z5689 u100 100) u112 112),Z2250⟩⟩,⟨⟨Z777,(R u126 Z2807 126),(R Z5239 u96 96),(R (R Z7078 u74 74) u80 80)⟩,⟨(R u20 Z1405 20),Z3385,(R (R Z5397 u90 90) u112 112),(R u20 Z1405 20)⟩,⟨(R (R Z1975 u70 70) u98 98),Z3805,(R (R (R Z5591 u96 96) u100 100) u112 112),(R (R Z1975 u70 70) u98 98)⟩,⟨Z2295,(R (R Z4847 u76 76) u100 100),(R Z5754 u112 112),Z2295⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z2401,(R Z4950 u90 90),Z5830⟩,⟨(R (R (R Z1072 u69 69) u81 81) u87 87),(R u121 Z2956 121),(R Z5292 u112 112),(R Z7525 u82 82)⟩,⟨(R (R Z1498 u94 94) u125 125),Z3569,(R Z5457 u112 112),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z4023 u76 76) u112 112),(R (R Z5625 u96 96) u112 112),(R (R Z2157 u46 46) u58 58)⟩⟩,⟨⟨(R (R (R (R Z540 u67 67) u73 73) u76 76) u79 79),(R (R Z2584 u52 52) u58 58),(R Z4996 u100 100),(R (R (R Z6890 u70 70) u74 74) u88 88)⟩,⟨(R u57 Z1248 57),(R u121 Z3047 121),(R (R (R Z5340 u90 90) u96 96) u100 100),Z7593⟩,⟨(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),Z3677,(R Z5510 u96 96),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103)⟩,⟨Z2233,(R (R (R Z4787 u76 76) u90 90) u100 100),(R Z5661 u100 100),Z2233⟩⟩,⟨⟨Z663,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R (R Z5201 u90 90) u112 112),(R Z6961 u70 70)⟩,⟨(R Z1393 u95 95),(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128),(R Z5367 u90 90),(R Z1393 u95 95)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u103 103),Z3763,(R Z5544 u112 112),(R (R (R Z1923 u69 69) u97 97) u103 103)⟩,⟨Z2254,(R (R Z4828 u76 76) u96 96),(R Z5703 u100 100),Z2254⟩⟩,⟨⟨(R u20 Z875 20),(R u126 Z2815 126),(R Z5249 u100 100),Z7217⟩,⟨(R u20 Z1409 20),Z3427,(R Z5406 u90 90),(R u20 Z1409 20)⟩,⟨(R u7 Z1986 7),Z3830,(R (R Z5596 u96 96) u100 100),(R u7 Z1986 7)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z4866 u76 76),(R Z5768 u112 112),(R (R Z2320 u46 46) u61 61)⟩⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R (R Z2449 u79 79) u103 103) u112 112),Z4964,(R Z5841 u112 112)⟩,⟨Z1088,(R (R u121 Z2964 121) u125 125),Z5301,(R (R (R Z7541 u82 82) u98 98) u104 104)⟩,⟨(R u1 Z1663 1),Z3593,Z5471,(R u1 Z1663 1)⟩,⟨(R Z2183 u98 98),(R (R Z4735 u76 76) u90 90),(R Z5630 u96 96),(R Z2183 u98 98)⟩⟩,⟨⟨Z565,Z2613,Z5013,(R (R Z6894 u70 70) u74 74)⟩,⟨(R (R Z1310 u30 30) u58 58),(R u127 (R u121 Z3057 121) 127),(R (R Z5344 u90 90) u96 96),(R Z7742 u98 98)⟩,⟨Z1820,Z3707,(R Z5516 u96 96),Z1820⟩,⟨Z2242,(R (R Z4791 u76 76) u90 90),(R Z5670 u100 100),Z2242⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z2744 u54 54) u61 61),Z5211,(R Z7061 u74 74)⟩,⟨Z1397,(R u64 (R u62 Z3280 62) 64),(R (R Z5375 u90 90) u112 112),Z1397⟩,⟨Z1931,Z3780,(R Z5567 u112 112),Z1931⟩,⟨Z2258,(R (R Z4832 u76 76) u96 96),(R Z5725 u112 112),Z2258⟩⟩,⟨⟨(R u20 Z926 20),(R Z2848 u56 56),Z5262,(R Z7303 u80 80)⟩,⟨(R u20 Z1414 20),Z3472,Z5429,(R u20 Z1414 20)⟩,⟨(R Z2052 u8 8),Z3840,(R Z5602 u96 96),(R Z2052 u8 8)⟩,⟨Z2336,(R (R Z4887 u76 76) u112 112),Z5777,Z2336⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u126 Z2380 126),Z4931,(R Z5798 u112 112)⟩,⟨(R u20 Z971 20),(R u57 Z2945 57),Z5275,(R (R Z7462 u80 80) u98 98)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),Z3515,(R (R Z5436 u96 96) u112 112),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96)⟩,⟨(R u57 Z2089 57),Z3861,(R (R Z5610 u96 96) u112 112),(R u57 Z2089 57)⟩⟩,⟨⟨Z456,(R u57 Z2512 57),(R Z4983 u96 96),(R (R Z6030 u70 70) u74 74)⟩,⟨(R u7 Z1137 7),(R u57 Z3021 57),(R Z5319 u90 90),(R Z7570 u98 98)⟩,⟨Z1724,Z3645,(R Z5488 u112 112),Z1724⟩,⟨Z2212,(R (R Z4768 u76 76) u90 90),(R Z5639 u96 96),Z2212⟩⟩,⟨⟨Z635,(R u116 Z2645 116),Z5031,(R (R Z6900 u70 70) u74 74)⟩,⟨Z1341,(R Z3120 u128 128),(R (R Z5350 u90 90) u96 96),Z1341⟩,⟨Z1871,Z3715,(R (R Z5525 u100 100) u112 112),Z1871⟩,⟨Z2247,(R (R Z4800 u76 76) u96 96),(R Z5683 u100 100),Z2247⟩⟩,⟨⟨Z770,(R u126 (R u120 Z2800 120) 126),Z5233,(R (R Z7072 u74 74) u80 80)⟩,⟨(R u20 Z1402 20),Z3380,(R Z5391 u90 90),(R u20 Z1402 20)⟩,⟨(R (R (R Z1972 u70 70) u98 98) u104 104),Z3787,(R (R Z5588 u96 96) u100 100),(R (R (R Z1972 u70 70) u98 98) u104 104)⟩,⟨Z2271,(R (R (R Z4842 u76 76) u100 100) u112 112),Z5738,Z2271⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u126 Z2393 126),(R Z4944 u90 90),(R Z5817 u112 112)⟩,⟨Z1023,(R u121 Z2949 121),(R Z5285 u112 112),(R (R Z7515 u82 82) u88 88)⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),Z3564,(R (R Z5447 u100 100) u112 112),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨(R u121 Z2121 121),Z3875,(R Z5617 u96 96),(R u121 Z2121 121)⟩⟩,⟨⟨Z509,Z2560,(R Z4993 u100 100),(R (R (R Z6886 u70 70) u74 74) u80 80)⟩,⟨Z1235,(R u57 Z3034 57),(R (R Z5328 u90 90) u100 100),Z7590⟩,⟨Z1787,Z3658,Z5497,Z1787⟩,⟨Z2224,(R (R Z4777 u76 76) u112 112),(R Z5648 u96 96),Z2224⟩⟩,⟨⟨Z653,(R u120 (R u116 Z2693 116) 120),(R (R Z5196 u90 90) u100 100),(R (R Z6939 u70 70) u80 80)⟩,⟨(R Z1388 u95 95),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R Z5357 u90 90) u100 100),(R Z1388 u95 95)⟩,⟨(R (R (R Z1919 u69 69) u97 97) u103 103),Z3738,(R Z5530 u100 100),(R (R (R Z1919 u69 69) u97 97) u103 103)⟩,⟨Z2251,(R (R Z4819 u76 76) u112 112),(R (R Z5691 u100 100) u112 112),Z2251⟩⟩,⟨⟨(R Z780 u8 8),(R u126 (R u120 Z2809 120) 126),(R (R Z5240 u96 96) u112 112),(R Z7097 u74 74)⟩,⟨Z1406,Z3386,(R (R Z5398 u90 90) u112 112),Z1406⟩,⟨(R (R (R Z1976 u70 70) u98 98) u104 104),Z3806,(R (R Z5592 u96 96) u100 100),(R (R (R Z1976 u70 70) u98 98) u104 104)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z4857 u76 76),Z5759,(R (R Z2316 u46 46) u61 61)⟩⟩⟩,⟨⟨⟨Z267,Z2402,(R Z4953 u96 96),Z5833⟩,⟨(R (R Z1073 u69 69) u87 87),(R u121 Z2957 121),(R Z5293 u112 112),(R (R Z7526 u82 82) u104 104)⟩,⟨Z1574,Z3570,Z5458,Z1574⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z4305 u90 90),(R Z5626 u96 96),(R (R Z2159 u46 46) u58 58)⟩⟩,⟨⟨(R (R (R (R Z541 u67 67) u73 73) u76 76) u79 79),(R (R Z2585 u54 54) u58 58),(R Z4997 u100 100),(R (R Z6891 u70 70) u74 74)⟩,⟨(R u57 Z1250 57),(R u121 Z3048 121),(R (R Z5341 u90 90) u96 96),Z7594⟩,⟨(R (R (R Z1815 u67 67) u97 97) u100 100),Z3689,(R Z5512 u96 96),(R (R (R Z1815 u67 67) u97 97) u100 100)⟩,⟨Z2236,(R (R Z4788 u76 76) u90 90),(R (R Z5665 u100 100) u112 112),Z2236⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z2719,(R Z5206 u90 90),(R (R Z6993 u70 70) u98 98)⟩,⟨Z1394,(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128),(R Z5368 u90 90),Z1394⟩,⟨Z1924,Z3775,(R Z5552 u112 112),Z1924⟩,⟨Z2255,(R (R Z4829 u76 76) u96 96),(R Z5710 u112 112),Z2255⟩⟩,⟨⟨(R u20 Z877 20),(R u126 Z2818 126),(R (R Z5251 u100 100) u112 112),Z7221⟩,⟨Z1410,Z3433,(R Z5413 u90 90),Z1410⟩,⟨(R u7 Z1987 7),Z3833,(R Z5598 u96 96),(R u7 Z1987 7)⟩,⟨Z2325,(R Z4868 u76 76),(R Z5769 u112 112),Z2325⟩⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u8 8),Z2463,(R Z4967 u100 100),(R Z5843 u112 112)⟩,⟨(R (R Z1098 u30 30) u54 54),(R u126 (R u121 Z2992 121) 126),Z5308,(R (R Z7542 u82 82) u98 98)⟩,⟨(R u1 Z1666 1),Z3594,(R Z5474 u112 112),(R u1 Z1666 1)⟩,⟨(R (R Z2186 u74 74) u98 98),(R (R Z4738 u76 76) u96 96),(R (R Z5632 u96 96) u112 112),(R (R Z2186 u74 74) u98 98)⟩⟩,⟨⟨Z569,(R Z2634 u52 52),(R Z5014 u112 112),(R (R Z6895 u70 70) u74 74)⟩,⟨(R (R Z1311 u30 30) u58 58),(R u121 Z3060 121),(R (R (R Z5345 u90 90) u96 96) u112 112),(R (R Z7743 u98 98) u104 104)⟩,⟨Z1823,Z3708,(R Z5521 u100 100),Z1823⟩,⟨Z2243,(R (R (R Z4792 u76 76) u90 90) u112 112),(R (R Z5673 u100 100) u112 112),Z2243⟩⟩,⟨⟨(R u7 Z713 7),Z2758,(R Z5215 u112 112),(R (R Z7063 u74 74) u104 104)⟩,⟨Z1398,Z3323,(R Z5380 u90 90),Z1398⟩,⟨Z1937,Z3782,(R Z5570 u112 112),Z1937⟩,⟨Z2259,(R (R Z4833 u76 76) u96 96),(R Z5732 u112 112),Z2259⟩⟩,⟨⟨Z943,(R u127 (R u120 Z2853 120) 127),Z5263,(R (R Z7401 u80 80) u82 82)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),Z3501,(R (R Z5431 u96 96) u100 100),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96)⟩,⟨(R (R Z2053 u8 8) u56 56),Z3841,(R Z5603 u96 96),(R (R Z2053 u8 8) u56 56)⟩,⟨(R Z2342 u125 125),(R Z4892 u76 76),Z5781,(R Z2342 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u126 Z2382 126),Z4935,(R Z5800 u112 112)⟩,⟨(R (R u20 Z992 20) u52 52),(R u57 Z2946 57),(R Z5278 u112 112),(R Z7491 u82 82)⟩,⟨Z1447,Z3531,(R Z5437 u96 96),Z1447⟩,⟨(R u57 Z2095 57),Z3863,(R Z5611 u96 96),(R u57 Z2095 57)⟩⟩,⟨⟨Z459,(R u57 Z2518 57),(R (R Z4984 u96 96) u112 112),(R (R Z6114 u74 74) u82 82)⟩,⟨(R u7 Z1139 7),(R u57 Z3022 57),(R (R Z5320 u90 90) u112 112),(R Z7578 u88 88)⟩,⟨Z1726,Z3647,(R Z5489 u112 112),Z1726⟩,⟨Z2216,(R (R Z4771 u76 76) u96 96),(R Z5641 u96 96),Z2216⟩⟩,⟨⟨(R (R (R Z646 u69 69) u73 73) u79 79),(R u116 Z2646 116),(R Z5040 u112 112),(R Z6925 u70 70)⟩,⟨Z1358,(R u126 Z3204 126),(R (R Z5353 u90 90) u100 100),Z1358⟩,⟨Z1879,Z3719,(R Z5526 u100 100),Z1879⟩,⟨Z2248,(R (R Z4806 u76 76) u112 112),(R (R Z5687 u100 100) u112 112),Z2248⟩⟩,⟨⟨Z771,(R u126 Z2803 126),(R (R Z5235 u96 96) u100 100),(R (R Z7075 u74 74) u80 80)⟩,⟨(R u20 Z1403 20),Z3382,(R Z5392 u90 90),(R u20 Z1403 20)⟩,⟨(R (R (R Z1973 u70 70) u98 98) u104 104),Z3789,(R (R Z5589 u96 96) u100 100),(R (R (R Z1973 u70 70) u98 98) u104 104)⟩,⟨(R (R Z2289 u100 100) u112 112),(R (R Z4843 u76 76) u100 100),Z5745,(R (R Z2289 u100 100) u112 112)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R u126 Z2394 126),(R (R Z4945 u90 90) u112 112),(R Z5821 u112 112)⟩,⟨Z1032,(R u121 Z2953 121),Z5287,(R (R Z7516 u82 82) u88 88)⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),Z3566,(R Z5448 u100 100),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨(R (R Z2131 u73 73) u97 97),Z3881,(R (R Z5618 u96 96) u112 112),(R (R Z2131 u73 73) u97 97)⟩⟩,⟨⟨Z515,(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z4994 u100 100),(R (R (R Z6887 u70 70) u74 74) u82 82)⟩,⟨(R u57 Z1239 57),(R u127 (R u121 Z3045 121) 127),(R (R Z5333 u90 90) u112 112),Z7591⟩,⟨Z1788,Z3663,Z5504,Z1788⟩,⟨Z2228,(R (R Z4784 u76 76) u90 90),(R (R Z5656 u100 100) u112 112),Z2228⟩⟩,⟨⟨Z654,(R u120 (R u116 Z2697 116) 120),(R Z5197 u90 90),(R (R (R Z6941 u70 70) u80 80) u104 104)⟩,⟨(R Z1389 u95 95),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R Z5361 u90 90) u100 100),(R Z1389 u95 95)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u103 103),Z3754,(R Z5535 u112 112),(R (R (R Z1920 u69 69) u97 97) u103 103)⟩,⟨Z2252,(R (R (R Z4826 u76 76) u96 96) u100 100),(R Z5698 u100 100),Z2252⟩⟩,⟨⟨(R Z782 u8 8),(R u126 (R u120 Z2812 120) 126),(R Z5241 u96 96),(R Z7189 u80 80)⟩,⟨Z1407,Z3417,(R (R Z5399 u90 90) u112 112),Z1407⟩,⟨(R u7 Z1981 7),Z3823,(R (R Z5593 u96 96) u100 100),(R u7 Z1981 7)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z4860 u76 76),(R Z5761 u112 112),(R (R Z2318 u46 46) u61 61)⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u8 8),Z2423,(R Z4954 u100 100),(R Z5838 u112 112)⟩,⟨Z1076,(R u121 Z2962 121),(R Z5294 u112 112),(R (R Z7539 u82 82) u98 98)⟩,⟨Z1614,Z3572,Z5462,Z1614⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z4307 u90 90),(R Z5627 u96 96),(R (R Z2161 u46 46) u58 58)⟩⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z4998 u100 100),(R (R (R Z6892 u70 70) u74 74) u95 95)⟩,⟨(R u121 Z1274 121),(R u127 (R u121 Z3055 121) 127),(R (R Z5342 u90 90) u96 96),Z7596⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),Z3691,(R (R Z5514 u96 96) u112 112),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,⟨Z2239,(R (R Z4789 u76 76) u90 90),(R Z5666 u100 100),Z2239⟩⟩,⟨⟨(R (R (R Z703 u70 70) u74 74) u94 94),(R (R Z2740 u54 54) u61 61),(R Z5209 u96 96),(R Z6995 u70 70)⟩,⟨Z1395,(R u64 (R u62 Z3276 62) 64),(R Z5371 u90 90),Z1395⟩,⟨Z1925,Z3776,Z5557,Z1925⟩,⟨Z2256,(R (R Z4830 u76 76) u96 96),(R Z5718 u112 112),Z2256⟩⟩,⟨⟨(R u20 Z879 20),Z2825,(R Z5256 u100 100),(R Z7300 u80 80)⟩,⟨(R u20 Z1411 20),Z3454,(R Z5419 u100 100),(R u20 Z1411 20)⟩,⟨(R u7 Z1990 7),Z3835,(R Z5600 u96 96),(R u7 Z1990 7)⟩,⟨Z2330,(R Z4874 u76 76),(R Z5770 u112 112),Z2330⟩⟩⟩,⟨⟨⟨(R u1 Z398 1),Z2472,(R Z4972 u112 112),(R Z5845 u112 112)⟩,⟨(R (R Z1102 u30 30) u54 54),(R u126 (R u121 Z2996 121) 126),(R (R Z5314 u90 90) u96 96),(R (R Z7547 u82 82) u104 104)⟩,⟨(R u1 Z1672 1),Z3610,Z5479,(R u1 Z1672 1)⟩,⟨(R (R Z2187 u74 74) u98 98),(R (R Z4739 u76 76) u100 100),(R (R Z5634 u96 96) u112 112),(R (R Z2187 u74 74) u98 98)⟩⟩,⟨⟨(R Z572 u4 4),(R Z2635 u52 52),Z5019,(R (R (R Z6896 u70 70) u74 74) u104 104)⟩,⟨(R Z1312 u58 58),Z3071,(R (R Z5346 u90 90) u96 96),Z7750⟩,⟨Z1829,Z3710,(R Z5522 u100 100),Z1829⟩,⟨Z2244,(R (R Z4793 u76 76) u90 90),(R Z5674 u100 100),Z2244⟩⟩,⟨⟨(R u7 Z714 7),(R Z2766 u125 125),Z5220,(R Z7064 u74 74)⟩,⟨(R u20 Z1399 20),Z3341,(R (R Z5383 u90 90) u112 112),(R u20 Z1399 20)⟩,⟨(R (R Z1945 u46 46) u54 54),Z3783,Z5575,(R (R Z1945 u46 46) u54 54)⟩,⟨Z2260,(R (R Z4834 u76 76) u96 96),(R Z5733 u112 112),Z2260⟩⟩,⟨⟨(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87),(R u127 (R u120 Z2856 120) 127),Z5266,(R (R Z7407 u80 80) u82 82)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),Z3503,(R Z5432 u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R (R Z2054 u8 8) u56 56),Z3854,(R Z5604 u96 96),(R (R Z2054 u8 8) u56 56)⟩,⟨(R Z2344 u125 125),(R Z4899 u76 76),Z5784,(R Z2344 u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12491 ok12491)
