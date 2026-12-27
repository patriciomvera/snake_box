import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s14652 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 1130534361105285182) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 98530627489893313900199942) (lf 3318163) (lf 1116992771199598646)) (node (node (lf 6375612447) (lf 909811792090447892) (lf 6375612447) (lf 6375612447)) (lf 66526426882133) (lf 3195205) (lf 119853881704512)) (node (node (lf 103915728511147) (lf 7453376403172240179226) (lf 103915728511147) (lf 103915728511147)) (lf 61029942616135) (lf 6641602571436743295004) (lf 8855473108646722584676)) (node (node (lf 105015777091751) (lf 855780690787549232) (lf 105015777091751) (lf 105015777091751)) (lf 2056439) (lf 918828890439909420) (lf 138004682096662))) (node (node (node (lf 647199) (lf 101158828015628) (lf 647199) (lf 647199)) (lf 14631403723) (lf 3195157) (lf 1116992771602710582)) (node (node (lf 1297054836638056464) (lf 909823886718533652) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 52232909840411) (lf 3539285) (lf 1117024657037197376)) (node (node (lf 11879702699) (lf 1071944679627227168) (lf 11879702699) (lf 11879702699)) (lf 7047274597) (lf 819740901202378780) (lf 134700509380620)) (node (node (lf 12416639157) (lf 1071957873766760504) (lf 12416639157) (lf 12416639157)) (lf 8121147495) (lf 837768491032854580) (lf 1103483074513403936))) (node (node (node (lf 10256777044239291965446) (lf 87965493886988) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 1966284) (lf 3178785) (lf 112155286896704)) (node (node (lf 127005875364007) (lf 828753594659684374) (lf 127005875364007) (lf 127005875364007)) (lf 1826911) (lf 3506533) (lf 9150539935839179931724)) (node (node (lf 11879694508) (lf 6979878948) (lf 11879694508) (lf 11879694508)) (lf 16175177957) (lf 1080949679992668188) (lf 138004682096652)) (node (lf 12685107381) (lf 13872496543862660726840) (lf 9150503893848021368884) (lf 1130500274633703462))) (node (node (node (lf 119859250970779) (lf 972878680487821324) (lf 119859250970779) (lf 119859250970779)) (lf 134155184308437) (lf 3375413) (lf 981901273039798336)) (node (node (lf 1333122668064800806) (lf 7453205266386399789082) (lf 1333122668064800806) (lf 1333122668064800806)) (lf 7181475939) (lf 3506547) (lf 1117009263874359380)) (node (node (lf 1387139475112755220) (lf 855775195645329446) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 16040902830) (lf 8412535047308448284716) (lf 134706147213332)) (node (lf 105015575691422) (lf 1810621) (lf 8043618185729653817398) (lf 1130514568956166192)))) (node (node (node (node (lf 106507) (lf 1103500669249847366) (lf 106507) (lf 106507)) (lf 1884359) (lf 3178765) (lf 954863185017077814)) (node (node (lf 4228112407) (lf 855771894291628052) (lf 4228112407) (lf 4228112407)) (lf 12691900403601495457864) (lf 3227975) (lf 1035953265466703936)) (node (node (lf 1062952877965025450) (lf 972865486348124192) (lf 1062952877965025450) (lf 1062952877965025450)) (lf 108203214782563847118798886) (lf 7527046286976412385308) (lf 125352782151780)) (node (node (lf 1107989974220161190) (lf 8191264192615101841456) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 2056419) (lf 981879285223211052) (lf 1130494776270176282))) (node (node (node (lf 2214731789) (lf 118753161543692) (lf 2214731789) (lf 2214731789)) (lf 1679437) (lf 3211543) (lf 1026922976333267002)) (node (node (lf 1319071) (lf 972878680487821332) (lf 1319071) (lf 1319071)) (lf 122610245001371) (lf 3440987) (lf 1026937269984591944)) (node (node (lf 11745452199) (lf 1071947978161569828) (lf 11745452199) (lf 11745452199)) (lf 66528037642341) (lf 8043618171436002656284) (lf 16844619788)) (node (node (lf 136351858475188) (lf 8191327250706466537534) (lf 136351858475188) (lf 136351858475188)) (lf 8523800663) (lf 954862082686713908) (lf 1103500666699710496))) (node (node (node (lf 1777849) (lf 111055640756236) (lf 1777849) (lf 1777849)) (lf 6107619411) (lf 3227943) (lf 125351037042752)) (node (node (lf 126456052433063) (lf 909823886718533654) (lf 126456052433063) (lf 126456052433063)) (lf 12913148743045081579550) (lf 3457383) (lf 9150611993433217990732)) (node (node (lf 3691421747) (lf 7453250308979743342630) (lf 3691421747) (lf 3691421747)) (lf 15906480301) (lf 9150611967044938924060) (lf 137999446966292)) (node (lf 12685058205) (lf 1121531563521802424) (lf 9150566944242804670516) (lf 1130525563401519142))) (node (node (node (lf 18143888187405) (lf 999910174259494924) (lf 18143888187405) (lf 18143888187405)) (lf 52232775720983) (lf 3506485) (lf 1080980466318344256)) (node (node (lf 90068884478223274941366282) (lf 972862187813240858) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 57731139264581) (lf 3449251) (lf 981902374967394390)) (node (node (lf 134152768102578) (lf 909818391173873702) (lf 134152768102578) (lf 134152768102578)) (lf 132507124990128) (lf 837764095804915756) (lf 137999446966294)) (node (lf 4765294659) (lf 1040505) (lf 8855274924974350483510) (lf 1130507972423172152)))) (node (node (node (node (lf 42334217805837) (lf 1130534361910591562) (lf 42334217805837) (lf 42334217805837)) (lf 57729259987013) (lf 3293453) (lf 981884781439172662)) (node (node (lf 12819112095) (lf 1071944679626637332) (lf 12819112095) (lf 12819112095)) (lf 16711885015) (lf 3440973) (lf 125352782102592)) (node (node (lf 3288719403) (lf 7969759139746015428640) (lf 3288719403) (lf 3288719403)) (lf 131407143297191) (lf 8486276978811053899804) (lf 1080990362862747750)) (node (node (lf 66524279136309) (lf 855785091249979448) (lf 66524279136309) (lf 66524279136309)) (lf 1859763) (lf 1116987273641803820) (lf 1130507970409906202))) (node (node (node (lf 1812111379) (lf 111055640641548) (lf 1812111379) (lf 1812111379)) (lf 182524098150412) (lf 3326231) (lf 102263037624378)) (node (node (lf 3557072931) (lf 909831583300042772) (lf 3557072931) (lf 3557072931)) (lf 14832853205) (lf 3277151) (lf 1035953265466703944)) (node (node (lf 16040452263) (lf 93465468026916) (lf 16040452263) (lf 16040452263)) (lf 8121032805) (lf 963856087936139292) (lf 138000520839180)) (node (node (lf 105016045559979) (lf 130849266532420) (lf 105016045559979) (lf 105016045559979)) (lf 7986667575) (lf 1035926877187342388) (lf 138000118136868))) (node (node (node (lf 85231410240267290920763402) (lf 909818389160312844) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 48933972254741) (lf 3522857) (lf 8456306752)) (node (node (lf 3825606695) (lf 972881979022753814) (lf 3825606695) (lf 3825606695)) (lf 122610177982622) (lf 3457387) (lf 1117004866230616140)) (node (node (lf 12282405043) (lf 828753595465138214) (lf 12282405043) (lf 12282405043)) (lf 69826572574823) (lf 1116978477951549468) (lf 134702522892308)) (node (lf 69823350956087) (lf 2056429) (lf 1026919679543509044) (lf 1130500274902138922))) (node (node (node (lf 120957017759898) (lf 130849266532364) (lf 120957017759898) (lf 120957017759898)) (lf 122610110881991) (lf 3522871) (lf 1026938369496236096)) (node (node (lf 102266259734699) (lf 7453277323980437848090) (lf 102266259734699) (lf 102266259734699)) (lf 13134550210374361710628) (lf 3187075) (lf 1117010363788755030)) (node (node (lf 34638441930791) (lf 7453313361573549899818) (lf 34638441930791) (lf 34638441930791)) (lf 811059) (lf 963864884029161516) (lf 134702522892310)) (node (lf 46734412161093) (lf 991297) (lf 918834384642506806) (lf 1103500668310323256)))) (node (node (node (node (lf 9887797121271134789642) (lf 134706147213416) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 1663051) (lf 3260687) (lf 1035927978309894198)) (node (node (lf 14966841503) (lf 909818389160312852) (lf 14966841503) (lf 14966841503)) (lf 1777877) (lf 3391829) (lf 126452293746752)) (node (node (lf 4228243499) (lf 7453340377673756033056) (lf 4228243499) (lf 4228243499)) (lf 1108012517094375590) (lf 8412526031313100505116) (lf 1117024657439916144)) (node (node (lf 4362543157) (lf 7969903268128231079992) (lf 4362543157) (lf 4362543157)) (lf 2007269) (lf 8043600170231632674868) (lf 134700912115744))) (node (node (node (lf 1243039678521843730) (lf 909811792090447884) (lf 1243039678521843730) (lf 1243039678521843730)) (lf 7449731147) (lf 3277083) (lf 1026922978078392378)) (node (node (lf 6778429477) (lf 909811792090447894) (lf 6778429477) (lf 6778429477)) (lf 1810589) (lf 3375461) (lf 126452293746760)) (node (node (lf 7583703085) (lf 909828284765110308) (lf 7583703085) (lf 7583703085)) (lf 8121032777) (lf 1080949679992602652) (lf 138002265882636)) (node (node (lf 9224227824150620029082) (lf 1071967769371410506) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 16577781975) (lf 98964502741044) (lf 134704670638116))) (node (node (node (lf 102265185861787) (lf 909823886718533644) (lf 102265185861787) (lf 102265185861787)) (lf 1098999269854716114) (lf 3309867) (lf 112157300195392)) (node (node (lf 7046897701) (lf 122052770775062) (lf 7046897701) (lf 7046897701)) (lf 1810593) (lf 3482023) (lf 981901275455766612)) (node (node (lf 31339638464533) (lf 8191183122324250886182) (lf 31339638464533) (lf 31339638464533)) (lf 132507192058031) (lf 9150395803058917769260) (lf 134703730999316)) (node (lf 860289795624386718) (lf 2007261) (lf 1080962875072053300) (lf 1130525563669954602))) (node (node (node (lf 120958896832669) (lf 118753161560084) (lf 120958896832669) (lf 120958896832669)) (lf 1108004270019068102) (lf 3309887) (lf 1117010363385823296)) (node (node (lf 26941055131661) (lf 828747000811290650) (lf 26941055131661) (lf 26941055131661)) (lf 16376439010) (lf 85766202163207) (lf 119855224012890)) (node (node (lf 93696104730989123407855654) (lf 93465468239914) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 2056437) (lf 1116987273641459756) (lf 134704670638102)) (node (lf 11953940565910847266882) (lf 3195139) (lf 1026920777310011446) (lf 1130512370872401982))))) (node (node (node (node (node (lf 188423) (lf 134703462531140) (lf 188423) (lf 188423)) (lf 98531217785703672605851654) (lf 3350935) (lf 100064014368822)) (node (node (lf 2080595991) (lf 972862187813158932) (lf 2080595991) (lf 2080595991)) (lf 66526426882121) (lf 3260741) (lf 1080983764853276736)) (node (node (lf 103365905588394) (lf 8191264180520473935898) (lf 103365905588394) (lf 103365905588394)) (lf 61029942616103) (lf 6715389547731715719196) (lf 9150621013826612281444)) (node (node (lf 9076653869361651925158) (lf 7453340386469849055280) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 2023651) (lf 8412670155297269645356) (lf 1103469879971020826))) (node (node (node (lf 81605370723245044590002182) (lf 104457765552140) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 1671371) (lf 3227925) (lf 102259413745722)) (node (node (lf 10625612834976808796176) (lf 96764002959380) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 1558297154224275482) (lf 3178841) (lf 131949851967552)) (node (node (lf 11879702695) (lf 828753594659684388) (lf 11879702695) (lf 11879702695)) (lf 7584161895) (lf 819740902544556060) (lf 137999044263948)) (node (node (lf 136901614297269) (lf 972881979022803006) (lf 136901614297269) (lf 136901614297269)) (lf 8121147479) (lf 837768495193604148) (lf 1130507970812559392))) (node (node (node (lf 84023517546408279781031942) (lf 909815090625380364) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1728595) (lf 3211553) (lf 116553870278720)) (node (node (lf 12215238823) (lf 909818389160312854) (lf 12215238823) (lf 12215238823)) (lf 52232909938767) (lf 3539301) (lf 954875279644983372)) (node (node (lf 16107577518) (lf 122052770775076) (lf 16107577518) (lf 16107577518)) (lf 16175177933) (lf 1116978477548503068) (lf 134700509380628)) (node (lf 12685107373) (lf 136905708437720) (lf 9150539922645040398388) (lf 1130507971215212582))) (node (node (node (lf 18143888236565) (lf 104458168549388) (lf 18143888236565) (lf 18143888236565)) (lf 1761367) (lf 3391797) (lf 1026937269984591936)) (node (node (lf 1400875) (lf 7969714100451206758426) (lf 1400875) (lf 1400875)) (lf 7181492323) (lf 3252619) (lf 116556689129556)) (node (node (lf 103916265447603) (lf 891803992664358950) (lf 103916265447603) (lf 103916265447603)) (lf 1974385) (lf 819749698637578284) (lf 138004682096660)) (node (lf 35738356228145) (lf 1126034063100707004) (lf 8412553067204515938358) (lf 1130525564072607792)))) (node (node (node (node (lf 221195) (lf 134703462809670) (lf 221195) (lf 221195)) (lf 15436792007) (lf 3195149) (lf 9150548930943806783542)) (node (node (lf 6375596055) (lf 909815090625380372) (lf 6375596055) (lf 6375596055)) (lf 14564384981) (lf 3260743) (lf 125351439925312)) (node (node (lf 129754989961386) (lf 6789149504627947126816) (lf 129754989961386) (lf 129754989961386)) (lf 108203214755541699262988326) (lf 7822194192156302082076) (lf 1080989263351119972)) (node (node (lf 1515577) (lf 8191327243009885143088) (lf 1515577) (lf 1515577)) (lf 2056403) (lf 8855464070661142249516) (lf 1130496975293464602))) (node (node (node (lf 3288473613) (lf 122052099080204) (lf 3288473613) (lf 3288473613)) (lf 42336231399437) (lf 3227927) (lf 102261695447098)) (node (node (lf 1319069) (lf 999900278654697492) (lf 1319069) (lf 1319069)) (lf 9224371956933029675210) (lf 3490139) (lf 1117009263874179144)) (node (node (lf 12819226795) (lf 828755793682972708) (lf 12819226795) (lf 12819226795)) (lf 62129454227529) (lf 837755299711893532) (lf 134701314785292)) (node (node (lf 1531963) (lf 1071961172301643838) (lf 1531963) (lf 1531963)) (lf 8523800631) (lf 963869282075672628) (lf 1130525562998865952))) (node (node (node (lf 14497022112) (lf 118753161674764) (lf 14497022112) (lf 14497022112)) (lf 14430150867) (lf 3309863) (lf 126450682888256)) (node (node (lf 3288653861) (lf 972874282441244694) (lf 3288653861) (lf 3288653861)) (lf 12913288357382309134366) (lf 3539303) (lf 1026932873683042380)) (node (node (lf 3959857203) (lf 6789194543922755797030) (lf 3959857203) (lf 3959857203)) (lf 1080994217999302828) (lf 1026906485403975708) (lf 16441966612)) (node (lf 12684992669) (lf 136905573990584) (lf 981883683269722164) (lf 134701315325990))) (node (node (node (lf 1279039888305635348) (lf 1071967769371164684) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 48934106488855) (lf 3522869) (lf 1117009263874179136)) (node (node (lf 90068884532267570048622602) (lf 6789149501329412243482) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 57731139018789) (lf 3473785) (lf 1035945570495938646)) (node (node (lf 134153036538034) (lf 7453277332776530870314) (lf 134153036538034) (lf 134153036538034)) (lf 974947) (lf 837764097147093036) (lf 134701314785302)) (node (lf 5033730115) (lf 1040497) (lf 9150422830154240180278) (lf 134702522990648)))) (node (node (node (node (lf 9887652997286160605194) (lf 134704670769240) (lf 9887652997286160605194) (lf 9887652997286160605194)) (lf 57730333745223) (lf 3162383) (lf 9150566945342316298294)) (node (node (lf 14966595743) (lf 96760244764692) (lf 14966595743) (lf 14966595743)) (lf 1777879) (lf 3457357) (lf 126450951569472)) (node (node (lf 3288719399) (lf 7453277327278972731424) (lf 3288719399) (lf 3288719399)) (lf 135805189808295) (lf 774704904928591900) (lf 1117019159881777254)) (node (node (lf 4362543159) (lf 999900278654795832) (lf 4362543159) (lf 4362543159)) (lf 1728691) (lf 1080958477025542188) (lf 1130514567479771162))) (node (node (node (lf 1812127763) (lf 118753161560076) (lf 1812127763) (lf 1812127763)) (lf 129757137707210) (lf 3162395) (lf 1026922976333332538)) (node (node (lf 6778298403) (lf 104460584468500) (lf 6778298403) (lf 6778298403)) (lf 14832853149) (lf 3318163) (lf 1117018059967332424)) (node (node (lf 16040583343) (lf 909823886718533668) (lf 16040583343) (lf 16040583343)) (lf 7047258185) (lf 981870486714056732) (lf 134702522892300)) (node (node (lf 105016045559963) (lf 972886378143219782) (lf 105016045559963) (lf 105016045559963)) (lf 16712130791) (lf 98963160563764) (lf 134702522892324))) (node (node (node (lf 85232590831888008332066826) (lf 909820588183601164) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 1531272257522516036) (lf 3195179) (lf 963882476215304256)) (node (node (lf 7046832167) (lf 111055641018390) (lf 7046832167) (lf 7046832167)) (lf 1827037) (lf 3506539) (lf 9150548947436481200212)) (node (node (lf 12550840499) (lf 7305739406784581795878) (lf 12550840499) (lf 12550840499)) (lf 69826438324327) (lf 6715425585324827770924) (lf 138001057775636)) (node (lf 69823216705591) (lf 2056413) (lf 1035926878798266420) (lf 1130504672948715562))) (node (node (node (lf 990895282853224602) (lf 2416099348) (lf 990895282853224602) (lf 990895282853224602)) (lf 122609976631495) (lf 3359035) (lf 1035945568885194816)) (node (node (lf 12483674283) (lf 7969786158045244817434) (lf 12483674283) (lf 12483674283)) (lf 1603336999258325028) (lf 3219847) (lf 1026940570264436826)) (node (node (lf 34638441930775) (lf 828755796904312874) (lf 34638441930775) (lf 34638441930775)) (lf 679987) (lf 981879282807078956) (lf 138001460477974)) (node (lf 55530505183301) (lf 925761) (lf 954863182198341686) (lf 1130525564609478712)))) (node (node (node (node (lf 139275) (lf 2416082956) (lf 139275) (lf 139275)) (lf 58829979623499) (lf 3293455) (lf 1116992771199942710)) (node (node (lf 999903581619609754) (lf 91266444738580) (lf 999903581619609754) (lf 999903581619609754)) (lf 16711885013) (lf 3424597) (lf 131948912394304)) (node (node (lf 4228243495) (lf 7969849211738563002400) (lf 4228243495) (lf 4228243495)) (lf 62129454243941) (lf 9150395794262824747036) (lf 16441835532)) (node (node (lf 66524816023605) (lf 909828286778523704) (lf 66524816023605) (lf 66524816023605)) (lf 2007253) (lf 8412535051706494795828) (lf 1130494776672829472))) (node (node (node (lf 1243039680132456466) (lf 972862187813158924) (lf 1243039680132456466) (lf 1243039680132456466)) (lf 6375989319) (lf 3293467) (lf 102263037968442)) (node (node (lf 55528894341157) (lf 972862187813158934) (lf 55528894341157) (lf 55528894341157)) (lf 14832804045) (lf 3391845) (lf 1117024657037197384)) (node (node (lf 7583834161) (lf 1071957873766367268) (lf 7583834161) (lf 7583834161)) (lf 61030076604459) (lf 1116978477548437532) (lf 134704670638092)) (node (node (lf 9224227824150619963546) (lf 8781650096957661364312) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 16577650871) (lf 1026919677798449204) (lf 16442523684))) (node (node (node (lf 119857371906203) (lf 972874282441244684) (lf 119857371906203) (lf 119857371906203)) (lf 1098999269854716114) (lf 3326251) (lf 1117004865827602496)) (node (node (lf 7046897713) (lf 130849266532374) (lf 7046897713) (lf 7046897713)) (lf 1777825) (lf 3359091) (lf 9150611997831264501844)) (node (node (lf 1387139475112869924) (lf 828753597881057318) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 16108085478) (lf 810742499382820908) (lf 134704670638100)) (node (lf 105015844192430) (lf 2007229) (lf 1116991672091082804) (lf 138000118644778))) (node (node (node (lf 1302559) (lf 6979502100) (lf 1302559) (lf 1302559)) (lf 1108007568621101254) (lf 3350935) (lf 117656200593472)) (node (node (lf 24741897609229) (lf 855768596159643674) (lf 24741897609229) (lf 24741897609229)) (lf 134156258156770) (lf 837764092583575559) (lf 1080983765792981082)) (node (node (lf 93696104703966975552176150) (lf 7969903260431649685546) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 2007267) (lf 94566456229932) (lf 138003608223766)) (node (lf 11953940565911115702338) (lf 3227907) (lf 1035927976698970166) (lf 1130514569895690302))))) (node (node (node (node (node (lf 319495) (lf 134704670638148) (lf 319495) (lf 319495)) (lf 98531217821732469624815622) (lf 3514795) (lf 100064014434358)) (node (node (lf 4228112411) (lf 84669374873620) (lf 4228112411) (lf 4228112411)) (lf 66526426865737) (lf 3162439) (lf 1117012562409111616)) (node (node (lf 1062952877965025450) (lf 8781559990880253329434) (lf 1062952877965025450) (lf 1062952877965025450)) (lf 57731273252903) (lf 6862963500321660567580) (lf 1035953267077333092)) (node (node (lf 1107989974287311026) (lf 855780693203468336) (lf 1107989974287311026) (lf 1107989974287311026)) (lf 2023635) (lf 954857687458938924) (lf 1130491477735243802))) (node (node (node (lf 1433759) (lf 4563566604) (lf 1433759) (lf 1433759)) (lf 14631403723) (lf 3277077) (lf 963872580610555962)) (node (node (lf 1297071879269629968) (lf 855785088431357972) (lf 1297071879269629968) (lf 1297071879269629968)) (lf 1558295504352788506) (lf 3342681) (lf 136347898544192)) (node (node (lf 12819243183) (lf 909818389160312868) (lf 12819243183) (lf 12819243183)) (lf 8121032807) (lf 837755296893321244) (lf 134700912082956)) (node (node (lf 16711622839) (lf 7969885257028256448574) (lf 16711622839) (lf 16711622839)) (lf 8121147447) (lf 98960878862388) (lf 134700912377888))) (node (node (node (lf 1515681) (lf 972865486348091404) (lf 1515681) (lf 1515681)) (lf 5839167571) (lf 3244321) (lf 117653516124224)) (node (node (lf 15436464295) (lf 909820588183601174) (lf 15436464295) (lf 15436464295)) (lf 69825364451415) (lf 3359079) (lf 963882478899740748)) (node (node (lf 16107577516) (lf 130849266532388) (lf 16107577516) (lf 16107577516)) (lf 16175177901) (lf 981870489130188828) (lf 137999044263956)) (node (lf 12685107357) (lf 136905708437688) (lf 954862085505450036) (lf 1103490771497566246))) (node (node (node (lf 18143888236557) (lf 909831583300042764) (lf 18143888236557) (lf 18143888236557)) (lf 48934106587159) (lf 3424565) (lf 1035944469373550656)) (node (node (lf 58827831877675) (lf 720660609754202138) (lf 58827831877675) (lf 58827831877675)) (lf 15504023779) (lf 3375481) (lf 1080980467258097748)) (node (node (lf 1098981675520925874) (lf 7969903258232626429990) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 16175194349) (lf 837764092986343468) (lf 137999044263958)) (node (lf 35738356162593) (lf 8523735103) (lf 8486340043499488362550) (lf 1130534360165761072)))) (node (node (node (node (lf 352267) (lf 1103512763877933126) (lf 352267) (lf 352267)) (lf 15436792007) (lf 3244301) (lf 963870384271835190)) (node (node (lf 6375858207) (lf 972865486348091412) (lf 6375858207) (lf 6375858207)) (lf 136903762043093) (lf 3342663) (lf 1080989262411497536)) (node (node (lf 129754989985965) (lf 7453232291282698944544) (lf 129754989985965) (lf 129754989985965)) (lf 108203214782563847118569510) (lf 8043555121041219354652) (lf 1117018060370149476)) (node (node (lf 35737953558581) (lf 855785088834060344) (lf 35737953558581) (lf 35737953558581)) (lf 2056371) (lf 9150611975841031946284) (lf 1130500273828397082))) (node (node (node (lf 3288604689) (lf 6979485708) (lf 3288604689) (lf 3288604689)) (lf 182524098199620) (lf 3277079) (lf 1080966172667019322)) (node (node (lf 2885984291) (lf 1071957873766367252) (lf 2885984291) (lf 2885984291)) (lf 9224371956933029675162) (lf 3539291) (lf 116556688949320)) (node (node (lf 16040452267) (lf 909820588183601188) (lf 16040452267) (lf 16040452267)) (lf 7584161893) (lf 837755301054070812) (lf 137999849668620)) (node (node (lf 34638576050203) (lf 111057654333508) (lf 34638576050203) (lf 34638576050203)) (lf 7986798679) (lf 981883680853590068) (lf 134700912672800))) (node (node (node (lf 1269787) (lf 6979616780) (lf 1269787) (lf 1269787)) (lf 14698586323) (lf 3408169) (lf 131948912115776)) (node (node (lf 3825524773) (lf 909828284765110294) (lf 3825524773) (lf 3825524773)) (lf 14967070935) (lf 3359083) (lf 1117004865827848268)) (node (node (lf 3557187619) (lf 7453277330577507614758) (lf 3557187619) (lf 3557187619)) (lf 62129856929895) (lf 1116978477548781596) (lf 134701314785300)) (node (lf 35738356244535) (lf 2056411) (lf 8855464075059188760628) (lf 1103512761730449446))) (node (node (node (lf 1279039888305586188) (lf 999917870841004044) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 52232641372183) (lf 3359031) (lf 116556688949312)) (node (node (lf 90068884532267569981440010) (lf 7453232287984164061210) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 1603338648727339076) (lf 3506553) (lf 117656200757334)) (node (node (lf 134153036562613) (lf 7969786166841337839658) (lf 134153036562613) (lf 134153036562613)) (lf 974899) (lf 918828887084367916) (lf 138000118136854)) (node (lf 5033746499) (lf 1040449) (lf 837769594705231926) (lf 1103490772705525816)))) (node (node (node (node (lf 9887797112474236461066) (lf 138003608305758) (lf 9887797112474236461066) (lf 9887797112474236461066)) (lf 57730333745221) (lf 3211535) (lf 981884782781349942)) (node (node (lf 12819095707) (lf 6979616788) (lf 12819095707) (lf 12819095707)) (lf 16711885015) (lf 3490125) (lf 1080990361923141696)) (node (node (lf 4228259887) (lf 7969786161343779700768) (lf 4228259887) (lf 4228259887)) (lf 1108016365720846534) (lf 8855211860285916020764) (lf 131949851967594)) (node (node (lf 66524816023607) (lf 1071957873766465592) (lf 66524816023607) (lf 66524816023607)) (lf 9224480056518695862450) (lf 1116987274044571692) (lf 137999044902938))) (node (node (node (lf 46732801187861) (lf 855768595756695564) (lf 46732801187861) (lf 46732801187861)) (lf 5302214727) (lf 3195163) (lf 963872583295090746)) (node (node (lf 3557138469) (lf 122052770775060) (lf 3557138469) (lf 3557138469)) (lf 1810645) (lf 3342687) (lf 125352782102600)) (node (node (lf 1450033) (lf 972874282441244708) (lf 1450033) (lf 1450033)) (lf 8121098345) (lf 1026906483658850332) (lf 138001460477964)) (node (node (lf 105015911211163) (lf 8191327257303536304202) (lf 105015911211163) (lf 105015911211163)) (lf 16712130775) (lf 1080962874132135988) (lf 138001460477988))) (node (node (node (lf 102815008792731) (lf 972870983906312204) (lf 102815008792731) (lf 102815008792731)) (lf 1531272257522515988) (lf 3244331) (lf 981896874993221696)) (node (node (lf 3825606693) (lf 972888576092618774) (lf 3825606693) (lf 3825606693)) (lf 1827033) (lf 3285391) (lf 963886876946251860)) (node (node (lf 12550856883) (lf 7453313359374526644262) (lf 12550856883) (lf 12550856883)) (lf 69826438324303) (lf 810742495222071340) (lf 16442228756)) (node (lf 96111964126363120197550110) (lf 2056381) (lf 1116991671688314932) (lf 1130507971483648042))) (node (node (node (lf 990895282853224602) (lf 4563582996) (lf 990895282853224602) (lf 990895282853224602)) (lf 999917878962176198) (lf 3522875) (lf 117654858416192)) (node (node (lf 1417261) (lf 7453313352777456877594) (lf 1417261) (lf 1417261)) (lf 1603338648727093284) (lf 3416479) (lf 1035947769519194202)) (node (node (lf 31339772698647) (lf 855777392252665898) (lf 31339772698647) (lf 31339772698647)) (lf 1666396739890462770) (lf 1026915279751872556) (lf 16442228758)) (node (lf 55531042054213) (lf 3162371) (lf 963870381587300406) (lf 134702523285560)))) (node (node (node (node (lf 385041) (lf 91262015406092) (lf 385041) (lf 385041)) (lf 58829979639883) (lf 3326223) (lf 100064014712886)) (node (node (lf 1318945) (lf 855777391849848852) (lf 1318945) (lf 1318945)) (lf 2040025) (lf 3473749) (lf 136347495776320)) (node (node (lf 7449468967) (lf 909815090625675296) (lf 7449468967) (lf 7449468967)) (lf 66527500755045) (lf 6863008536317934354460) (lf 16844488716)) (node (node (lf 8120639541) (lf 8191327247407931654200) (lf 8120639541) (lf 8120639541)) (lf 2007221) (lf 9150404814656219037748) (lf 1130496975696117792))) (node (node (node (lf 10256632915856606773254) (lf 84669374873612) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 7449862223) (lf 3375389) (lf 1080966173606936634)) (node (node (lf 6912663591) (lf 909815090625380374) (lf 6912663591) (lf 6912663591)) (lf 14832803997) (lf 3424613) (lf 131949851967560)) (node (node (lf 91882494649641645491191824) (lf 909831583300042788) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1630363545429098538) (lf 85770363207708) (lf 138003608223756)) (node (node (lf 9224218816401005428890) (lf 1071978764487688286) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 2039929) (lf 1116991671688036404) (lf 138004682096676))) (node (node (node (lf 981886983952629915) (lf 96764002959372) (lf 981886983952629915) (lf 981886983952629915)) (lf 134154915848402) (lf 3457325) (lf 112158642372672)) (node (node (lf 10920940896786848202788) (lf 7010483408616565243930) (lf 10920940896786848202788) (lf 10920940896786848202788)) (lf 122060556402848) (lf 3391859) (lf 1026937271729553492)) (node (node (lf 1387139475112869908) (lf 8781478932684030279718) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 16108085422) (lf 6863008545114027376684) (lf 134705073340436)) (node (lf 105015844192414) (lf 1941725) (lf 837769590544482358) (lf 1130534359763107882))) (node (node (node (lf 2214846491) (lf 765696601867108372) (lf 2214846491) (lf 2214846491)) (lf 1777753) (lf 3547567) (lf 1026940568519524416)) (node (node (lf 26941055082509) (lf 7453340374375221149722) (lf 26941055082509) (lf 26941055082509)) (lf 16376496357) (lf 837769590141796359) (lf 1117012562812010586)) (node (node (lf 93696104730988573316399126) (lf 8191327239711350259754) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 2007251) (lf 954857684640268332) (lf 16442523670)) (node (lf 56630687899719) (lf 3260675) (lf 100062672191542) (lf 1130525565012131902))))) (node (node (node (node (node (lf 581639) (lf 16442523716) (lf 581639) (lf 581639)) (lf 1753287) (lf 3547567) (lf 918834387998048310)) (node (node (lf 6375596059) (lf 765699900402040852) (lf 6375596059) (lf 6375596059)) (lf 1549287205854937160) (lf 3211591) (lf 119855223881792)) (node (node (lf 129754184655018) (lf 909815090625413152) (lf 129754184655018) (lf 129754184655018)) (lf 61029808136231) (lf 774704902110019612) (lf 1080989262411546724)) (node (node (lf 1107986675685277862) (lf 7969903263730184568880) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 2023603) (lf 8855401020266358947884) (lf 137999044345882))) (node (node (node (lf 1425566) (lf 111055640625164) (lf 1425566) (lf 1425566)) (lf 1786059) (lf 3162391) (lf 981886979388473402)) (node (node (lf 10805829789) (lf 909828284765110292) (lf 10805829789) (lf 10805829789)) (lf 122610245066907) (lf 3359067) (lf 112158642372680)) (node (node (lf 16040468655) (lf 91266444738596) (lf 16040468655) (lf 16040468655)) (lf 7047274569) (lf 7527109337371195686940) (lf 137999446966284)) (node (node (lf 16711622837) (lf 7969903271426765963326) (lf 16711622837) (lf 16711622837)) (lf 8523800679) (lf 918833285130879028) (lf 1130514567882424352))) (node (node (node (lf 1777825) (lf 87967909806092) (lf 1777825) (lf 1777825)) (lf 6107603027) (lf 3277089) (lf 119852807815232)) (node (node (lf 15436529831) (lf 972870983906312214) (lf 15436529831) (lf 15436529831)) (lf 69825364451407) (lf 3408231) (lf 981896877409255500)) (node (node (lf 1466419) (lf 6789167522324991524902) (lf 1466419) (lf 1466419)) (lf 15906676909) (lf 8855464061865049227292) (lf 134700912082964)) (node (lf 12685058221) (lf 1121531563521802424) (lf 9150548929844295155764) (lf 1130514568285077542))) (node (node (node (lf 15944730714125) (lf 972881979022753804) (lf 15944730714125) (lf 15944730714125)) (lf 52232775721031) (lf 3473717) (lf 116555346772032)) (node (node (lf 90067113590792198824411146) (lf 909811792090529818) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 1876069) (lf 3408249) (lf 1117009264277127252)) (node (node (lf 1098981675520925874) (lf 8191264187117543702566) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 16175194289) (lf 8043618180232095678508) (lf 134700912082966)) (node (lf 4362592289) (lf 69826438225983) (lf 837769593363054646) (lf 1103486374658949176)))) (node (node (node (node (lf 614411) (lf 1130525565817438282) (lf 614411) (lf 614411)) (lf 48933166964805) (lf 3260685) (lf 8486484158687564480566)) (node (node (lf 10805829787) (lf 87967909806100) (lf 10805829787) (lf 10805829787)) (lf 14564384981) (lf 3457353) (lf 1117018059967332416)) (node (node (lf 1433647) (lf 7453250305681208459296) (lf 1433647) (lf 1433647)) (lf 127008828350631) (lf 8412490002516081475612) (lf 126452293779558)) (node (node (lf 3825655861) (lf 7453340390867895566392) (lf 3825655861) (lf 3825655861)) (lf 1859795) (lf 1026915281496997932) (lf 1130504671874973722))) (node (node (node (lf 1543675923) (lf 130849265844236) (lf 1543675923) (lf 1543675923)) (lf 1495237412451287052) (lf 3293463) (lf 1116994970222854202)) (node (node (lf 2886000675) (lf 104458168549396) (lf 2886000675) (lf 2886000675)) (lf 1810651) (lf 3211615) (lf 119855223881800)) (node (node (lf 12819226791) (lf 972870983906312228) (lf 12819226791) (lf 12819226791)) (lf 66527500738633) (lf 85766739329052) (lf 138000118136844)) (node (node (lf 1414164371814629402) (lf 122052770775108) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 7986798647) (lf 1026919677798383668) (lf 1130534359092019232))) (node (node (node (lf 50031738724379) (lf 828753594659684364) (lf 50031738724379) (lf 50031738724379)) (lf 14698602707) (lf 3457321) (lf 136347495497792)) (node (node (lf 7046750245) (lf 972878680487821334) (lf 7046750245) (lf 7046750245)) (lf 14967038111) (lf 3441003) (lf 112158642618444)) (node (node (lf 3959873587) (lf 7010591501604692099110) (lf 3959873587) (lf 3959873587)) (lf 69826572574827) (lf 1080949680932519964) (lf 134701583253524)) (node (lf 69823350956091) (lf 2056379) (lf 9150611980239078457396) (lf 1130534359494672422))) (node (node (node (lf 103364831715482) (lf 122052770775052) (lf 103364831715482) (lf 103364831715482)) (lf 119311441748167) (lf 3408183) (lf 981902372551442496)) (node (node (lf 11678351531) (lf 7453250302382673575962) (lf 11678351531) (lf 11678351531)) (lf 1603338648727339044) (lf 3539321) (lf 1080981566769725526)) (node (node (lf 1499191) (lf 792726999885283370) (lf 1499191) (lf 1499191)) (lf 811091) (lf 954857684640202796) (lf 138000520839190)) (node (lf 46734412128323) (lf 991345) (lf 100060390490166) (lf 1130514569493037112)))) (node (node (node (node (lf 9887797121270329483274) (lf 1130534363252768862) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 12101532535098123534404) (lf 3244303) (lf 1026920779055136822)) (node (node (lf 14966579355) (lf 828753594659684372) (lf 14966579355) (lf 14966579355)) (lf 16711885013) (lf 3375445) (lf 1117019159478976576)) (node (node (lf 3154468903) (lf 7453313356075991760928) (lf 3154468903) (lf 3154468903)) (lf 1108016365720846502) (lf 774704906270769180) (lf 136347898544234)) (node (node (lf 8120639543) (lf 8781541992974418231352) (lf 8120639543) (lf 8120639543)) (lf 2040053) (lf 819754092523339828) (lf 1130534358689366042))) (node (node (node (lf 1243022086335799314) (lf 84666958954508) (lf 1243022086335799314) (lf 1243022086335799314)) (lf 6375989323) (lf 3244315) (lf 981886981804605498)) (node (node (lf 6778363941) (lf 130849266532372) (lf 6778363941) (lf 6778363941)) (lf 1810637) (lf 3514795) (lf 1117019159478976584)) (node (node (lf 4362477613) (lf 96764002959396) (lf 4362477613) (lf 4362477613)) (lf 7584161865) (lf 85769021030428) (lf 16442228748)) (node (node (lf 9224227824150620029098) (lf 8781623067663315697738) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 16712130743) (lf 1116991671687970868) (lf 16442228772))) (node (node (node (lf 120409073885339) (lf 93465468026892) (lf 120409073885339) (lf 120409073885339)) (lf 1531270608053633044) (lf 3260715) (lf 1035940071326974016)) (node (node (lf 7046832165) (lf 999917870841004054) (lf 7046832165) (lf 7046832165)) (lf 1826977) (lf 3342703) (lf 9150566961834990714964)) (node (node (lf 1482805) (lf 7969822193439333613606) (lf 1482805) (lf 1482805)) (lf 110620845065368920025317422) (lf 8855247897879028072492) (lf 134703462531092)) (node (lf 96114251522628260181950494) (lf 2007277) (lf 98964503085108) (lf 1130514568553513002))) (node (node (node (lf 120958896808090) (lf 111055640641556) (lf 120958896808090) (lf 120958896808090)) (lf 1108007568621101266) (lf 3277119) (lf 1080981565829988416)) (node (node (lf 26941055131685) (lf 7969822186842263846938) (lf 26941055131685) (lf 26941055131685)) (lf 134156258156770) (lf 3383707) (lf 1117012562409242714)) (node (node (lf 34638307581975) (lf 7453340383171314171946) (lf 34638307581975) (lf 34638307581975)) (lf 2023669) (lf 1080958476085624876) (lf 138002265882646)) (node (lf 55531042086981) (lf 3187075) (lf 981884780365217846) (lf 138001460527166)))) (node (node (node (node (lf 647185) (lf 96760244633612) (lf 647185) (lf 647185)) (lf 58829979607107) (lf 3178773) (lf 1080963974583681078)) (node (node (lf 10625612834976808796176) (lf 909820588183601172) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 1794139) (lf 3490133) (lf 8456585280)) (node (node (lf 7449600047) (lf 999887085186564128) (lf 7449600047) (lf 7449600047)) (lf 57731273498697) (lf 819740898383806492) (lf 16844505100)) (node (node (lf 8120705081) (lf 999900279326097464) (lf 8120705081) (lf 8120705081)) (lf 8523817079) (lf 819754096684089396) (lf 1130500274231050272))) (node (node (node (lf 10256777031044682629126) (lf 855771894291628044) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1974477) (lf 3440925) (lf 1116994970625966138)) (node (node (lf 88859811120685952352403462) (lf 972865486348091414) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 14832738461) (lf 3457381) (lf 136347898544200)) (node (node (lf 132503030849709) (lf 104460584468516) (lf 132503030849709) (lf 132503030849709)) (lf 1630361895557480490) (lf 1026906483658915868) (lf 16442523660)) (node (lf 9224227823600260169882) (lf 8121032793) (lf 98964502806580) (lf 1130496976098770982))) (node (node (node (lf 119859250954395) (lf 909828284765110284) (lf 119859250954395) (lf 119859250954395)) (lf 134155184283858) (lf 3309873) (lf 963886874261880896)) (node (node (lf 1333122668064718884) (lf 720660607338283034) (lf 1333122668064718884) (lf 1333122668064718884)) (lf 6913040483) (lf 3424627) (lf 1035944470984310868)) (node (node (lf 1387137825643986964) (lf 7453340380972290916390) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 131957436235950) (lf 819749694476828716) (lf 16442523668)) (node (lf 105015844126878) (lf 1941693) (lf 7896044233139708969014) (lf 1130507971886301232))) (node (node (node (lf 2214846487) (lf 855768595756695572) (lf 2214846487) (lf 2214846487)) (lf 48934106603593) (lf 3178821) (lf 1035947767908483136)) (node (node (lf 1351106279510458404) (lf 84669375217690) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 1892455) (lf 102258876825607) (lf 1035953265735155812)) (node (node (lf 101717107957927) (lf 7453313364872084783152) (lf 101717107957927) (lf 101717107957927)) (lf 2007219) (lf 7822338316140471222316) (lf 16845176854)) (node (lf 56630151012419) (lf 3293443) (lf 1080963973643763766) (lf 138001460822078))))))
set_option maxRecDepth 524288 in
private def p14652 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x87e1c683810312296c1e683cf035a087c3e3877710220014057803302ee17b42f383e706a6203c05f82d10896098c021c4b3085e010a10fc38d0702062410f8a5f02ee29343c044fd8c6e0a843bd81770f91087e0d683cd079e13f42f085e70542291419d821f00661f3c40b80af05a2098c021842d885a13541fec3fd0001149628e81d10a49297e52687ce94230d7417b838d0702062452d83cd0faa1f5c3df876d0fba05dc11c872305a2098c40082d70f3a00a43974723879a1f6450883e70c290bde39182f694b7296c08c81170f85296e52d87d494bb1f1c0b887ee884b13542124235846a28e43fc476581121d92522ca5d0f011f963f087d106761f9251dca3b148a1f4252ec33b0ed9296e08d87be94830e341c081890c6d280e50187e48c6f18dc52047fd810a01f452d8085010e1ff2220c4f10881048609080268883110405244018046100401f4a5b85ae1e8a52cc33b0bcd28e60988a38824f049c0134801810a002c4004a57824203ca506c11502361f021aec12706b92006019817714191436286880094ab1ce40848a5381f2291a528c3cf025a03ca526c1ad079e29323bdc77b05421dda4f5c81705420f344f54a4f879a1ff411382a10ff5284650882a10fb1075e1f381d68f2f00940a047238e461e5a2a2c3cd07ce0a842a24a4d86760f9431d4a4b87da1be2524c4130045291e0f281ad0ac9291651d81150fa9290e521811d023e1f0a521c7cf02362002519c3cd047228ca51ac0f501e113d604980990f45137627a84dd06e918de1e683cf146a07340e8863694830f341e785f70d0e074c31341d5835a075251fc025079e02bc40a4a3d89aa111c0504a3b823204443ef4a3986220d820b9c7d502e61f4a51bc7fb02e61fba51ac3cd079e18540e785e09467089c3d34a318fbe05dc3b74a2f8066020c00681ad02ee01445118a2d88be10da30ec61d0c5528ae20d80e7145312cc22c4a27882a008a512c7d1035a1f7a511c033007928860d680e688e711cc011446389ea118a50fc123004d287609181408baf175c1f685b2937f0f3c50d478f88be11123a2c4d508ad0bde17b87448a9b1164259841085ef1e3c02283d507a601cc3c782f7034a1c7429b83f10a991a7e1f5869e8f1f0f541e9878f137e06640ce8a1d008e01cc34e8537053600d43334a1d86f20e041e3869c937f0e341ea837902ce26fc2ea83e90bad26fe1bc8381137d286e09480f2942b048c061444f88ce136422749c780f2017a3b1c763014511ce26a841885ef0bdc30e8a1686bb0d9c1ae4405880a127a17bc3cf05ee271c1f6862a85ef0f541bc838d02d611cc1bc838907a20f3c0ed85b30f6a02e417b868a88e70de41c483d1079e076c50d87e9142a053c0d7847309ee11841f88a1d034e0fb42eb815b01720bdc3844a1d87da1c5a50dc3790702062c0cf8193137e186a24cc4f5093128660a5815c902b03cc3ea461d879e187440a89c6942f0f3c315861d8c3a07340e9869e8c3b18740e785fc942b0fb430e4a1387e61c5240ac1d10bcd1e4e0a5815a8f171fec11c88008f0b0fc438b4749829e074c0d747238f160cec3c940db8fe6036c40a471d8e921e1438e80630e451e1603480650e891d263a4878500ce1c9a507c02d0e4d27ee01189fb08a51ca650787290e5d28461e682270fad283e07e80f90f61283600180230802010a505c4f708e5282634e83e90d3d1ca607b872888c7118c0ad440b89e6102a4fac37513ea12e2246c4f308a510761ea83d300ed100e246802308061072503c41700452816271848894070f3411c82270fc104f609e80229403000c01e49ff8802008a22fc4e30855100621584e3082d04f620d813d0802117a4fbc00b001a1e2a213c4f1084d27c60978181018527be26a843893db020c01e450d8e82143450089f10f5e00a4092800914061f744fb8099012a205c3c0879700ca00cc00189ed13de27fc01181170f9e030c0b7803d07ef0fdc213443589e610d2501c50d140204941e780f294030f541e8810c890b13c424249fb89e610524f8c091079e1ef609281de8ec7008c3b184408a1b27ec28681410fc914364f887dd0f7a14324ffc41307ef0fdc4fec441014127ee4f887dd0a1a04943f287bd81ee1ef24fcc443084313cc210450d8a1a27de1e781df025e04943e787e501961ef2286c3cd0132025404888170a1a27aa4fac4f709b527c61e789f093e7100422549f1825603c24f7c07f0f011d8e27884128a1b1e5c3d7876307aa0f4c1e682a100ea14323b1c0630ec527b61e6823713d7089c40849e987d20fc42bd44ed8b2a11c61f6857883bb0f3c0edc1dd004a076a203c40708e1101620284ec93cf013c03549e589ea118a4f1c13b0b150a3e0e2828e88db13dc236428f872e054c0d3816684b70e6c125828f057a096a4f0c149017a05e226fc4df06e9277e21f849b89d2126a4eec58f07da15d24edc497094f13dc25343c3872e0f0a4ecc43f08cb13a423249d7825203ba4eac27f13a7091412941bd879e06f24e8c2090772081a4e7c48b139b135421649cb8382054c0b242758772082413a43c987660f224e4c579038618ba1e5c3970795271e1e7863a86bf049c1af427b84f60e1413a42d385a60f8a4e2c2bf03960f8a4e1c2bf07c512ee27a84ba9383086c15249bf853a0f1a10bc1fd042d) (q (ReplayFast.packedGroup 6 0x10ac0ea40eb822a252447688c310a2003404281ad006603e40758459096610ec028806711310876022820381a225c20f1c4e303c507b606888f483c70014215803d1101077606888cc83ab021400281771445008e22a845309c613cc2158415007e0b0c011418381da05ce3a2843882e312cc23c416783ba010a09ec4f108650426525868081cf002401580fd002500f6017803c8147025c013404380860f341e780a301b7023c03040a380860f541e983cd079e271a021c04302121e343c380d70f29010e06d804301ce1f7c05187e901aa1ed2051c0450145036e09e81ad0212028c022838d07020f3c0c2863705ae1dec06d87e10fde28dc27a40db8542036c3f1413d8146010c4df81090fa20f541bc838d070201143e981e30eda06140238173078e059c300819d0b2d042602180e7937e0f541e8810b1439028e02189bf13ee0f541e880a301ce1fec3ef87d50212143419d841d020a1ca438e851282131f7c3d1802d00fa26fc51d8131147208d43fc800703da008c20b84e309120d8417f87ff040608443fb40e78146010c4df84410086028c4df80e7035a0f4c1e683d1079e107438e82330a5214ac10d852681cf1f443ed80d70f61028e1ae80a30086048c1c4838101ce0c5406240f18246050a073c027059e081a051c0430136287a021c0430f12087c3c680cb0f0d010e021821f0fbe1f0c06587b48087028c16b804281a718b435181d30bfd010e0518043043e0e341c080d30fc2204440783e7008a060c3f78a5d03c6180a069c0a30086087c1c6838101a611cc27d87c9008a060c3f981e302e20422069c2f7102d028e021821f141a0214005838d07020f3c051802501a61f1c3f088110f4e00140f2802d03121ddc50b81770bba180c0d68355069e1f5c51a813c81a7028c012821f0086034c1c68381031228341e780e701e21e6c3ce87af0ed205dc29040f18c6e021400581e5005a285c10e8a450006008c20c84d508ee03c419d84130f7d03c604287cf0fba05dc0ea40e7879e1f94512861c8147087c0218a0d010a028c3e387e110221e9c00281e50fc21e9c016800b07aa0f4c39c807500ca14f429b83550ec5028e10f804301ce028c078441382ee04261f28602814728341ea83d3079a01d4168826301461e6c3d78a330e4e00ac40087688147021400581e5005a0424396806509f2028a084c0850016001405180650e8208e438f40a3879a028a078c04307aa0f4c03a80f107aa0f4c03a87af0f561c742a240f183ca03c427d873d00ca0f9429e40f1879a205c3a082a100ca14ca073ca0d0f821e7c50184fb0fc60f34398802905a2098c2f340d387aa0f441e7810d01e1010e5288085043e0e341c08413004a0d8417f80d30f8e1f5c220809303121ddc021880e81a7104c05483d5043e0e341c08413004a0d840c4863705fe2834042800b07a60f441e7810900ea13f40d684ff01a61e6c529872c81a7001405780e7017e034c0bb877e81cf02bc002844b089212cc271841b08aa03b4073821d01f2283c01144ff871a0e040c483cf0f821e7c518851d0e6113f63e887bf01a61f6a27dc2a11481104e10f838d07020f3c20987e10fae06b4220804503061fbc52e84f583c61772220c7a70fae1f841ea83d1079e2952209c21f08260b5c22084fd035a087c506808500160f541e683d1079e042427a80f90056159c27d8569054208743e48023015e28aa27ec2d708e70bdc3f1444185ae0bdc3ec4413843e2834042800b079a0f3c23987bf0f821e6c0d681e5005a13fc3158627043a008c220841288e7087c50683cd09fa0b441318005010a002c1ea83d307a20f3c084807508e606b405786110bca1cbc39380f9005615a4073821d13f51cbe0d685e5079e07940168a470c5603e410e871f90021c7a308c1ad04c60f341e7879f0e6200a4032852b0a5208742f3c8010edd11ce042800b079a1f44397879d00ca00ac0f280a3814614dc2998447043a11ca2f0c419004513f610f83d507a60f441e7810900ea13f40d685e10bca0a843d58a530e7917961e683cf0c4e159c0f280f90e4d17861e683cf0f3e1cc43f18065054214a227ec3cd0fa21cbc3ce87d900ca0794150853289eb1cf417bc2a1008a0e341c081830c6d087e1e7821f004a13d41ae80f305ed13d610f8025079e13f440a84fd06ba1e2c2868a43043e1f0c51f87fb00f60e341c0833b0312178427a800500161cd40148023082a13cc22980e901f61ed22f0c773079a026c527861102ea01143f444fd843e00941c68381079e0d7427e87c703121ddc0bb85e101e61f5a2f0c81107120e041e781ad0bda179c1a983170bc913f610f8025079e03cc10f84fd01260d742f04723800a28ba2f0c38d070206241ea83d3079e01d42f081ad0e460cec30e4723879e1f3c3d787410f0205dc28ec0650a3917863ee87bf0e5e1db43ce817700ca0f9429144fd871a0e040c4835d043e00941e780f30e4606b427e85e08e471f743df876d02ee1c8a2f0c3cd079e179c2f0833b13d5010e0bb8033023600141e683cf035a02bc2f085ed017e0b14021844a8a4306b452c421f879e295c10f87fd0eca1e4210fc9f707aa0e341c083d103120d7417b8a11043e1fec3e1850d0ee60cec29081750fd2011420e871d02161ed439a80fb0a2514861e683cf0bce1844027841d0a41) (ReplayFast.packedGroup 6 0x93c15782cd0555001615e83e2800300040068005121e00a4429400581a2000401b804512e1000600680d1000220e4014810680030034068809f004600040028019005205ca00cc917019a241a002c001024a02bc00d801d000a050407a80e908aa28a4211845f08220764018801f00ce05dc01c835d003207bc469401f906205d442f4001824a02bc00f801d000a01140a18141023603b41b180f5006203a422a845b1452108c22f83f9000200a441882fb06ce02f41ab886a8003104400d8843003200e400081ef1239008e06880af001a0074011808501da00c4075886500522462076c88b0052209a042c0d1001a00740118045088e263c066893c804703b410f400d801a23bc068809f004602140928141118a227c429804501ea020c033890f01ff004c51e840e8047027c00680d112ee008c042c971006f0334496402391de021409a818b113e214c01880670046102c210843502b2004c01b805100e31e4c03880fe804710a401141598816108400980b5006d0226018815880470754462400d81a2027c04480231172003403f810791c20114083400d824a045c057800d000a05040a180f501d2123451381ff1206080e04c802683ff08f41b38904820f23d406688e68047008c0838117015e04940a0811b01ea11d2083c045024a045c057814101ea03a422a8a2908be104408381d990ee05d4453402383fe045c057800503b2008c418417390be0334424402380660494006814101ea03a422a845f05f605bc08d8173004606ac10188688047115c4f780330046014a0ecc07d010622f20bbc091024a045c0578083006605cc0d581d902de05dc17d41ff824a01144188117015e217c0ba81778852050424680f501d1022606883c511fa22e40bb80891102045c057800d000a00bc5008429085e27341aa89f30bc202fc0ff82ff041224021e2c0d1078a03b408b8477127a02bc229872310ed03b603388b1022e02bc0d680ed08aa117c0ea8876888f02bc0758723006221da1e2c0d1022e087e0578865035a03b410f8830840702640ec40d1813e23b4101890d01a2255449280d912d10346428802900ca01f44a480d112be04940a080f5009222644b288c3006211f40098967013211e2068c0d11131080e4288949113200c4033804512aa03444af81250122230c0418203086e01440d581de840700c4211845f08b9034622980ad1249027e068894d013e25fc066893283db028400a840b088505660ac803681a311ac04f80d1040505d60ba82fa8227004c01b842308190346235809f03da11ac057811301a203e40748457078a00ac239807d0587019405040d188d6027c068885e827b26dc11e89b4813f027c244896b008a2164478891300ca00a4450894d022e01f4018800b000a27f4213813d088e014c161803f11910b0e14f82630586262404c82d088ef03ec23b448988d61224249811311de20e40578881005a01a424744938926032c4964493815e044c0658849005a0194247c0f908e91226244804511c112262398045121d11ae476846b129110b6216803e89030e5c1f1447d84d202843c7803e883f109c20f447b84a200e2239c46b0196241c02280d1019624e20b9c05102e603b2083c0670025040e08383df020511ae2358473121911e6019807d081a102422f813d140201440b781ab03b111de056847580261534074447380fa22640318925005a044407b80ad01d228f422b446b90a203e4015889900ce00c4009840d0846117c02289551186117617d818f006d1166236846088a7019c01880ea8047022c011427584ea09da075c11901d511460068a20807b01fc01e40518016014200bc009002d0066004801881d3003407440538016014a102c0070409004e00480128403001c10040bf800a02fa01fc003007d01060018040802b002400a40ed801a03b2225c4e909bd112627484bc86bb138c1ae442389c6108a223c4f114910bf627882fc888311f423a443b88fa11aa21cc47d08a110ce25b84aa885712dc24f441d896e125220dc4d909a1106626c84c8882f1364249441589b2123a209c4d9097d0d8627b836087ff13dc26643fb89ee13121fcc47b09ad0fd623d84b4879311ec25243c789aa12c21e2c4d5088d0d56279835486f313cc240437589c20dd21b0c4db06e900061ff800086bb0fec000435587f2000217ec3f500010bee019800313d90be61cb83c882d30e740b4416b873a05aa0dcc3cf03710ab61e682ac85570f3415542f787320bf2130c39905f1097e1cc82fa84bb0e6c13042598736097211ac39b04b108761cd825e82db0e740b64165873a05920f2c3970789078e1cb83c6837f0f3c0df41bb879e06ea0dbc3cf036d07761d983c283070e744e5407188ce136422e406f80e20f84037411b8236019403188268237210c033888a81d7003404281ad0306014204fc09f12be260c47e89770226002c05780eb123200b443280f900ca03a422c84b30822004a075c0d1008a263a04fc09f11e225344b588c9001606b408d80af0469027e07581dd11de2314429802b043a243c0f28065010a07543c7809e83bb045400680af03c622e441881ad005603e40768459096610440ee8045117a019400941e3815e003408a808902ee0bdc41c80f901d2078c22a42f7815e003408a81ad046b03b410fc45509c6))) (q (ReplayFast.packedGroup 6 0xfb433b864d058a07d42da82a28f1b1af439ec1f50f190cae1f983eb0ca207d4195873c8f3b0f3c0e282b902ee15123cdc3cf038a0ae40bb86130da71b4c1f683f30df51b4e343868387d61a0a309c1c500ae03ba18dc9f50635094e1298497094e0a8c16081fe891b07d4199848c89d3091c12486d285d30e94174437386e60a8a272c685031a184a1b0c1990d090d0e0fb84e90b7613c2174c14903220d841ba82e909ca056c17583c0822f0d0c08b479588d6095a3c8c5bb07891e2e32a866f0f1607dc122847988f213a23c7c0b90ab51c7e1d9871e82ef0d0c2404075838a05dc05380748e3b1c7420984748f1b0ccc39e457d817a0c2220dc31f049506f61998642807b07cc2be4037843607dc2788037093a013420d803d03791e2e05b85728f1316ec17a478783ee1cf2243c421090d1e1625382a28e73052405a873882ef06f40bb81b88f0307c44ea477f85ca09823bdc34105ed105e20b849c8eef065c0cf85968ee706743b6c18f0ed91dbe0cf85b88edb06643004233844e08ca01cc03913f202823b4c21b04591d9605a815a8d9f1c240fb86ce8ec70d1404f47458826092a3a0c1990d3903be0de81b9025603ba26bc34109ad142628480dc8e7b11e425544b183ea12c423cc47909811ce60c7815a822f0f3c08b470d8e1a0fb4347473586ee0dec18a403d81c600f232cc3ed0cb11cc61f686488e5f0a740ee472d8292056a0ecc1a503b11ca61da83c28e4f0eec13b47238316079238fc1a503c91a0634085b8865f0cbc258471d829206340ad42f38292063405d815a845f08bc24a82f28d5b07cc35646e3877a187228bc51707da141a0acc19102b213a22c0c3bd0bcd15b62c083ed0ad91b562d783ed0ba11a86008822e88b305e422c828a8d3f00d4334c6370ad30fc42b4415f8982130c21d842b0cd2057a340c3530b6119a61b982568ccf0e8c33d46378aa20fb429d462d8cb60fb436845418172092a04fc3cf013d0ca6194832f0a8118ae31383ed07d21a12313c68707e21bf230ec61107da1462308c66d07e21b9a2f3ca0907da1e122f2c5e50a1b0fc428645e58bb60fb42db45e187e21a6a2ddc42b098100de12380370b6b276c129456987d214f22b3c397081115361f683f10c7d15162a2866d07d619a22a2c3ed07e61b92267c65f07da1b52225c6e307da199a19fc44b099e0cfa29fc49b04ad14de0fa89d48a6714cc1f68a128a671a7c34d452b914a22b41f388aa8a4f149c294c3eb07e616e2293c5d907da16d2290c08f004d0d5e00183568a3b19b428cc3e90cd5143e1f486908a1b0fa42dc40ff805203fa201c23b080507b601481ec886f00c421b41ff815607fa228c12508210146019805082330464228431b8636092a068c2b301a1075e0a9850c812f025c0eb401b812e006a096c12d004d14360e081b688b70c8422d450b82460322284c4bb089908161c98186817f07a410240af815e02fa280c99b13420cec4b944e983ee0f12229c4e908a6238a27fc3ad07460ea438944fd8b761aa401a853e89f70cdc19a86b289f3142428781f70a1513de0d381e489eb13d428080b90a1d13d605a80b70a31136615c81cb09b113ce09180c48807002c0038267010e100c10044f1848e094a274c06900c620ea202c4050781005603480290029138e1dd8188886f019c01c4423884610da0f6c06903d9138616483f50861016e0e2805a880b101412944df82c2136e20982f489b30d141f14291876a0a441e144d785ca097a26ac38f070609e20dac0830369134605c8792899b02ec17a4073838a01ca264c34707c513160ac824a897f052405c82df04960ebc4fa40738566015c03944bd85660f8a25bc155096b070c0dc420183d2083c10042a78062019c02941d7854e018208bc1c513850236046811f03ad02fe08b80be87ff0ffc23042e988c210ec1b084ef05d20f02036c01100d912ce1db83c2896307d4255c2e105d90d560d08354894b07cc19782ec894302441b1449f87be0f7403a4495883a1302036c06d13be095a249c2990235123e17082ef02b3056426141e38536078a246c0b705e912261d981e488fb07dc1bac37508f310ac129447785de104e2098466851705240ae40ed856a0a2c076447585c20bba239c21b067d11ae21d84a088b702dc125445588b611544448067107d116e22d88dc88bb0ed40f1445b90fe01a441a445580c60194411445380ce2112223c3b5052a078a213c8a911ee019c430435d825203120dac03306b9016604a81b500b110460488026881f0fa435e440987f210241f583ed0d41102638c83f30d49100637383ed0cd50fe61f783e907e21a8a068c24f01a10f1617082f286c704ac01341e1824a07821aec003080101460418051145a00fa1abc07f13fe01021aac151056307240b241a3876e068c0f142ad834e0592152c29d0795092e16f82ee843f0fec25c41ff853a0ae416e41ef856a0f8a0ecc3b703c9075612782ac82ef04ac0f04175852e046a0b9c3c30706097a0acc43b02b5046e158824d0469041e125825881db092c11a40eb82a205a2074c3bb0309034602b82ac819b04fc013409f83860f8a042ca0b087900f6170833e806f091c15240238126009a009c0030052004c01e84270811004e0348012803f0ae403c401d869208ca00dc2a700b500660a98058801b) (q (ReplayFast.packedGroup 6 0xc841988333065a0dec1bb839707ae0e742de86b70d7600d42a18549014e16541b48a1f062d16561ac80268a930f641ed8078867b15f41cc83db072e0e742ca82850b9e00d419e85488b2b0f641cc83db07360e7427e80ab00f115f61cc8397073615f436d83390d5115f61cb839b06620ccc355456d875e15f2285c0c90a160da22b0c44f01b9154e0a483af017a063c3b2830907f61182002c39b0396001215ec0b9031e0524247427184e2081a0bcc0bd029e05e201cc02f00fe00e210ec2bd043914ce07d822b0ad907261d780bd039113fe0f982ec89df13bc3c180690e4113be03380630e49136e26d806700c6210226dc83700d2237a267c8291106019444644b3911e20b40328884893b01a403388e4892302d405b85ce807f00fc2cd80b50ac100fe05c80b70aa500ce019803e835f053c0d741298252030a064c131019111c601a828a851b0a341e141c1838205aa210c393070e09da134c08b04d2170a20ac23b04010ffe21484210075092e18e824a843f087c18541c9829e07340bc416d839205b20eac2af03a906d603f85c28017002c0da4343806a2862174c1c707c50a3e4ec8a1883370a6412c4191851e180c0c885b8832b06540cd85ac81d31c9c1c980e8833706442fb4195833606542cc42b18c421a940c685da851f06540cd859e842f091c12b406f80de03ce0e5833c812f13fc17440718216043409f80f280df01c415c834107321294055829905ba01bc04b823480e3135c038818b042e07241a08399051e0e34158421780e20ae41a0839907de085c13e84a507fe112405582dd06860fb4327827f0cf10d0e05582cd059e0d0a1ffc4db050a0e860cf819d0b49085e11f83990682129403883ef04460e24224853307da1a5c2f0821705c600342d9438987d20fba12dc1990b81085e32786970bbe19e44ea849d082a085a072c19d0b4d01c626b838904b60e641a084a501ca01c212dc3a107d20ffc1f8825b00a90ffe1f483a107e211d20dec1bd05020a1432241d5859a07521d0c4d707420e260e4838887430e641a084a507fe0e84038c6a50b2a176c31f84b3026e02d403843a187e212441d043ff81ca072419ec0ab003d03961cc8341094a0fa423885e70bca0fb434b862f05c60d4c07284cf07fe0cf21c4c34107320a3c1c4825e87431a642ce83a1087613bc1e045e18c9e0c9c34b45df8cd6193c0f8865a8bab26344c983e71329171e2e3896d10b603ec49a45c78b8e03dc07e88548b8f212c07c892e8abb07440e7855c8b3b16e42bd80b50b39170e017803e8b6b0a6412e45b38cb61a1432785b70c5e1a5c33581f102960e9c1238374896712cc2ca44a5879e07141474401880212922cec5b90f2618c22c8c3250d7116162e3856f833219e2299c7410ba9136e0ce819f0b51037605a80dc899f02d43c944b38e2e039431f44a58c5e074c300449f8bfa0d4c2fd449b8d0216ca1f7c3ef033a066435244918d320c9c328447d80f201dc0538060889311243354479839e07442ef44758d4a11ae32882850cd911260cc85c2880307440e785ea86570e7c19543ef8ede176a1a1c06100dd0bce30f81cd0c790ba61d086ea85070a0c3b6859d032616da147c2b907c50a0e0ce8776806f08fc01b40558ca20a0c33d4037881200dc13e84b3047e01520dec6430506197a02ac055081101d603a83ed07d615da03ac59307e615ea02ac03700aa09f43944055806e09f414780750c2601520acc4db02b5055617084a481a30fbc2f04037806e0344084411787da176a03ac2b900e9042615c825c81a30a6401b4057925624ec19d8938806f03441de85e7006e05540a9837f028e034417082e907e20fe408b80570212056412381bd0abe17c405d834282b315cc2fb865501760562084c5ad0b2e169c12383a508f9015e1e782b906fe071402b83e2806f03441de85e701a20fc408480d105d2184c0e2823f077a0fa431580370cb90ba637180d0837b0b84174410987f2034606882f308920f3c15c837f038a0f8c08b815502a6015c20085e5037a18ac27680bb0212112e0fb862c837b164436686f70c361a740fb81bc88930344179840887530a741e142f3853a0a3a02bc0570156127a147c387078506f6179846b09e103be35e83ed0c99034607782910bce0ea414780ef052203440e281bd0c5600dc1f6865a875303bc147829101a21b8436086d704361aac0f9822d0922112419984aa81a30b34068428f81de0a440ff42538d7e05de1f6864e82131e4427840ef82ee03bc08441bd8dfa00dc3684109838a1874309862b0bce00dc31640ef81de013402b81bd0212112c129828f048e0b1415184a9093613c40fb865884a7091c3678252851f0fb433a41bd81de015c0e2828f08f206f426780370b6a1b120dec0ef009a071412483a9058a06f401b82a30952126c27881f507da19020dec2c504920a8c25483ed089215bc2d481bd017611d21d4c24901de01340e283a9006e1cf4353447988f2161437444798a661b1c2c486d90b9607dc12280bb08f116d61f686528b0b0fb433745338a660fb43c5453387da19821d4c5850d8602dc4e084a908921ab41e240ef838a03ba0bbc17703fd0cae1d483ab0c1507fe11f840880ab015416881fe82ef0f3c0e282b902ee14cc3cd879d048e0f3c0e282b902ee03bc026832b0f1a) (ReplayFast.packedGroup 6 0x235c04382a101ce12bc21a8879054e20ca005c26309420404041803308620fd4073800b047203f44dd400b8222002c015886c820325f446380ff810e0a8411b84e1006501f6149802d0802098c03e89a9010e234401982270862269c1fa80e7854208dc164407d85260f8401682dd0802098c0e3807d0056039c22e80e901fe040408a800b046e0a0c4ce4101919e235c150819481ff039c015811505261174016840104c6071c113899911aa06440ca800b058e26d2073c29307c200b402282dc80fb011422e80e905062182028c39106e614f2016c0510526098c073802d139a01f2073c29300a2098c222845f00fb00cc419402d85260144419845700a20b5c1678293010601f402681c301ea211422980a1005a216c080885502321ef4433407d810601344228453014200b442d810110aa02b442540518396070c07a805100ca01f407f405185ae0b3c1498263087a0d740ed891b05ae013422988bf0066014421481ad1212102c48880e7024110f6149804d08a619a21b9c1d30a3d01ae035843f087a1194253837302b91006149811c8763100438c4391839e073429140cd87be0332062c391018903360668368823b0b341278274814f029c08e43298652151a173c32b07621882161c07d058507260c981c8806f0b9c01b4415838e05aa133c2670829025e1de8096886f0ad42da4071868a01c204bc39f012d06560ca84e50b91108e1538423086d0b0e01482c28067020c0194205870a0812146c3b50519113619983b103fa0b7c05e830a82f30ebc0bc441f83961202209c349013d07be1cd81ee88070c9c05e8962877300d403542b18dfa013c2a8419183220ac2011c123040e082450a83b908a2008c10882768243048416b8914878f19b401a853c830f02d405b85cc830b1d140b040c5830a061c09780c4872b0d0412f40df889a037a1b3c14f09b90d760d28446863b0a440d441598296056218cc31d09890a1e2428286862b0cc435a430f88f217d217dc41305e10ba61f08598842726444b981ad11f103ee05c848e80b7016c0db40f781f6217442680f710ad08461c28393030907061cc84c883030e7417440fd8266104207dc0fd12de03ec49b40fd81fa03e4498415382a6070206bc2b70481033e18783130729028e067881d105a028c50f80d68147028c067881c8147028c01280c2814720b405180d681b3099c20a82cb078e122a051c123018a048c41680d9030205fc4168825009220a410a88230efe177c0a181410c920d9c41786b507ce073c4158633014612d206cc81b01b22082067c81b019e20b2101c1c5003d035e40d80d7103d047630b8691039a18e2053c0a70bf2074c31440a783a2073c2f140918122157c2b281d30af502462ae8563039a15aa044c66b0a7600d42db4059814e0e5c1ce805903520a0c3d08089008e0d72044c39d072e016414181a9011101660538059008a01243a380390f51016605380590f42024402387f081230164044c0390ea1016602c837706fe012c0c28091019901660b780a706ee0dfc1a280470ece06143cc874707b20f6c085807900b21e0c27782fb083e0222053c11d02de0e741cb8283035202741ec83db0ea201e405384fd0af90476101861b06ce04741bd837707b60d1418a8612840704741bd837707b604fc1a283670c260c54013859b040d047607a811d0e9a1dac009872a823b03d408e82030092084c009821084270ddc1bf8397073a061c141877084230ddc1bf8397073a01240c382830ea1080e1bb837f072e0e74024818705061cca08ec0f50a86029c1b383770c6a0dfc09f80cd0422062410180950426047401c80290e35047601c87610eaa1d743a1811d080508461bb837b063208442be463586ee0dec1b383170411150e39d877900261d6a27ec39907360e742a1833109f908461cc839704221adc19886b086bb0e5c1ce81a905061fc2109c80900721d5a108c21106060c1440642118f9a0c043e240a78422029c1ae837b06ee0dfc1ed834506ce0c54403880304262014024863486bb0e5c1ce81a905061faa108c37b06ee0dfc1ed8345042215f41b380a7062a042c405835d041e204c024818684230e5c1ce82110c7a06a414180a70fd918f610a821106f60ddc1bf83db068a029c404836700920c5431ac1870c270d74085457d872e0e740d482830fe9029e1bd837707b60d1407a810b0c2615f439b875506ce082418b80a70eea04a4402816f008e004c3d2457d81ea04fc1a283db0216184c10a837b06ee0d9c0138209040e0c5c094816f0c361cec3ad857d0ef2004c3d4461b8526081a309c37b06ee1cfc3af836704120c5c3be8129007205bc4098013008e1eb2054c0a905b9183631a860d039a19ea2fec5bf07da1692267c18b054903ae0d080ea88a7114c26745eb81f603e444945e186922712118c0110461177e40d82eb104912061a284808b830fa433d456f833a15ba01cc039072e0e6c30e40398b8200e405583970d3d17061ce83970bc916ce2e780b70ab11256118849505e9118e231846e8073029c01c8251100d128e03484f4890b12142514039814e1eb439f802900d200e43be459d93ea0bb22cdc3d90b3302a416782dc8a870e5c1cd839d0d5616f401a85428b2b0fc40de457d86ee0df404982768a930da4204433d87da1bc2053c33d0afa)))) (q (q (ReplayFast.packedGroup 6 0x7e0f980110929006e00d870306661ada00dc32706421aca00cc3c30706098200bc04704b9004e0098207003e011c16b80170182104407440178026006c103877f002e007c023831100460b5c2108169062609dc07c8107013a04a4061822702060094097805b06d201841ee83df00ee0a0c00c802d007a18ac30e8669006a01f4295863e807b0a0c2f3805709ea0efc213402d8bae015c27a84270b6600b4295811d0ba9007e009861b0095006e103801b00260076149804a8037004c02382f9081100661c9826f049e09cc0b4804b044e016c14180db0279005e14a82f88027011402480190726004c1038273002e035c16e4017862207740d4801702d5004e00c839313e2011418880c1034a004c2048017036e081c1278273004e026c00f805e802700641be801313ae0f841ef809f1435005e1ef80510002081a009c1a5018200644f88049008a0c4400d83dd007a007408680f1040e009c1318107049e09cc03d809b009a06940d0816f03161dfc2f2862b0c3a08fc15c822100be19a42f381ab006a028c0098017008221e41df8042802f10bc00b817100d622240468890808721d4439887705d608ac3644017805210a422f840b088a005c052821b03ce22c2009c0a30012004c45988b710f6223c11e811f00520d5a00ec31107ba007201ec31107ba03d400ec1410a91006e4f88049008a006a009c8d9123e21bc00988b48037286c03c83930372006c16e40198092042c00e8019137e04a40bf80ce803b0c4c1ea83c3019e05fc0b181a88033042c024825913e2011418983110efe00f41e883dd019e0f0c03c817f142a030c08180250352081c0ab815300320754113801d047e010c07b80e70c6e044422a40438122115428b403d809200f41038227059a09d201ec10b13e20124189820704ee010c169401d8efe00742e3845309f214142838503039a268a00ec77f007a028c00e80d50122115427c88ae803b2274443887d00ca007201ec77f019a03dc07f82510afe00f42c140ff81fe136c28940cd823a136c00e88fb10c626040668974823b085412886a906621aaa085c9f1009201143bf839d07ae0f6c1bf83d900f204740c4810b036e089c02f823302ba13bc27a87b70f761ee410a84fc8313275c1ed83d7021a0164078411d823a081a0aec74f0eb2028c3aa85330e9504f6109899f1322268428083e70c7504ce2c981370d4504c60988193032e19e2098c60b033e17d2090c67b07d619da08cc25103f1045e28d8115833214ea089c25b0cb50446053832d06620ec2080c1a5076e078a02dc05b037d014650e8368803b0074028852c81530b7c05c80a881ff26c44bc833b1359039e0738331014e115207ec0b70f1d03e6127827681ab17ac05140cd805603e401880670225018e05c806306421d12057c31f05be13fa054c32105e1018e0cc84d0806709f4025402d867216fa005c49d108e018c41e40018396071c005829100020fc407685e507da1b9c01a855080030004005802d039a053c14884010396071c0548117031a05742308a0b006606ba054c3f1001500b60e1829100590006005800105220fb41f8862080bb0fcc2a74001815e03b4066800104fa0f8416e809d01fa077420081c70152002c0e583ef07e20ac4373855100ba176a066c0d501fa0b3c0138359019903f606a83bb000209f40e1820904f609e4167839301fa06240ef8133019903f606a800104fa082413d82cf004e04c406640e7866213ec19440d586ba1022054c35d015102be1f6800a8153070c016c54d001700b4005408584121352016c00104fa041a005c00104fa00b4005827b03ba0822005c61d0522002a03ec04f00bb0d0c4ec83b88017002c0e181c703961004000802d015209f41f082dd013a03d4057807d0e4e02144e485b70112009c4f3805d087e062c2328342810b0a1431185a5009e00d40ce828f077101f60578085050a188c2d285ef00fa1942042c0850d4902a613e83e105ba02a434282850c8d02a60228446805b0004016835d08ea00b41ae84010c5600b41ae80a9048e1872054c02d06ba1874054802d06ba0b040e581c70cd20fa4204804f011208fc151864f0cb612a40f8853e815f14ec142852e815300b41ae80ae805b10040e182c1000209f40e581c701520a440e580af0cd21464016862a815f03d41f489c8805b091c02782a3095a11043a4802c8153180c29e86310b721a1c33683c7048e013c15184a908ca0a2c0c5845d032102164e4853b0b6e1a14335860100fb013c1dc80850e910176108812f040900ce1f682b0805b0fa4300401d80a21492000c1c30802072c005805d0526071c000802d003a117447b82830526012c16b845101d100b600081c30802072c005805d052623cc01680d511d100b60e184010396002c02e8293000223dc00ec1c30802072c005805d0526000400e88bb02de03d402288e31106004c41d401d8526070c20081cb00160174000801d11ee071c18e401d831611740e381c30802072c02e828311ed002e14982e88003000414983e1005a02a42008263044e002c013813f003a0902005c98b130e03fc465400185260f8401680a905ba01342008263038601f40058227136a23542508087006625ec217843113e60fd40ed816f03be04bc0998965000204f44db80af06a60b2a005c2630016) (q (ReplayFast.packedGroup 6 0x242c003801500550086004890b0102213c44b8029040e098c0a188c080130b6c003c84f000e242c0198956800f001c0338226800f25444a989571182083c4ad895303d2225c1288007001200bc135806912b2024c03f8201017e008407485c3022210b40968429086205344a38379079202b408c8319051101fe128828680d309a44e7826680cf225c4ab895104a2274410380f9053e225c15488c111d6020c2114053845607b2018c07f112e00a40a14015912e0054206845f0062014c103403185aa00c2029c263036a2302018c953112e256404080528057254c01882d512b200ac427403192a623ac16a89590062213a00ac897045200544274033813a00ca015c06712160b6c0478521021e00ac04588c08057255c00480690056252c093845112ba253c1f380d712a101a611d8007140e2814133895080cf225c040802900d20284222845f00a7230413685c28063225c018808700ce057c4ab82db12160b0c221843500a6063614f822082bf225c018895104ce121c23d415b8ce60c84338415184da23020a1c06907ee06d2097c50908b5047e0a289368237046c24880b90ab1046e248858c81df047c077411781320d8a077c0ef07d6194208ac0bd0227063439c81370ac103d61918139017a158439c40e7876613da00ec01d01cd03c630f83f30c05039e34681390ae9033e00b8282818b039c2d780b50ae903060ad85e4812f0fb43004025804a050a037c5150276141a02fc05f01e219da036c0bd0a21017e09d80f4803b04dc4f14017802e05440c58168802f00740ec805f0226005a02fc0c10235005e03e8017025e07640374017825e0764067812f0316005c1dd80c5072a06b200bc1d90b0a045c02f818b002e102408a823f012e01b422481f10f02105c118406d8532012a00bc1d90b0a0fbc04e8409047e005c224824507da01b200bc2d9002d04be00e81d9023501b63278579011214ec32d81f100d9046e2e781990d1d04561d085bd0332193a060c19f033a16ba02fc1bf0ab1007e1a88708803b03ac0ec85e503b20fbc0e0819503b2007c04d844901560fbc05c81d9031604bc060801d0add007e0ec83ef038207640ca83ef07da04bc05c815f03b206541f783ed017204bc00f81ad068a04541cd82b50532027c317823f012e03b408d81f30ade0d8417a82c5009e092402f401f83b20fbc00f81c1866604ba00fc1ad032a07640df80b9003e04520afc61d011207d40af82f4803f07641f7812f047e007c04b41bf833215e2054c0a90b7614da072c0b701c906f625d841a836f091413f84b0835f0cf433c41ad83b210220cac3bd03fe06520d5c39f0ccd065603e835500c104fe11f83f880cb07d409f406180c202441f480650313029407583bd07dd05e60fb825680cb01941f8808480cb06440bc807b077a0fa40c4839b0a1a0fc42048569056a1d8c2bd8065099a130420e84930d4218ac10d85e6831301ec1f483bd0a1a0fc430e83c703ee02e426f417987e201ec1f485b901720fa4318815900cb07cc032412b85be04aa083c18f020d036e13180da82270d1c17b4097812e044a0a5c14b08c605e2072c0b90aad01860ca8060812f067c0724061877a1024030834104be0e3c0cd4061877a10240c8807b077a018404b859507120622030c34100c2097a0c4c3c109ce12641f4818880c30a4c03041a5806a1e5423841a1824a050a037c06f0811065626b83f8832303ac0524189877a01941f8861d0cba1e0433d413f850a13c2008c011043608ba095c3af017a0c8410f845a820b0d1409f812b0209060621989c082ff07f4201412987e61c2a01ec129007901561f483f100a905de076861c82e3073c0e885e882d7183418781d308f218920b1c69707da1c4a097c3e902ed04a6094812f0db50576048870c827b0fcc348412f83e207d4364412983e607d4360411f87e60fb435e411d87d617fa046c3cd011903361a680cc822300bc1ff85c281d303a41818305132d03a64a9830112b9030e1fd8496818307d43c48536814b02942c083f9047e0fc407480c301da0e9403d83bd07d21874315865d048e0304328828503e21012061c2af059a030a084c3cd097903a61f883f907d203041f48437022206f41d2807b078219ec1d2807b077a187426b8065047e139c24c878109d61064084865706e203a2088c11107d20302088c091086e0fa41d2807b0dc6044427383c1050219ea088c4bb065e0192085c2e10b39042624c824509ba0b8c32587810cad041e05c872c81ff056c1b683c081eb04dc2c340f1827215c2074c0bd03fa0c2a011c3cd055e008a073c0b9016e1552042c3e90cb901861728084806f0afc01b401b80c2006a06dc3a305cd03661ea83d3079e0f3423e40d78476036206ac34503dd033e26b8408819b0d3c38240c3849e088c15540c1833e065c30140a587e20fa430140a38396070203dc33500f60ce4207407b80f6135c1f483390b21026e14c810881230fc4287408d855e0f8a030c3310672018203dc3e900f501f61de838880f70ce418a407780b21e5a035c25300cb0fa41f8865080b70adc02d4061864a1ac2028c24500a1017e3c284b880b70d240c04037882600da02bc245075a0b7c1ba405185be0eb418d404383b217ba020c9af135a0a8447f403d8d56112c359402d864212fa011c3450301) (ReplayFast.packedGroup 6 0x1943714017802e01dc05d89e880ef064428640178322029401184e713ca12ec03d8017077a0bbc1b880c080e707c4019406d857200dc204406984fe00ca024c3450091017e0198333017207cc4a0405b8ab6167c2dc80690ba5016602c8137027214e202cc06d0a050156004805f00b216ac07585f501ce027c02a405980b2016c397805f8b8219e202dc6710172002402a805b0cf20c640a485f50046139c25d809c80b7056c02a86710172002402d800300be00240ba804f006a14c405581d900e617d40b5814b0c49016e02a867100b6013c14b8259048600b408085f480bf061402a405b80aa091c01681d90be901663bd81208027004c046404980260422023c01309b1010e00984128077004c2f040398026129201bc0130ec500ae00983e2802b00ac00a40318ef61022017c013006d00860f98032800700bc01080030b5a1a140ec829d0bee1b4c3bd81dd0cfa01fc33f4029802600a2012c3330065000e31580310006006c0198025034e000c01c83ed088e19bc01d84890cfd00e6075805a804b00e4012800280731dec369402587da19f2010c3e90005004e2b3802504fa00841ed803900260f5c1ec804500f204341cc8397073a017c08d4039808600cc3f58025042a1fd2012c01307b20e641ed83d7073a04340238049008a00943dc873b00721ea2023c397073a033c1eb801307b604341ec8399073a1fc43d9808b0e66011c3d0803980f2128a012c0490eb500863dc80390e95006e1f6804e8027004c0128126802700cc0108399072e0e74009801b1032201c279820d0f96202c183820f02c6204c03e80490fe9004e1bd8377062e004c39a403f83ea00ca010c093004201642b34021804a0e741cb81a9019e0e643d980c5007e078401081d10fcd009603b802481270dfc04981250246138a049c56700b2050200fc01f06a60d34385406b8dfe0334380401f803e1c1a021c397073a033a019c04300d600cc049406b80661ae4021c06b07660ea4035403380661dec07740338066002407582ff00d6010c302809f817a028a021c03301d60bfc1f685ef017a002407580a300d500ce019806b0bfa027c1f6807f0085027e2fe803300d601fc0ec860481270fb4325408387e6013a02fc23f00c1015604186ea809f15143bd866300aa19ac02780b9032216a2027c0550cd6017c2f9802309ce12ec3bd8663009e092c332405f80aa19ac0b780a480ab190c3bd8663009e00240ec86650be602f405180a10b51013e397851c809700244f0402b858a017a011c07b002e008c1f881ab00aa0f02011c3f107d2008c076846a80470fc41f483f90ef61a441de80eb0bca02e40494015826604e409d857a8013133c20484370012065c0c9809f0c9e19ac00a809f00961dec004819703261a3c19981b70d39005600a809f0ef600240cb81930d1e193c199818b009e008c01581830cd6091c347864f03ea1a941d5862f029e042c34e404f813e1dec004819703261a3c327866b0af2123425c8a0b0012064c04f8197002a1a940c5816d0a76013c0c1862e809f00243a4804d009e0754015409f802a062c0568722807711340618536802b002401d877b032e064c00b818b0b5e16dc2d285b9072e122422383ab0b6216ac05e82df03fa113409584c70996155425d8499080e0d1405785a70a6e16a414d82bb013e082c0ed85a1029e074c1b3817d04ca2692004c009099e0fa400a4009802e062c054818900120794056c38702d102a600b803b0b3d00c614d8031070a0e1c11a83e1055900ee267803a8057005c015805b8bee00be1f680028057064c00186830326191c0c785ad032e1a140c58489005e00ac1c38383076a05941ca866f038e19f40fe812b0ae500be0cb81930d0a063c27b85ac8057005c33f81930c1d000e3578627053a077400181d90c29000e02d86f30dea000c2e5802f098e00aa001c6f5017a05bc0d386870326000a050c0bd064e00bc05c80de8057113401586e880b71bd402d86fb06820764148850b0c2a1ba4106817e80b70fcc343402b8d0e00ac14686d8805718ac05480b701421624357805b0d8e02b437480e700561bd2056c1a7088d016e02d838d082902a631586af014207d419980a90f1214dc14a86e8815307740d186f50c2a02f40c980a3834e000a050c5cb0c561abc0fa80a10c2a1c7c1ae86f501521ba2050c33301721c7437c409d8642150204bc1a70549024e03d8017078203fc1b58476811f03942c5408b8ea21d4c1f140878656036c3784081831e0202041c3ed0ce501a605e80688103052422c407f85be041c05c832108ed01a61908137016e04ba001c0c70005019e15c80a280a7063c07a404b802e04c201dc0170ee500ce39886b48063069c0f1402f817206f2015c5370b7602ba014c2b70825008607e858f016a174200ac017012e1882007c3ed0bb1002631081930d49001e45b89b911b626c44de892110e2022c02940038012242c02388c112ae2544491884f112e00bc0018251000e25540f5800f045600540fd802107fa109405c803a8043001c4aa81eb0456225c1288015016607ea00ac897005e000c128800712aa07ac007847f09060bf421280b10075002600a82630012081c4a9400982a2002200ac8c10062213a004c009013a012a004c2d512b1001e0038009004209c44ac40098012))) (q (q (ReplayFast.packedGroup 6 0x4c3bd80490239004e005800f002301242fc400f801a002c17f800902de02f41f6800f03a600642ba8629018a014c063868d12520d9401c400f87da0fac020846f13ca1ce42ba877b0aed002e02d80490012004c01a80110016148c1f6851e80170044004800b0c06003c0178062801f0044005800900be181a005c00b001202e41908011001a003c0fb83ed011e177401c83651361003e00a8011001d005611f800b8022002c00883eb01e1004e004809d001202e4261843b01190046004803f00460b7c05c8056801f0fb42f84009802214a4004877b001d002636a8527009200241a280130002174c01280110b3e02f400a84b9098611b421c81c9004e168c09a81c30219005621b80130002174c16f85c5007e0094176400980260004024800880270fb4008c083086e16bc2eb8025009e00fc25584c10856004c02885b109360042009c437009e09f44e9807900a9000e0438002802310dc2d78025009e00fc25584b907f60b842b680490b2d002e01683ed0099001e003802d00160fac01980010d29002e1f6802c800f00842938007005a012400583eb00d9002e00580290481002e02282030032001c03f806b0092002c0648030801710dc0a2807f00d6002c00d80351136225406588a2801700b40248021002601a402c8926800f006401e8049000e0adc00581db0342010c02282dd022e03dc03a400b80fe0e04016893f001600ec02d8013006a22ca003c01900fe01ac0038011127e02e400e8961019626141af8014803b01240648015803e26aa008c03d0092076c0d081c3008a004416e8117020500461ee810c8017051449f898501720072003c07f00d601141c0835b0696001c015800b127e00dc4d5400b828a012401081db036606c40e2800b01ee01bc034400780fe01ac1ad804500ca02240308011031a005401b800680c300b4010893f07d6021200cc03d003100c6016807507ca02d44a2402d8042149c21b807d00fe01ac032806100ee00b409e807700c2019403f806b005a052405c832d057a00c2016c6ef0e221c2c122802c80c300f4030834700f501860008061000201dc04583f300ea014c34c408b8d461c4408a859280ef0124078406d81a605c4179406989ea047a02dc4370035005e2d88149004a01c4349400d87da0bfc00680650415003600b803300ca013c02a800d00d200f44d9404d809217fa00bc04d002e0bfc03b806d093d005e010801706a6175a02bc2fb0129005e05e83ed00b605240b7808b009e015c02a8157002d022e02d802305be05241d382ff01da0154006830b098e132c26e840701160994105804d1365016e1a9835107da1a2c3bd869a8013002402d40978012069204ac0090e59024e0048470802f0c7400b408f80120562022c045002d02360048160811700240bd40838ef6149a03ec0830dc9004e1f680128007000c03e4017807a005a042c187011d018e03185ec80031cbc000407f8752000200cc019000101f620f800080f705cc0004079852a000203bc3c3000101b61db800080d70ecc000406585220002030c08d00661c42028c1dd0001013614d8000807b0a74000401b8002012400d86090042171404186e50ef61cbc01e86dc80930764000403d80fe1b7a005c00b096500de05c801e80631bb4387870900a21c52010c097000100560a28937002a250a00bc3cb0001004e05c8534800310243bd80008023026404540018002026c0094001801200042048011038e004c06a838b03350006008800103fe05742f2801700ca008403540178bca07fc0ae801700f60086010815d007a00940ac4017802200042a6401183fe057403d8021002e00442f340178026005c0cd4013881218742f3877b02ba08fc03d806100fa091403480250f0d00062048001000b022401b4001800a01342f38409002600c40ae81c3079e01240eb80e3005201ec17084730002134c06a807703010126002804d006205742f3840900da01e4024802900c201dc30e807b02f2276c4e040798812070c1e780d4809301e41f68048800b102400981c30376038c0dc8147096e00c40ae85e705c20f3c000802901aa001403b807b04360cfa024c0490c210186000877b02b9015e034803f00ad01260308035009100461708085016e01ec0088668807b00f40ae4033864e00ca048c20f0065023619b803281170a7c16840038566000a044c2af0005021e1e6800280e3002407d404b80120372020c3af0095009e00480e0801b07f401940018812000402085e7078a130420e800d000608fc013400d847e003410c80410002179c1e284c1083a08b403d4041806607d40bb4001881202dc0428001007b02e42f240018002054c03840278ed201ea009c027013202541a281c30026000c3bd83cf01aa00a40ae8225006600f41998040804f070c0828026800b00140434085800a13b203ec005035d00f6002803c80f700143164079800a022203bc00509d101ae002862e80cb001432d4061800a176a024c0050aa1008e18f8032803f007c0354017849a000a002c0050ef60fe2002c091027e01840118017000a0d140684023814a008c27384bb00ca05540194005802e01dc1c58005009101de024813f043a0182024c0a500920fe2032c3f1027e0212024c02309ce1264019804900ca000a024c017027e01840e5804880cb) (ReplayFast.packedGroup 3 0x1dec02e4007801e000c06c806680070fb40248005001e002c2a580070006011c11f818d02cd001e0058128800b0014003401386120c341b782550122095a002c4370036002401a800f00161dec1f680490c2e0ebc05e8093010211a4053842b005200143658073042d003e003800b0ef6277421b800f0092002c3bd801b001200cc00983a7001a005409b85f90a6a02f439c8553006a119c234836f083210ac04b825501220c3200ac03300921dec0058009002a17e405e8739089e012a00ac0090016012401983ed00271dec34881150c2d003e0248007001e002c004877b0b1e1a4430b80bd0066044a007c3ed001e)) (q (ReplayFast.packedGroup 2 0x6400080090006012400287050c32052401280710e1d00161f680050006012400080170bf5001600180010d11000e00780f3003210dc0058003001200140278535006a024c233841908d210ac21b804f0d22003405e83af0066004a002c00300160044001877b009201341f586028007001c002800307da) (ReplayFast.packedGroup 0 0x42)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14652 : (runProg 6 (evenMask 217) (s14652,get4 s14652 0) p14652).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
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
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h64 h68 h75 h76 h84 h96 h100 h103 h104 h112 h116 h117 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u104 (R u71 (R u68 Z367 68) 71) 104)
  have u12 := (R u76 Z546 76)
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
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u66 := (R (R (R (R u68 (R Z190 u67 67) 68) u72 72) u84 84) u100 100)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u70 := (R u68 (R u66 (R u65 Z62 65) 66) 68)
  have u74 := (R u68 (R u66 (R u65 Z63 65) 66) 68)
  have u82 := (R u68 (R u66 (R u65 Z64 65) 66) 68)
  have u98 := (R u68 (R u66 (R u65 Z65 65) 66) 68)
  have good : Claims4 f s14652 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z6600,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1787,Z3326,(R Z5441 u96 96)⟩,⟨⟨(R u7 Z714 7),(R Z7062 u74 74),(R u7 Z714 7),(R u7 Z714 7)⟩,Z2245,Z3633,(R (R Z5628 u96 96) u117 117)⟩,⟨⟨Z1104,Z7377,Z1104,Z1104⟩,Z2619,Z4921,Z5854⟩,⟨⟨Z1372,(R Z7697 u98 98),Z1372,Z1372⟩,(R u121 Z2954 121),(R Z5267 u127 127),(R Z6232 u75 75)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z6891 u70 70) u74 74),(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R (R Z1919 u69 69) u97 97) u103 103),Z3413,(R Z5508 u127 127)⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R Z7122 u74 74),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,Z2310,Z3715,(R Z5650 u96 96)⟩,⟨⟨(R u71 Z1158 71),(R Z7488 u116 116),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u20 Z2670 20),(R Z4962 u117 117),(R Z6038 u70 70)⟩,⟨⟨(R u76 Z1423 76),(R Z7768 u116 116),(R u76 Z1423 76),(R u76 Z1423 76)⟩,(R u57 Z3020 57),(R Z5327 u96 96),Z6310⟩⟩,⟨⟨⟨(R Z518 u12 12),(R (R Z6938 u70 70) u98 98),(R Z518 u12 12),(R Z518 u12 12)⟩,(R u104 (R (R (R Z2079 u72 72) u100 100) u103 103) 104),Z3469,(R (R Z5587 u96 96) u100 100)⟩,⟨⟨Z961,(R Z7217 u75 75),Z961,Z961⟩,Z2401,Z3782,Z5715⟩,⟨⟨(R (R (R Z1229 u72 72) u84 84) u96 96),(R (R (R Z7544 u82 82) u98 98) u116 116),(R (R (R Z1229 u72 72) u84 84) u96 96),(R (R (R Z1229 u72 72) u84 84) u96 96)⟩,(R u126 Z2809 126),(R Z4999 u100 100),(R Z6100 u70 70)⟩,⟨(R u126 Z1533 126),(R Z3095 u58 58),Z5371,Z6408⟩⟩,⟨⟨⟨(R (R Z651 u69 69) u73 73),(R Z6997 u70 70),(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,(R (R Z2188 u74 74) u98 98),Z3563,(R Z5609 u96 96)⟩,⟨⟨(R u20 (R Z995 u4 4) 20),Z7301,(R u20 (R Z995 u4 4) 20),(R u20 (R Z995 u4 4) 20)⟩,(R u57 Z2512 57),Z3840,(R Z5784 u117 117)⟩,⟨⟨(R (R Z1314 u30 30) u58 58),(R Z7603 u116 116),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,(R (R (R Z2877 u103 103) u117 117) u127 127),Z5216,(R Z6166 u74 74)⟩,⟨(R (R Z1604 u96 96) u127 127),(R u126 Z3209 126),Z5423,Z6512⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z6638,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),Z3372,(R Z5472 u127 127)⟩,⟨⟨(R u7 Z722 7),(R Z7073 u74 74),(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z2266 u12 12),Z3645,(R Z5638 u96 96)⟩,⟨⟨(R Z1126 u70 70),(R Z7407 u82 82),(R Z1126 u70 70),(R Z1126 u70 70)⟩,Z2635,Z4926,(R (R Z5859 u117 117) u127 127)⟩,⟨⟨(R Z1393 u75 75),Z7720,(R Z1393 u75 75),(R Z1393 u75 75)⟩,(R u121 Z2958 121),(R Z5291 u127 127),Z6244⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z6897 u70 70) u74 74),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1924,Z3424,(R Z5515 u96 96)⟩,⟨⟨(R u112 (R u76 Z791 76) 112),(R Z7133 u74 74),(R u112 (R u76 Z791 76) 112),(R u112 (R u76 Z791 76) 112)⟩,Z2336,Z3737,(R Z5666 u100 100)⟩,⟨⟨(R u71 Z1167 71),(R Z7500 u82 82),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2677,Z4971,(R (R Z6048 u70 70) u82 82)⟩,⟨⟨(R (R Z1442 u84 84) u96 96),Z7791,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,(R u57 Z3030 57),(R Z5342 u96 96),Z6334⟩⟩,⟨⟨⟨(R u76 (R u68 Z592 68) 76),(R (R Z6953 u70 70) u82 82),(R u76 (R u68 Z592 68) 76),(R u76 (R u68 Z592 68) 76)⟩,(R u57 Z2095 57),Z3501,(R (R Z5592 u96 96) u100 100)⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z7242 u75 75),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,(R Z2423 u48 48),Z3789,Z5741⟩,⟨⟨(R u57 Z1239 57),Z7572,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u126 Z2818 126),Z5045,(R Z6112 u74 74)⟩,⟨(R u126 Z1545 126),(R Z3121 u116 116),Z5395,Z6440⟩⟩,⟨⟨⟨Z663,(R Z7024 u70 70),Z663,Z663⟩,Z2196,Z3569,(R Z5614 u96 96)⟩,⟨⟨Z1046,(R Z7316 u82 82),Z1046,Z1046⟩,Z2563,Z3861,(R Z5795 u127 127)⟩,⟨⟨(R (R Z1338 u74 74) u82 82),(R Z7621 u116 116),(R (R Z1338 u74 74) u82 82),(R (R Z1338 u74 74) u82 82)⟩,(R (R Z2926 u116 116) u128 128),(R Z5231 u117 117),(R Z6176 u75 75)⟩,⟨(R u1 Z1663 1),(R u64 (R u62 Z3265 62) 64),Z5428,Z6536⟩⟩⟩,⟨⟨⟨⟨Z267,Z6672,Z267,Z267⟩,Z1821,Z3378,(R Z5484 u117 117)⟩,⟨⟨(R u71 Z739 71),(R Z7081 u74 74),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u112 Z2274 112),Z3674,(R (R Z5642 u96 96) u127 127)⟩,⟨⟨(R u7 Z1132 7),Z7430,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2658,Z4932,(R Z5867 u127 127)⟩,⟨⟨Z1398,(R Z7739 u116 116),Z1398,Z1398⟩,(R u121 Z2962 121),(R Z5308 u117 117),Z6260⟩⟩,⟨⟨⟨(R u1 Z392 1),(R (R Z6911 u70 70) u75 75),(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R (R Z1950 u40 40) u46 46) u54 54),Z3430,(R (R Z5520 u96 96) u127 127)⟩,⟨⟨(R u20 Z866 20),(R Z7139 u74 74),(R u20 Z866 20),(R u20 Z866 20)⟩,(R u126 Z2380 126),Z3754,(R Z5693 u100 100)⟩,⟨⟨(R u71 Z1174 71),(R (R Z7510 u82 82) u116 116),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u20 Z2681 20),(R Z4982 u96 96),(R Z6060 u70 70)⟩,⟨⟨Z1475,(R (R Z7817 u98 98) u116 116),Z1475,Z1475⟩,(R u57 Z3034 57),(R Z5347 u96 96),(R Z6356 u82 82)⟩⟩,⟨⟨⟨Z620,(R Z6965 u70 70),Z620,Z620⟩,Z2151,Z3515,(R (R (R Z5597 u96 96) u100 100) u127 127)⟩,⟨⟨(R u20 Z975 20),(R Z7261 u75 75),(R u20 Z975 20),(R u20 Z975 20)⟩,(R (R Z2453 u103 103) u127 127),Z3806,(R Z5752 u127 127)⟩,⟨⟨(R u121 Z1265 121),(R Z7589 u98 98),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2830,(R Z5056 u127 127),(R Z6130 u74 74)⟩,⟨Z1560,(R u126 Z3197 126),(R Z5407 u127 127),Z6452⟩⟩,⟨⟨⟨(R (R Z700 u70 70) u74 74),(R (R Z7036 u70 70) u116 116),(R (R Z700 u70 70) u74 74),(R (R Z700 u70 70) u74 74)⟩,Z2220,Z3579,(R Z5619 u96 96)⟩,⟨⟨(R (R Z1073 u69 69) u117 117),Z7347,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,(R Z2584 u58 58),Z3866,(R Z5816 u127 127)⟩,⟨⟨Z1346,Z7646,Z1346,Z1346⟩,(R u57 Z2946 57),(R Z5238 u96 96),(R Z6194 u75 75)⟩,⟨Z1723,(R u64 (R u62 Z3277 62) 64),(R Z5432 u96 96),Z6554⟩⟩⟩,⟨⟨⟨⟨(R Z272 u2 2),(R Z6710 u116 116),(R Z272 u2 2),(R Z272 u2 2)⟩,Z1871,Z3386,(R Z5502 u127 127)⟩,⟨⟨(R u71 Z751 71),(R Z7101 u74 74),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u112 (R u76 Z2281 76) 112),Z3708,(R (R Z5646 u96 96) u127 127)⟩,⟨⟨(R u7 Z1143 7),Z7455,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R Z2663 u116 116),Z4946,(R Z5872 u127 127)⟩,⟨⟨(R u20 Z1405 20),Z7755,(R u20 Z1405 20),(R u20 Z1405 20)⟩,(R u126 (R u121 Z2996 121) 126),Z5319,(R Z6294 u82 82)⟩⟩,⟨⟨⟨(R (R Z462 u2 2) u12 12),(R Z6926 u70 70),(R (R Z462 u2 2) u12 12),(R (R Z462 u2 2) u12 12)⟩,(R u7 Z1993 7),Z3446,(R Z5576 u127 127)⟩,⟨⟨(R u20 Z879 20),(R Z7182 u75 75),(R u20 Z879 20),(R u20 Z879 20)⟩,(R u126 (R u112 Z2390 112) 126),Z3775,(R (R Z5701 u100 100) u127 127)⟩,⟨⟨(R u20 Z1195 20),(R Z7525 u82 82),(R u20 Z1195 20),(R u20 Z1195 20)⟩,(R u20 Z2686 20),(R Z4988 u96 96),(R Z6080 u70 70)⟩,⟨⟨Z1496,(R Z7842 u116 116),Z1496,Z1496⟩,(R u121 Z3058 121),(R (R Z5351 u96 96) u127 127),(R Z6386 u82 82)⟩⟩,⟨⟨⟨(R (R Z646 u69 69) u73 73),(R Z6986 u70 70),(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,(R Z2183 u98 98),Z3524,(R (R Z5604 u96 96) u117 117)⟩,⟨⟨(R u20 Z985 20),(R (R Z7290 u75 75) u116 116),(R u20 Z985 20),(R u20 Z985 20)⟩,(R u112 (R u104 Z2495 104) 112),Z3830,(R Z5767 u127 127)⟩,⟨⟨Z1302,Z7594,Z1302,Z1302⟩,Z2858,Z5206,(R Z6146 u74 74)⟩,⟨(R Z1600 u96 96),(R u126 Z3205 126),(R Z5416 u127 127),Z6484⟩⟩,⟨⟨⟨(R (R Z704 u70 70) u74 74),(R (R Z7049 u74 74) u75 75),(R (R Z704 u70 70) u74 74),(R (R Z704 u70 70) u74 74)⟩,(R Z2239 u75 75),Z3611,(R Z5623 u96 96)⟩,⟨⟨Z1079,(R Z7360 u116 116),Z1079,Z1079⟩,(R (R (R Z2610 u82 82) u98 98) u116 116),(R Z4069 u96 96),(R (R Z5834 u117 117) u127 127)⟩,⟨⟨Z1363,(R (R Z7665 u98 98) u116 116),Z1363,Z1363⟩,(R u121 Z2950 121),(R Z5245 u96 96),(R Z6218 u75 75)⟩,⟨(R Z1736 u2 2),Z3319,(R Z5437 u96 96),Z6576⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z6602 u98 98),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1788,Z3328,(R (R Z5442 u96 96) u127 127)⟩,⟨⟨(R u7 Z716 7),(R Z7064 u74 74),(R u7 Z716 7),(R u7 Z716 7)⟩,Z2250,Z3637,(R Z5629 u96 96)⟩,⟨⟨(R (R Z1123 u70 70) u82 82),Z7385,(R (R Z1123 u70 70) u82 82),(R (R Z1123 u70 70) u82 82)⟩,Z2620,Z4922,Z5855⟩,⟨⟨Z1389,Z7699,Z1389,Z1389⟩,(R u121 Z2955 121),Z5271,Z6234⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R Z6892 u70 70) u74 74),(R u7 Z317 7),(R u7 Z317 7)⟩,(R (R (R (R Z1920 u69 69) u97 97) u103 103) u117 117),Z3415,(R (R Z5509 u96 96) u100 100)⟩,⟨⟨(R Z782 u48 48),(R (R Z7126 u74 74) u116 116),(R Z782 u48 48),(R Z782 u48 48)⟩,(R (R Z2318 u46 46) u61 61),Z3725,(R (R Z5651 u96 96) u127 127)⟩,⟨⟨(R u71 Z1161 71),(R Z7491 u82 82),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u20 Z2673 20),(R Z4965 u127 127),(R Z6040 u70 70)⟩,⟨⟨Z1424,(R Z7772 u98 98),Z1424,Z1424⟩,(R u57 Z3021 57),(R Z5339 u127 127),Z6316⟩⟩,⟨⟨⟨Z519,(R Z6940 u70 70),Z519,Z519⟩,Z2083,Z3470,(R (R Z5588 u96 96) u100 100)⟩,⟨⟨(R (R (R Z964 u67 67) u81 81) u84 84),(R Z7221 u75 75),(R (R (R Z964 u67 67) u81 81) u84 84),(R (R (R Z964 u67 67) u81 81) u84 84)⟩,Z2412,Z3783,(R Z5716 u127 127)⟩,⟨⟨(R (R (R Z1233 u72 72) u84 84) u96 96),(R (R Z7564 u82 82) u116 116),(R (R (R Z1233 u72 72) u84 84) u96 96),(R (R (R Z1233 u72 72) u84 84) u96 96)⟩,(R u126 Z2812 126),(R Z5000 u100 100),(R Z6106 u74 74)⟩,⟨(R u126 Z1535 126),(R (R Z3118 u116 116) u128 128),Z5380,Z6416⟩⟩,⟨⟨⟨Z653,(R (R Z7001 u70 70) u98 98),Z653,Z653⟩,Z2189,Z3564,(R Z5611 u96 96)⟩,⟨⟨Z1023,Z7303,Z1023,Z1023⟩,(R u57 Z2518 57),Z3854,(R (R Z5785 u117 117) u127 127)⟩,⟨⟨Z1315,(R Z7616 u116 116),Z1315,Z1315⟩,Z2878,(R Z5221 u127 127),(R Z6168 u74 74)⟩,⟨Z1611,(R (R u126 Z3210 126) u128 128),Z5425,Z6524⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z6646 u116 116),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R (R (R Z1816 u67 67) u100 100) u103 103),Z3373,Z5479⟩,⟨⟨(R u7 Z723 7),(R Z7076 u74 74),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u112 Z2269 112),Z3647,(R (R Z5639 u96 96) u117 117)⟩,⟨⟨(R (R Z1127 u70 70) u82 82),Z7413,(R (R Z1127 u70 70) u82 82),(R (R Z1127 u70 70) u82 82)⟩,Z2637,Z4927,(R Z5861 u127 127)⟩,⟨⟨Z1394,Z7727,Z1394,Z1394⟩,(R u121 Z2959 121),Z5300,Z6248⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z6898 u70 70) u74 74),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1931,Z3425,(R (R Z5517 u96 96) u117 117)⟩,⟨⟨(R u112 (R u76 Z797 76) 112),(R Z7134 u74 74),(R u112 (R u76 Z797 76) 112),(R u112 (R u76 Z797 76) 112)⟩,Z2342,Z3739,(R Z5670 u100 100)⟩,⟨⟨(R u71 Z1169 71),(R Z7502 u82 82),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2678,(R Z4975 u117 117),(R Z6050 u70 70)⟩,⟨⟨Z1447,(R Z7796 u116 116),Z1447,Z1447⟩,(R u57 Z3031 57),(R Z5343 u96 96),Z6340⟩⟩,⟨⟨⟨(R u76 (R (R Z595 u74 74) u75 75) 76),(R (R Z6955 u70 70) u82 82),(R u76 (R (R Z595 u74 74) u75 75) 76),(R u76 (R (R Z595 u74 74) u75 75) 76)⟩,(R u121 Z2112 121),Z3505,(R (R Z5593 u96 96) u100 100)⟩,⟨⟨(R u20 Z971 20),(R Z7244 u75 75),(R u20 Z971 20),(R u20 Z971 20)⟩,(R Z2426 u48 48),Z3792,(R Z5742 u127 127)⟩,⟨⟨(R u57 Z1242 57),Z7578,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z2821 u117 117),(R Z5046 u127 127),(R (R Z6114 u74 74) u82 82)⟩,⟨(R u126 Z1546 126),(R (R Z3123 u116 116) u128 128),(R Z5396 u127 127),(R Z6442 u116 116)⟩⟩,⟨⟨⟨(R (R Z675 u30 30) u46 46),(R Z7026 u70 70),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,Z2198,Z3570,(R Z5615 u96 96)⟩,⟨⟨Z1047,Z7322,Z1047,Z1047⟩,Z2576,Z3862,(R Z5810 u127 127)⟩,⟨⟨(R (R Z1339 u74 74) u82 82),Z7637,(R (R Z1339 u74 74) u82 82),(R (R Z1339 u74 74) u82 82)⟩,(R u57 Z2939 57),(R Z5234 u127 127),(R Z6182 u75 75)⟩,⟨(R u1 Z1666 1),(R u64 (R u62 Z3266 62) 64),Z5429,(R Z6538 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R Z268 u2 2),(R Z6694 u116 116),(R Z268 u2 2),(R Z268 u2 2)⟩,Z1826,Z3382,Z5486⟩,⟨⟨(R u71 Z740 71),(R (R Z7084 u74 74) u82 82),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u112 (R u76 Z2275 76) 112),Z3675,(R (R Z5643 u96 96) u117 117)⟩,⟨⟨(R u7 Z1135 7),Z7438,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2659,(R Z4933 u117 117),(R Z5868 u127 127)⟩,⟨⟨(R u20 Z1399 20),(R Z7745 u98 98),(R u20 Z1399 20),(R u20 Z1399 20)⟩,(R u121 Z2963 121),(R Z5311 u127 127),Z6272⟩⟩,⟨⟨⟨(R u1 Z398 1),(R (R Z6913 u70 70) u75 75),(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1975 u70 70) u98 98),Z3441,(R Z5526 u100 100)⟩,⟨⟨(R u20 Z868 20),(R (R Z7143 u74 74) u116 116),(R u20 Z868 20),(R u20 Z868 20)⟩,(R u126 Z2384 126),Z3756,(R Z5696 u100 100)⟩,⟨⟨(R u71 Z1175 71),(R Z7516 u82 82),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u20 Z2682 20),(R Z4983 u96 96),(R Z6062 u70 70)⟩,⟨⟨Z1476,(R Z7828 u116 116),Z1476,Z1476⟩,(R u121 Z3046 121),(R (R Z5348 u96 96) u117 117),(R Z6362 u82 82)⟩⟩,⟨⟨⟨Z621,(R Z6976 u70 70),Z621,Z621⟩,(R (R Z2157 u46 46) u58 58),Z3519,(R Z5599 u96 96)⟩,⟨⟨(R u20 Z977 20),(R (R Z7266 u75 75) u98 98),(R u20 Z977 20),(R u20 Z977 20)⟩,(R u112 (R u104 Z2482 104) 112),Z3808,Z5759⟩,⟨⟨(R u121 Z1268 121),Z7590,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2836,Z5193,(R Z6132 u74 74)⟩,⟨Z1566,(R u126 Z3198 126),(R Z5411 u127 127),Z6456⟩⟩,⟨⟨⟨(R Z701 u74 74),(R (R (R Z7039 u74 74) u75 75) u82 82),(R Z701 u74 74),(R Z701 u74 74)⟩,Z2226,Z3589,(R Z5620 u96 96)⟩,⟨⟨(R (R (R Z1075 u69 69) u81 81) u117 117),Z7349,(R (R (R Z1075 u69 69) u81 81) u117 117),(R (R (R Z1075 u69 69) u81 81) u117 117)⟩,(R (R Z2585 u54 54) u58 58),Z3868,(R Z5827 u127 127)⟩,⟨⟨Z1347,(R Z7650 u116 116),Z1347,Z1347⟩,(R u57 Z2947 57),(R Z5239 u96 96),(R Z6200 u75 75)⟩,⟨Z1724,(R u64 (R u62 Z3279 62) 64),(R Z5433 u96 96),Z6560⟩⟩⟩,⟨⟨⟨⟨(R u7 Z302 7),(R (R (R Z6887 u70 70) u74 74) u82 82),(R u7 Z302 7),(R u7 Z302 7)⟩,Z1879,Z3388,(R Z5504 u117 117)⟩,⟨⟨(R Z754 u75 75),(R (R Z7105 u74 74) u116 116),(R Z754 u75 75),(R Z754 u75 75)⟩,(R u76 Z2284 76),Z3710,(R (R Z5647 u96 96) u117 117)⟩,⟨⟨(R u7 Z1146 7),Z7457,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2667,Z4950,(R (R Z6030 u70 70) u74 74)⟩,⟨⟨Z1407,(R Z7757 u116 116),Z1407,Z1407⟩,(R u126 (R u121 Z2997 121) 126),Z5321,Z6300⟩⟩,⟨⟨⟨(R (R Z464 u2 2) u12 12),(R Z6928 u70 70),(R (R Z464 u2 2) u12 12),(R (R Z464 u2 2) u12 12)⟩,(R u7 Z1995 7),Z3447,(R (R Z5583 u117 117) u127 127)⟩,⟨⟨Z882,(R Z7184 u75 75),Z882,Z882⟩,(R u126 Z2391 126),Z3776,(R Z5705 u100 100)⟩,⟨⟨(R u20 Z1200 20),(R Z7530 u82 82),(R u20 Z1200 20),(R u20 Z1200 20)⟩,Z2735,(R Z4989 u96 96),(R Z6086 u70 70)⟩,⟨⟨Z1497,Z7850,Z1497,Z1497⟩,(R u121 Z3060 121),(R Z5357 u100 100),(R (R Z6394 u82 82) u116 116)⟩⟩,⟨⟨⟨(R (R Z647 u69 69) u73 73),(R Z6988 u70 70),(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,(R Z2185 u74 74),Z3525,(R Z5606 u96 96)⟩,⟨⟨(R u20 Z988 20),(R (R Z7292 u75 75) u116 116),(R u20 Z988 20),(R u20 Z988 20)⟩,(R u112 (R u104 Z2498 104) 112),Z3833,Z5777⟩,⟨⟨(R (R Z1310 u30 30) u58 58),(R Z7595 u116 116),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,(R (R (R Z2872 u103 103) u117 117) u127 127),(R Z5207 u127 127),(R Z6154 u74 74)⟩,⟨(R (R Z1601 u96 96) u127 127),(R u126 Z3206 126),(R Z5417 u127 127),(R Z6488 u116 116)⟩⟩,⟨⟨⟨Z705,(R (R (R Z7051 u74 74) u75 75) u116 116),Z705,Z705⟩,(R Z2240 u75 75),Z3613,(R (R Z5624 u96 96) u127 127)⟩,⟨⟨Z1082,(R Z7362 u98 98),Z1082,Z1082⟩,(R (R Z2611 u82 82) u98 98),Z4197,(R Z5836 u127 127)⟩,⟨⟨Z1365,Z7674,Z1365,Z1365⟩,(R u121 Z2951 121),(R (R Z5246 u96 96) u127 127),(R Z6224 u75 75)⟩,⟨(R Z1737 u2 2),Z3321,(R Z5438 u96 96),Z6580⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z6614 u98 98),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1789,Z3337,(R (R Z5453 u100 100) u127 127)⟩,⟨⟨(R u7 Z719 7),(R (R Z7066 u74 74) u116 116),(R u7 Z719 7),(R u7 Z719 7)⟩,Z2256,Z3642,(R Z5630 u96 96)⟩,⟨⟨(R Z1124 u82 82),Z7387,(R Z1124 u82 82),(R Z1124 u82 82)⟩,Z2623,Z4923,(R Z5856 u127 127)⟩,⟨⟨(R Z1390 u75 75),(R Z7703 u116 116),(R Z1390 u75 75),(R Z1390 u75 75)⟩,(R u121 Z2956 121),(R Z5276 u127 127),Z6236⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R (R Z6893 u70 70) u74 74) u98 98),(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R (R Z1921 u69 69) u103 103) u117 117),Z3417,(R Z5512 u96 96)⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R Z7128 u74 74),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,(R (R Z2320 u46 46) u61 61),Z3732,(R (R Z5652 u96 96) u127 127)⟩,⟨⟨(R u71 Z1163 71),(R Z7495 u82 82),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u20 Z2675 20),(R Z4966 u96 96),(R Z6042 u70 70)⟩,⟨⟨(R u76 Z1430 76),Z7778,(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R u57 Z3022 57),(R (R Z5340 u96 96) u100 100),(R Z6318 u98 98)⟩⟩,⟨⟨⟨(R u76 (R u68 Z589 68) 76),(R Z6942 u70 70),(R u76 (R u68 Z589 68) 76),(R u76 (R u68 Z589 68) 76)⟩,(R u57 Z2086 57),Z3471,(R (R Z5589 u96 96) u100 100)⟩,⟨⟨(R (R (R Z966 u67 67) u81 81) u84 84),(R Z7232 u75 75),(R (R (R Z966 u67 67) u81 81) u84 84),(R (R (R Z966 u67 67) u81 81) u84 84)⟩,Z2413,Z3784,(R Z5724 u127 127)⟩,⟨⟨(R (R (R Z1234 u72 72) u84 84) u96 96),(R (R Z7566 u82 82) u116 116),(R (R (R Z1234 u72 72) u84 84) u96 96),(R (R (R Z1234 u72 72) u84 84) u96 96)⟩,(R u126 Z2813 126),(R Z5035 u127 127),(R Z6108 u74 74)⟩,⟨(R u126 Z1536 126),(R (R Z3119 u116 116) u128 128),(R Z5381 u127 127),Z6422⟩⟩,⟨⟨⟨Z654,(R Z7003 u70 70),Z654,Z654⟩,Z2193,Z3566,(R Z5612 u96 96)⟩,⟨⟨Z1032,(R Z7305 u116 116),Z1032,Z1032⟩,(R u121 Z2535 121),Z3858,(R Z5787 u127 127)⟩,⟨⟨(R Z1336 u82 82),Z7619,(R Z1336 u82 82),(R Z1336 u82 82)⟩,(R u104 Z2907 104),(R Z5222 u96 96),(R Z6172 u75 75)⟩,⟨Z1614,(R u64 Z3220 64),Z5426,Z6532⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z6650,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R (R (R Z1817 u67 67) u97 97) u103 103),Z3375,(R Z5480 u127 127)⟩,⟨⟨(R u7 Z725 7),(R Z7078 u74 74),(R u7 Z725 7),(R u7 Z725 7)⟩,Z2271,Z3651,(R Z5640 u96 96)⟩,⟨⟨(R (R Z1128 u70 70) u82 82),Z7417,(R (R Z1128 u70 70) u82 82),(R (R Z1128 u70 70) u82 82)⟩,Z2638,Z4929,(R Z5862 u127 127)⟩,⟨⟨Z1395,(R Z7733 u98 98),Z1395,Z1395⟩,(R u121 Z2960 121),Z5301,Z6252⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R (R Z6899 u70 70) u74 74) u116 116),(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R (R Z1945 u40 40) u46 46) u54 54),Z3427,(R Z5518 u96 96)⟩,⟨⟨(R u1 Z817 1),(R Z7136 u74 74),(R u1 Z817 1),(R u1 Z817 1)⟩,Z2344,Z3741,(R (R Z5671 u100 100) u127 127)⟩,⟨⟨(R u71 Z1171 71),(R Z7506 u82 82),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u20 Z2679 20),(R Z4978 u127 127),(R Z6052 u70 70)⟩,⟨⟨Z1461,(R (R Z7806 u98 98) u116 116),Z1461,Z1461⟩,(R u57 Z3032 57),(R Z5344 u96 96),(R Z6342 u116 116)⟩⟩,⟨⟨⟨Z599,(R (R (R Z6957 u70 70) u82 82) u116 116),Z599,Z599⟩,(R u121 Z2115 121),Z3509,(R (R Z5595 u96 96) u100 100)⟩,⟨⟨(R u20 Z972 20),(R Z7251 u75 75),(R u20 Z972 20),(R u20 Z972 20)⟩,(R u112 Z2428 112),Z3801,(R Z5748 u117 117)⟩,⟨⟨(R u57 Z1244 57),Z7582,(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2826,(R Z5052 u117 117),(R Z6118 u74 74)⟩,⟨Z1554,(R u126 (R u121 Z3156 121) 126),Z5405,Z6446⟩⟩,⟨⟨⟨(R (R Z678 u30 30) u46 46),(R Z7031 u70 70),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,Z2207,Z3572,(R (R Z5616 u96 96) u127 127)⟩,⟨⟨Z1049,Z7326,Z1049,Z1049⟩,(R (R Z2581 u54 54) u58 58),Z3863,(R (R Z5813 u117 117) u127 127)⟩,⟨⟨(R (R Z1340 u74 74) u82 82),Z7639,(R (R Z1340 u74 74) u82 82),(R (R Z1340 u74 74) u82 82)⟩,(R u57 Z2941 57),(R Z5236 u96 96),(R Z6188 u75 75)⟩,⟨(R u1 Z1672 1),(R u64 (R u62 Z3268 62) 64),(R Z5430 u127 127),Z6542⟩⟩⟩,⟨⟨⟨⟨(R Z269 u2 2),(R Z6704 u116 116),(R Z269 u2 2),(R Z269 u2 2)⟩,Z1832,Z3384,(R Z5487 u127 127)⟩,⟨⟨(R u71 Z745 71),(R (R (R Z7093 u74 74) u82 82) u116 116),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u76 Z2278 76),Z3677,(R Z5644 u96 96)⟩,⟨⟨(R u7 Z1137 7),Z7440,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R Z2660 u116 116),Z4934,(R (R Z5870 u117 117) u127 127)⟩,⟨⟨Z1401,(R Z7747 u98 98),Z1401,Z1401⟩,(R u121 Z2964 121),(R Z5312 u127 127),(R Z6288 u116 116)⟩⟩,⟨⟨⟨Z459,(R Z6923 u70 70),Z459,Z459⟩,(R u7 Z1990 7),Z3443,(R Z5558 u127 127)⟩,⟨⟨(R u20 Z875 20),(R (R Z7170 u74 74) u116 116),(R u20 Z875 20),(R u20 Z875 20)⟩,(R u126 (R u112 Z2386 112) 126),Z3757,(R (R Z5697 u100 100) u127 127)⟩,⟨⟨Z1182,(R Z7518 u82 82),Z1182,Z1182⟩,(R u20 Z2684 20),(R Z4985 u96 96),(R Z6068 u70 70)⟩,⟨⟨Z1487,Z7837,Z1487,Z1487⟩,(R u121 Z3047 121),(R Z5349 u96 96),(R Z6368 u82 82)⟩⟩,⟨⟨⟨Z628,(R Z6978 u70 70),Z628,Z628⟩,(R (R Z2159 u46 46) u58 58),Z3521,(R Z5600 u96 96)⟩,⟨⟨(R u20 Z981 20),(R Z7279 u75 75),(R u20 Z981 20),(R u20 Z981 20)⟩,(R u112 (R u104 Z2485 104) 112),Z3823,(R Z5760 u127 127)⟩,⟨⟨(R u121 Z1274 121),Z7591,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2839,(R Z5195 u96 96),(R (R Z6138 u74 74) u98 98)⟩,⟨Z1574,(R u126 Z3199 126),(R Z5413 u117 117),Z6460⟩⟩,⟨⟨⟨(R Z702 u70 70),(R (R (R Z7045 u74 74) u75 75) u98 98),(R Z702 u70 70),(R Z702 u70 70)⟩,(R Z2237 u75 75),Z3596,(R (R Z5621 u96 96) u117 117)⟩,⟨⟨Z1076,Z7356,Z1076,Z1076⟩,(R (R Z2586 u54 54) u58 58),Z3875,(R Z5831 u127 127)⟩,⟨⟨Z1349,(R Z7652 u98 98),Z1349,Z1349⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5241 u96 96),(R (R Z6202 u75 75) u98 98)⟩,⟨Z1726,Z3317,(R Z5434 u96 96),(R Z6562 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u7 Z305 7),(R (R Z6888 u70 70) u74 74),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1885,Z3390,(R (R Z5505 u117 117) u127 127)⟩,⟨⟨Z758,(R Z7109 u74 74),Z758,Z758⟩,(R u112 (R u76 Z2287 76) 112),Z3712,(R (R Z5648 u96 96) u117 117)⟩,⟨⟨(R u7 Z1148 7),(R Z7462 u98 98),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2668,Z4952,(R (R Z6032 u70 70) u74 74)⟩,⟨⟨(R u20 Z1409 20),Z7763,(R u20 Z1409 20),(R u20 Z1409 20)⟩,(R u126 (R u121 Z2998 121) 126),Z5325,Z6304⟩⟩,⟨⟨⟨(R Z514 u12 12),(R (R Z6930 u70 70) u116 116),(R Z514 u12 12),(R Z514 u12 12)⟩,(R u7 Z1997 7),Z3451,(R Z5585 u127 127)⟩,⟨⟨(R u20 Z926 20),(R Z7196 u75 75),(R u20 Z926 20),(R u20 Z926 20)⟩,(R u126 Z2393 126),Z3778,(R (R Z5706 u100 100) u127 127)⟩,⟨⟨Z1206,(R Z7533 u82 82),Z1206,Z1206⟩,(R (R Z2741 u54 54) u61 61),(R (R Z4990 u96 96) u127 127),(R Z6092 u70 70)⟩,⟨⟨Z1498,(R Z7852 u116 116),Z1498,Z1498⟩,Z3071,(R Z5361 u100 100),(R Z6400 u82 82)⟩⟩,⟨⟨⟨(R Z649 u69 69),(R (R Z6990 u70 70) u116 116),(R Z649 u69 69),(R Z649 u69 69)⟩,(R (R Z2186 u74 74) u98 98),Z3531,(R (R Z5607 u96 96) u127 127)⟩,⟨⟨(R u20 Z992 20),Z7298,(R u20 Z992 20),(R u20 Z992 20)⟩,(R (R u112 Z2503 112) u128 128),Z3835,(R Z5778 u127 127)⟩,⟨⟨(R (R Z1311 u30 30) u58 58),Z7596,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,(R (R (R Z2875 u103 103) u117 117) u127 127),Z5208,(R Z6158 u74 74)⟩,⟨(R (R Z1602 u96 96) u127 127),(R u126 Z3207 126),(R Z5418 u96 96),Z6492⟩⟩,⟨⟨⟨(R u7 Z707 7),(R Z7056 u74 74),(R u7 Z707 7),(R u7 Z707 7)⟩,Z2242,Z3620,(R Z5626 u96 96)⟩,⟨⟨Z1088,Z7364,Z1088,Z1088⟩,(R (R (R Z2612 u82 82) u98 98) u116 116),Z4313,(R Z5837 u127 127)⟩,⟨⟨Z1367,Z7682,Z1367,Z1367⟩,(R u121 Z2952 121),(R Z5248 u100 100),(R (R Z6226 u75 75) u116 116)⟩,⟨Z1773,Z3323,(R (R Z5439 u96 96) u117 117),Z6592⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z6622 u98 98) u116 116),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),Z3339,(R Z5463 u127 127)⟩,⟨⟨(R u7 Z720 7),(R Z7070 u74 74),(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R Z2264 u12 12) u48 48),Z3644,(R (R Z5631 u96 96) u127 127)⟩,⟨⟨(R (R Z1125 u70 70) u82 82),(R Z7405 u82 82),(R (R Z1125 u70 70) u82 82),(R (R Z1125 u70 70) u82 82)⟩,Z2632,(R Z4924 u96 96),(R Z5857 u117 117)⟩,⟨⟨(R Z1391 u75 75),Z7719,(R Z1391 u75 75),(R Z1391 u75 75)⟩,(R u121 Z2957 121),Z5282,(R Z6240 u82 82)⟩⟩,⟨⟨⟨(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u72 72) u103 103),(R (R Z6895 u70 70) u74 74),(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u72 72) u103 103),(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u72 72) u103 103)⟩,(R (R (R (R Z1923 u69 69) u97 97) u103 103) u117 117),Z3422,(R Z5513 u96 96)⟩,⟨⟨(R u76 Z785 76),(R Z7131 u74 74),(R u76 Z785 76),(R u76 Z785 76)⟩,Z2334,Z3733,(R (R Z5662 u100 100) u127 127)⟩,⟨⟨(R u71 Z1165 71),(R (R Z7499 u82 82) u116 116),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u20 Z2676 20),Z4968,(R Z6044 u70 70)⟩,⟨⟨(R u76 Z1436 76),Z7783,(R u76 Z1436 76),(R u76 Z1436 76)⟩,(R u57 Z3029 57),(R Z5341 u96 96),Z6328⟩⟩,⟨⟨⟨(R u76 (R u68 Z590 68) 76),(R (R Z6944 u70 70) u116 116),(R u76 (R u68 Z590 68) 76),(R u76 (R u68 Z590 68) 76)⟩,(R u57 Z2089 57),Z3472,(R (R Z5590 u96 96) u100 100)⟩,⟨⟨(R (R (R Z967 u67 67) u81 81) u84 84),(R Z7234 u75 75),(R (R (R Z967 u67 67) u81 81) u84 84),(R (R (R Z967 u67 67) u81 81) u84 84)⟩,Z2415,Z3786,(R Z5731 u127 127)⟩,⟨⟨Z1235,Z7568,Z1235,Z1235⟩,(R u126 Z2816 126),Z5044,(R Z6110 u74 74)⟩,⟨(R u126 Z1544 126),(R Z3120 u128 128),Z5388,Z6428⟩⟩,⟨⟨⟨Z657,(R Z7005 u70 70),Z657,Z657⟩,Z2194,Z3568,(R (R Z5613 u96 96) u117 117)⟩,⟨⟨Z1044,(R Z7314 u82 82),Z1044,Z1044⟩,Z2560,Z3859,(R Z5788 u127 127)⟩,⟨⟨(R Z1337 u74 74),Z7620,(R Z1337 u74 74),(R Z1337 u74 74)⟩,(R u104 Z2914 104),Z5227,(R Z6174 u75 75)⟩,⟨(R u64 Z1616 64),Z3231,(R Z5427 u117 117),Z6534⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z6664,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1820,Z3376,Z5483⟩,⟨⟨(R u71 Z733 71),(R (R Z7080 u74 74) u116 116),(R u71 Z733 71),(R u71 Z733 71)⟩,(R u76 Z2272 76),Z3656,(R Z5641 u96 96)⟩,⟨⟨Z1129,Z7428,Z1129,Z1129⟩,Z2655,Z4931,(R (R Z5865 u117 117) u127 127)⟩,⟨⟨(R u20 Z1396 20),Z7735,(R u20 Z1396 20),(R u20 Z1396 20)⟩,(R u121 Z2961 121),(R Z5302 u127 127),Z6256⟩⟩,⟨⟨⟨(R u1 Z389 1),(R (R Z6900 u70 70) u74 74),(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R Z1949 u46 46) u54 54),Z3428,(R Z5519 u96 96)⟩,⟨⟨(R u1 Z823 1),(R (R Z7137 u74 74) u98 98),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u126 (R u112 Z2377 112) 126),Z3752,(R (R Z5686 u100 100) u127 127)⟩,⟨⟨(R u71 Z1172 71),(R Z7508 u82 82),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2680,(R (R Z4979 u96 96) u100 100),(R Z6056 u70 70)⟩,⟨⟨(R (R Z1470 u30 30) u61 61),(R (R Z7815 u98 98) u116 116),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u57 Z3033 57),(R Z5346 u96 96),Z6348⟩⟩,⟨⟨⟨Z609,(R Z6961 u70 70),Z609,Z609⟩,(R u121 Z2121 121),Z3512,(R (R Z5596 u96 96) u100 100)⟩,⟨⟨(R u20 Z974 20),(R Z7253 u75 75),(R u20 Z974 20),(R u20 Z974 20)⟩,(R u112 Z2434 112),Z3805,(R (R Z5749 u117 117) u127 127)⟩,⟨⟨(R u57 Z1248 57),Z7588,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2827,(R Z5055 u127 127),(R Z6122 u74 74)⟩,⟨Z1557,(R u126 (R u121 Z3157 121) 126),Z5406,Z6448⟩⟩,⟨⟨⟨(R (R Z699 u70 70) u74 74),(R (R Z7034 u70 70) u116 116),(R (R Z699 u70 70) u74 74),(R (R Z699 u70 70) u74 74)⟩,Z2217,Z3574,(R Z5617 u96 96)⟩,⟨⟨(R (R (R Z1072 u69 69) u81 81) u117 117),Z7337,(R (R (R Z1072 u69 69) u81 81) u117 117),(R (R (R Z1072 u69 69) u81 81) u117 117)⟩,(R (R Z2582 u54 54) u58 58),Z3864,(R Z5815 u127 127)⟩,⟨⟨Z1341,(R Z7641 u116 116),Z1341,Z1341⟩,(R u57 Z2945 57),(R Z5237 u96 96),(R Z6192 u75 75)⟩,⟨Z1717,(R u64 (R u62 Z3275 62) 64),(R (R Z5431 u96 96) u100 100),Z6548⟩⟩⟩,⟨⟨⟨⟨(R Z270 u2 2),Z6708,(R Z270 u2 2),(R Z270 u2 2)⟩,(R Z1839 u40 40),Z3385,(R Z5498 u127 127)⟩,⟨⟨(R u71 Z746 71),(R Z7097 u74 74),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u112 Z2280 112),Z3707,(R Z5645 u96 96)⟩,⟨⟨(R u7 Z1141 7),Z7447,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z2661 u116 116),(R Z4936 u127 127),(R (R Z5871 u117 117) u127 127)⟩,⟨⟨(R u20 Z1403 20),Z7753,(R u20 Z1403 20),(R u20 Z1403 20)⟩,(R u126 (R u121 Z2992 121) 126),(R Z5314 u96 96),Z6292⟩⟩,⟨⟨⟨(R (R Z461 u2 2) u12 12),(R (R Z6924 u70 70) u98 98),(R (R Z461 u2 2) u12 12),(R (R Z461 u2 2) u12 12)⟩,(R u7 Z1992 7),Z3445,(R Z5565 u127 127)⟩,⟨⟨(R u20 Z877 20),(R (R Z7172 u74 74) u116 116),(R u20 Z877 20),(R u20 Z877 20)⟩,(R u126 (R u112 Z2388 112) 126),Z3763,(R Z5700 u100 100)⟩,⟨⟨(R u20 Z1193 20),(R (R Z7520 u82 82) u116 116),(R u20 Z1193 20),(R u20 Z1193 20)⟩,(R u20 Z2685 20),(R (R Z4987 u96 96) u117 117),(R (R Z6070 u70 70) u98 98)⟩,⟨⟨Z1495,Z7839,Z1495,Z1495⟩,(R u121 Z3048 121),(R Z5350 u96 96),(R (R Z6370 u82 82) u98 98)⟩⟩,⟨⟨⟨Z635,(R (R Z6980 u70 70) u116 116),Z635,Z635⟩,(R (R Z2161 u46 46) u58 58),Z3522,(R Z5603 u96 96)⟩,⟨⟨(R u20 Z983 20),(R Z7287 u75 75),(R u20 Z983 20),(R u20 Z983 20)⟩,(R u112 (R u104 Z2489 104) 112),Z3825,Z5766⟩,⟨⟨Z1288,Z7593,Z1288,Z1288⟩,Z2848,Z5205,(R Z6142 u74 74)⟩,⟨Z1579,(R u126 Z3204 126),(R (R Z5414 u117 117) u127 127),Z6472⟩⟩,⟨⟨⟨(R (R Z703 u70 70) u74 74),(R (R Z7047 u74 74) u75 75),(R (R Z703 u70 70) u74 74),(R (R Z703 u70 70) u74 74)⟩,(R Z2238 u75 75),Z3610,(R Z5622 u96 96)⟩,⟨⟨Z1077,Z7358,Z1077,Z1077⟩,(R (R Z2608 u82 82) u116 116),Z3881,(R Z5833 u117 117)⟩,⟨⟨Z1358,Z7654,Z1358,Z1358⟩,(R u121 Z2949 121),(R Z5244 u96 96),(R Z6212 u75 75)⟩,⟨Z1729,Z3318,(R Z5435 u96 96),(R Z6572 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u7 Z306 7),(R (R Z6890 u70 70) u74 74),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1888,Z3412,(R Z5507 u127 127)⟩,⟨⟨(R Z779 u12 12),(R Z7112 u74 74),(R Z779 u12 12),(R Z779 u12 12)⟩,Z2295,Z3713,(R (R (R Z5649 u96 96) u117 117) u127 127)⟩,⟨⟨(R u7 Z1149 7),(R Z7486 u116 116),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2669,(R Z4953 u96 96),(R (R Z6036 u70 70) u75 75)⟩,⟨⟨(R u20 Z1412 20),(R Z7766 u116 116),(R u20 Z1412 20),(R u20 Z1412 20)⟩,(R u57 Z3019 57),(R Z5326 u127 127),Z6308⟩⟩,⟨⟨⟨(R Z515 u12 12),(R Z6937 u70 70),(R Z515 u12 12),(R Z515 u12 12)⟩,(R u112 (R u104 Z2070 104) 112),Z3454,(R Z5586 u127 127)⟩,⟨⟨Z943,(R Z7198 u75 75),Z943,Z943⟩,(R u126 Z2394 126),Z3780,(R (R Z5707 u100 100) u127 127)⟩,⟨⟨Z1212,(R (R Z7537 u82 82) u116 116),Z1212,Z1212⟩,(R (R Z2744 u54 54) u61 61),(R Z4996 u100 100),(R (R Z6094 u70 70) u116 116)⟩,⟨Z1499,(R u64 Z3088 64),(R (R Z5362 u100 100) u127 127),Z6404⟩⟩,⟨⟨⟨(R (R Z650 u69 69) u73 73),(R Z6995 u70 70),(R (R Z650 u69 69) u73 73),(R (R Z650 u69 69) u73 73)⟩,(R (R Z2187 u74 74) u98 98),Z3550,(R Z5608 u96 96)⟩,⟨⟨(R u20 (R Z994 u4 4) 20),(R Z7299 u98 98),(R u20 (R Z994 u4 4) 20),(R u20 (R Z994 u4 4) 20)⟩,(R u57 Z2509 57),Z3837,(R Z5782 u127 127)⟩,⟨⟨(R (R Z1313 u30 30) u58 58),Z7599,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R (R Z2876 u103 103) u127 127),(R Z5209 u96 96),(R (R Z6162 u74 74) u116 116)⟩,⟨(R (R Z1603 u96 96) u127 127),(R u126 Z3208 126),Z5422,Z6500⟩⟩,⟨⟨⟨(R u7 Z710 7),(R Z7059 u74 74),(R u7 Z710 7),(R u7 Z710 7)⟩,Z2244,Z3632,(R Z5627 u96 96)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R (R Z7375 u98 98) u116 116),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,Z2613,(R Z4369 u96 96),(R Z5853 u117 117)⟩,⟨⟨Z1369,Z7691,Z1369,Z1369⟩,(R u121 Z2953 121),Z5258,(R (R Z6228 u75 75) u116 116)⟩,⟨Z1777,Z3325,(R Z5440 u96 96),(R Z6596 u116 116)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14652 ok14652)
