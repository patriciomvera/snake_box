import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1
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
private def s38021 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17249067201) (lf 57349) (lf 57349)) (node (lf 2214846491) (lf 1080973869248479239) (lf 2214846491) (lf 2214846491)) (node (lf 9076653869361651925142) (lf 1035927976699150390) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6376087635) (lf 7674512144379207122956) (lf 6376087635) (lf 6376087635))) (node (node (lf 9740205138888510980100) (lf 3227943) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 55528894275619) (lf 9371720692151699734552) (lf 55528894275619) (lf 55528894275619)) (node (lf 17114325175) (lf 1144024264971223112) (lf 17114325175) (lf 17114325175)) (node (lf 15369543845) (lf 7305703368091958116372) (lf 15369543845) (lf 15369543845))) (node (node (lf 5436088337) (lf 3342673) (lf 5436088337) (lf 5436088337)) (node (lf 11745468587) (lf 1026906483658948636) (lf 11745468587) (lf 11745468587)) (node (lf 98530627489893313900199942) (lf 125358956118106) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175177963) (lf 828759099197227040) (lf 16175177963) (lf 16175177963))) (node (node (lf 819742003801809030) (lf 1105931) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 11216124835161333678096) (lf 9371972904725949218860) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5436465227) (lf 6124994647185017716744) (lf 5436465227) (lf 5436465227)) (node (lf 974899) (lf 936857586492899398) (lf 974899) (lf 974899)))) (node (node (node (lf 1335429) (lf 3514795) (lf 1335429) (lf 1335429)) (node (lf 14966579355) (lf 14630838362) (lf 14966579355) (lf 14966579355)) (node (lf 16711622837) (lf 9371981917422762115126) (lf 16711622837) (lf 16711622837)) (node (lf 745501) (lf 828750301761896460) (lf 745501) (lf 745501))) (node (node (lf 1663115) (lf 3260721) (lf 1663115) (lf 1663115)) (node (lf 15369281669) (lf 119856968712216) (lf 15369281669) (lf 15369281669)) (node (lf 141300197744817) (lf 8486529204579442917448) (lf 141300197744817) (lf 141300197744817)) (node (lf 16577781959) (lf 6125039690877872898070) (lf 16577781959) (lf 16577781959))) (node (node (lf 3422724115) (lf 3506533) (lf 3422724115) (lf 3422724115)) (node (lf 1351106279510458380) (lf 8486529180390187106332) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1477220814650114056) (lf 139653278580836) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 69826438324327) (lf 8191147092427720228900) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10805780631) (lf 1026906483658555403) (lf 10805780631) (lf 10805780631)) (node (lf 8855301943827497320592) (lf 109963242962996) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16040714443) (lf 7305631303900850290696) (lf 16040714443) (lf 16040714443)) (lf 8121147447))) (node (node (node (lf 2483101701) (lf 3211535) (lf 2483101701) (lf 2483101701)) (node (lf 10625612834976674545680) (lf 15704342535) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 104465551409306) (lf 1035933474257207360) (lf 104465551409306) (lf 104465551409306)) (node (lf 1144036915530023070) (lf 8781442889593360089100) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 385041) (lf 3350935) (lf 385041) (lf 385041)) (node (lf 12282290339) (lf 774704902915325980) (lf 12282290339) (lf 12282290339)) (node (lf 5033746499) (lf 14630469708) (lf 5033746499) (lf 5033746499)) (node (lf 2040039) (lf 6494019608349008805910) (lf 2040039) (lf 2040039))) (node (node (lf 29139004497941) (lf 3408241) (lf 29139004497941) (lf 29139004497941)) (node (lf 8707709976289488437388) (lf 8043600165833586163756) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1712329) (lf 9150666049822886068324) (lf 1712329) (lf 1712329)) (node (lf 140203773485287) (lf 909828290939273254) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 10671595675) (lf 12080701492) (lf 10671595675) (lf 10671595675)) (node (lf 1482805) (lf 125356405981236) (lf 1482805) (lf 1482805)) (node (lf 114912791167120) (lf 7674638242969750470664) (lf 114912791167120) (lf 114912791167120)) (lf 25233924214))) (node (node (node (lf 13221666949) (lf 3162395) (lf 13221666949) (lf 13221666949)) (node (lf 3422855203) (lf 1053968765970890854) (lf 3422855203) (lf 3422855203)) (node (lf 69823350956063) (lf 136352327729216) (lf 69823350956063) (lf 69823350956063)) (node (lf 15504007363) (lf 8191291194421656813580) (lf 15504007363) (lf 15504007363))) (node (node (lf 1302663) (lf 3293511) (lf 1302663) (lf 1302663)) (node (lf 12416589989) (lf 864776895462899740) (lf 12416589989) (lf 12416589989)) (node (lf 11953832472922519257092) (lf 1144040757645852748) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1630361895557480490) (lf 7305631313796454940698) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 6641530511650192507012) (lf 3506553) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11745452199) (lf 11543347244) (lf 11745452199) (lf 11745452199)) (node (lf 1053955576127045770) (lf 7231754255613330292744) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 202317723713584) (lf 999900284157935664) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 2214830093) (lf 105558217064459) (lf 2214830093) (lf 2214830093)) (node (lf 34638307581975) (lf 8855301946572114755638) (lf 34638307581975) (lf 34638307581975)) (node (lf 1613973) (lf 8191246156226359771144) (lf 1613973) (lf 1613973)) (lf 141304358953199)))) (node (node (node (node (lf 548869) (lf 1157564758855909568) (lf 548869) (lf 548869)) (node (lf 2080595991) (lf 622599) (lf 2080595991) (lf 2080595991)) (node (lf 106115288719541) (lf 8412697182392592056374) (lf 106115288719541) (lf 106115288719541)) (node (lf 52232909840411) (lf 6051207673089068548108) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 110511187435657) (lf 3162411) (lf 110511187435657) (lf 110511187435657)) (node (lf 10773348923200854310916) (lf 8486322012608304431128) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 140200551833759) (lf 119860189937736) (lf 140200551833759) (lf 140200551833759)) (node (lf 61029808365639) (lf 891813891221798932) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 11879456909) (lf 3391835) (lf 11879456909) (lf 11879456909)) (node (lf 15772000427) (lf 10469687324) (lf 15772000427) (lf 15772000427)) (node (lf 927851487757353094) (lf 136354072559706) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16175177901) (lf 891813892027105312) (lf 16175177901) (lf 16175177901))) (node (node (lf 13745439023113) (lf 10201653272) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953460911) (lf 9372062976718496792620) (lf 12953460911) (lf 12953460911)) (node (lf 5302214727) (lf 7231799291609604079624) (lf 5302214727) (lf 5302214727)) (node (lf 1666396739890462770) (lf 999913478834339920) (lf 1666396739890462770) (lf 1666396739890462770)))) (node (node (node (lf 1335431) (lf 3211529) (lf 1335431) (lf 1335431)) (node (lf 1318945) (lf 1026940568519524363) (lf 1318945) (lf 1318945)) (node (lf 16711622809) (lf 900825483691229248) (lf 16711622809) (lf 16711622809)) (node (lf 69825364451415) (lf 828752500785184780) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 81000833945388945089052676) (lf 3424565) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 125906229436549) (lf 131951596797976) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115288670369) (lf 8634112164368642523208) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407143526567) (lf 8781370837496880168982) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 10134659219) (lf 3424615) (lf 10134659219) (lf 10134659219)) (node (lf 95119232770189) (lf 8634112140179386712092) (lf 95119232770189) (lf 95119232770189)) (node (lf 13490512069) (lf 139653412798566) (lf 13490512069) (lf 13490512069)) (node (lf 110621361578709332567834670) (lf 936849888569327652) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 10805780629) (lf 94563771711499) (lf 10805780629) (lf 10805780629)) (node (lf 3557187603) (lf 9371846808334429126708) (lf 3557187603) (lf 3557187603)) (node (lf 8781650092566125297862) (lf 828752500516749320) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 7986798679))) (node (node (node (lf 4630618117) (lf 3326223) (lf 4630618117) (lf 4630618117)) (node (lf 106113677893785) (lf 16107233392) (lf 106113677893785) (lf 106113677893785)) (node (lf 1548445) (lf 12885606464) (lf 1548445) (lf 1548445)) (node (lf 6913040483) (lf 936849886958714892) (lf 6913040483) (lf 6913040483))) (node (node (lf 385055) (lf 3473729) (lf 385055) (lf 385055)) (node (lf 15503646887) (lf 8486276978811053899804) (lf 15503646887) (lf 15503646887)) (node (lf 14161584323) (lf 1080983764853276748) (lf 14161584323) (lf 14161584323)) (node (lf 2040037) (lf 7674638250666331865110) (lf 2040037) (lf 2040037))) (node (node (lf 10268876947) (lf 3359091) (lf 10268876947) (lf 10268876947)) (node (lf 4228259887) (lf 8043645201829859950636) (lf 4228259887) (lf 4228259887)) (node (lf 1663051) (lf 9150639029324633423974) (lf 1663051) (lf 1663051)) (node (lf 140203773485231) (lf 7305793449980110340134) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14698127515) (lf 864791188308672523) (lf 14698127515) (lf 14698127515)) (node (lf 1387137825643986964) (lf 136351522422836) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 131955422724240) (lf 891813890416492552) (lf 131955422724240) (lf 131955422724240)) (lf 2040055))) (node (node (node (lf 188423) (lf 3326235) (lf 188423) (lf 188423)) (node (lf 6644097059) (lf 1144050653250650123) (lf 6644097059) (lf 6644097059)) (node (lf 11732696719620923834398) (lf 8634112159970596012096) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 8634112179769926238370) (lf 7305586274501646270484) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1695903) (lf 3490121) (lf 1695903) (lf 1695903)) (node (lf 1515685) (lf 8486367050803601473564) (lf 1515685) (lf 1515685)) (node (lf 15369576645) (lf 14630469718) (lf 15369576645) (lf 15369576645)) (node (lf 131407546245291) (lf 891813891624452122) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 30238650343447) (lf 3416479) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040452263) (lf 1035922479141011500) (lf 16040452263) (lf 16040452263)) (node (lf 44535388921925) (lf 5534689829625983565832) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175194349) (lf 7674737344151785357360) (lf 16175194349) (lf 16175194349))) (node (node (lf 88521223397517) (lf 12885426187) (lf 88521223397517) (lf 88521223397517)) (node (lf 11437512780695877238806) (lf 8633977046484216512566) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 47834326425623) (lf 5534689831825006821388) (lf 47834326425623) (lf 47834326425623)) (lf 141304358756543)))) (node (node (node (node (lf 548875) (lf 3227907) (lf 548875) (lf 548875)) (node (lf 6375596055) (lf 125351037075467) (lf 6375596055) (lf 6375596055)) (node (lf 136902151184567) (lf 131953610063926) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610245066907) (lf 7305586270103599759372) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 1138699) (lf 3309867) (lf 1138699) (lf 1138699)) (node (lf 99517413499043) (lf 105563317338136) (lf 99517413499043) (lf 99517413499043)) (node (lf 175926223028272) (lf 8855419050058031251528) (lf 175926223028272) (lf 175926223028272)) (node (lf 13208400242012121219142) (lf 7305793440084505690132) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 14026940553) (lf 3277151) (lf 14026940553) (lf 14026940553)) (node (lf 8633859947400709554314) (lf 8412697168098940895260) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1035941177349128326) (lf 8855464095949909688410) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129856929895) (lf 7305766425083811184672) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1261021641035644936) (lf 1035911486239457304) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 11879686289) (lf 100067638165556) (lf 11879686289) (lf 11879686289)) (node (lf 7449731143) (lf 8781325793804024987656) (lf 7449731143) (lf 7449731143)) (node (lf 1859795) (lf 7674737351848366751806) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1597579) (lf 3326217) (lf 1597579) (lf 1597579)) (node (lf 35736342732825) (lf 1080983764853276683) (lf 35736342732825) (lf 35736342732825)) (node (lf 12819259563) (lf 8412616123096857378880) (lf 12819259563) (lf 12819259563)) (node (lf 12913148743045081579550) (lf 7305658327697637818380) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 95118293082253) (lf 3359031) (lf 95118293082253) (lf 95118293082253)) (node (lf 56628540137507) (lf 9150611964845915668504) (lf 56628540137507) (lf 56628540137507)) (node (lf 9445602264933595545776) (lf 9371999941716876279880) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 131407143297191) (lf 7674584207470803320854) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10403111059) (lf 3441003) (lf 10403111059) (lf 10403111059)) (node (lf 97318390243469) (lf 9371999917527620468764) (lf 97318390243469) (lf 97318390243469)) (node (lf 1646791) (lf 136355548954736) (lf 1646791) (lf 1646791)) (node (lf 132507192090855) (lf 828755801064947750) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 12416458905) (lf 11543830572) (lf 12416458905) (lf 12416458905)) (node (lf 1482931) (lf 1080962874132234292) (lf 1482931) (lf 1482931)) (node (lf 62127843418185) (lf 7674593206973476683784) (lf 62127843418185) (lf 62127843418185)) (lf 16712130791))) (node (node (node (lf 9463472261) (lf 3293461) (lf 9463472261) (lf 9463472261)) (node (lf 725166411895472272) (lf 16643981323) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 12685058221) (lf 119859653066816) (lf 12685058221) (lf 12685058221)) (node (lf 7181492323) (lf 7453340366678639755276) (lf 7181492323) (lf 7181492323))) (node (node (lf 1187979) (lf 3178821) (lf 1187979) (lf 1187979)) (node (lf 11879637157) (lf 810733699934355484) (lf 11879637157) (lf 11879637157)) (node (lf 15235342531) (lf 16107044940) (lf 15235342531) (lf 15235342531)) (node (lf 2040009) (lf 936849887629803542) (lf 2040009) (lf 2040009))) (node (node (lf 99516339658901) (lf 3506547) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449468971) (lf 8043681230626878980140) (lf 7449468971) (lf 7449468971)) (node (lf 99740291179273090748661770) (lf 9372063010803357253738) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9372026984762366017710) (lf 7305703380186586021930) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 8043492070650799079562) (lf 100061329932299) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 846777897163571364) (lf 9372062981116543303732) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 5839151123) (lf 1071957875511640072) (lf 5839151123) (lf 5839151123)) (lf 2105533))) (node (node (node (lf 1237127) (lf 3244321) (lf 1237127) (lf 1237127)) (node (lf 11476983971) (lf 6715389545532692463640) (lf 11476983971) (lf 11476983971)) (node (lf 12953575599) (lf 9150666030031676768320) (lf 12953575599) (lf 12953575599)) (node (lf 195719848542244) (lf 7674566191972782178324) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 1140957193) (lf 3260747) (lf 1140957193) (lf 1140957193)) (node (lf 1450121) (lf 8043681221830785957916) (lf 1450121) (lf 1450121)) (node (lf 1630279) (lf 15435874390) (lf 1630279) (lf 1630279)) (node (lf 131407411962027) (lf 828752502127362080) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 84022336846697872777953286) (lf 3441023) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 62125695688749) (lf 8855419034664868462636) (lf 62125695688749) (lf 62125695688749)) (node (lf 42336231399437) (lf 7010429355525432049672) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194289) (lf 999903583229689918) (lf 16175194289) (lf 16175194289))) (node (node (lf 103914654638229) (lf 1116998268757737479) (lf 103914654638229) (lf 103914654638229)) (node (lf 105015642841255) (lf 1026920777310109750) (lf 105015642841255) (lf 105015642841255)) (node (lf 12618104422856248672326) (lf 6124985642184786214924) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 140203773386943)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326211) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12819112095) (lf 704523) (lf 12819112095) (lf 12819112095)) (node (lf 12953526453) (lf 8634103147273783115830) (lf 12953526453) (lf 12953526453)) (node (lf 122060489179290) (lf 7231817308207136849932) (lf 122060489179290) (lf 122060489179290))) (node (node (lf 614411) (lf 3457325) (lf 614411) (lf 614411)) (node (lf 11611185285) (lf 10201169944) (lf 11611185285) (lf 11611185285)) (node (lf 106115691421881) (lf 128656283091016) (lf 106115691421881) (lf 106115691421881)) (node (lf 15504007335) (lf 8191291198819703324692) (lf 15504007335) (lf 15504007335))) (node (node (lf 7674638256168252833928) (lf 3375461) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 24741897609229) (lf 128653330300956) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535120453641) (lf 126459138850916) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129856897103) (lf 8191246169420499304480) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 84122774184073) (lf 10469212167) (lf 84122774184073) (lf 84122774184073)) (node (lf 132503030833297) (lf 864790089602433076) (lf 132503030833297) (lf 132503030833297)) (node (lf 14966989007) (lf 7674539163777948139528) (lf 14966989007) (lf 14966989007)) (lf 2023543))) (node (node (node (lf 7158066364012550996100) (lf 3260685) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10625473221738958618640) (lf 15301640203) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 104466222563498) (lf 105558888251456) (lf 104466222563498) (lf 104466222563498)) (node (lf 140202699612319) (lf 7305676342096147333132) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 774698310208405636) (lf 3522871) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 10847144912192639614982) (lf 9150638986443679940632) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 9445602263833815416992) (lf 126450683002956) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 16711999717) (lf 7231871356900223533078) (lf 16711999717) (lf 16711999717))) (node (node (lf 14161240211) (lf 3285391) (lf 14161240211) (lf 14161240211)) (node (lf 8707709976289488486564) (lf 810742496027377708) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912455598217) (lf 9150621013826612281444) (lf 114912455598217) (lf 114912455598217)) (node (lf 140203907735783) (lf 8191147093527231856678) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10404098780955983101962) (lf 1053936877918584843) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12282388643) (lf 119858847760436) (lf 12282388643) (lf 12282388643)) (node (lf 101553901283135817486237712) (lf 7674611221371986198536) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 16577781943))) (node (node (node (lf 10000375941) (lf 3277079) (lf 10000375941) (lf 10000375941)) (node (lf 864779649611399312) (lf 1035953267949748324) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 35738356211759) (lf 8855419045659984740416) (lf 35738356211759) (lf 35738356211759)) (node (lf 15772459235) (lf 7453376395475658784780) (lf 15772459235) (lf 15772459235))) (node (node (lf 1695889) (lf 3162439) (lf 1695889) (lf 1695889)) (node (lf 1450151) (lf 100066027552796) (lf 1450151) (lf 1450151)) (node (lf 1613893) (lf 1053967664244621388) (lf 1613893) (lf 1613893)) (node (lf 61030076604459) (lf 7674728322658879438870) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 99516339626117) (lf 3408249) (lf 99516339626117) (lf 99516339626117)) (node (lf 11879702699) (lf 9150485875051465343020) (lf 11879702699) (lf 11879702699)) (node (lf 129206509461699) (lf 6051162634893771505672) (lf 129206509461699) (lf 129206509461699)) (node (lf 9372022478413690945710) (lf 855785096081817648) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 2214830107) (lf 1026920777309929483) (lf 2214830107) (lf 2214830107)) (node (lf 1499191) (lf 105565330604086) (lf 1499191) (lf 1499191)) (node (lf 14698569923) (lf 7305793433487435923464) (lf 14698569923) (lf 14698569923)) (lf 69826438225983))) (node (node (node (lf 40133852209157) (lf 3195173) (lf 40133852209157) (lf 40133852209157)) (node (lf 15235113123) (lf 94568200896536) (lf 15235113123) (lf 15235113123)) (node (lf 140200686117039) (lf 1026930672914759752) (lf 140200686117039) (lf 140200686117039)) (node (lf 15369789637) (lf 828753600833699860) (lf 15369789637) (lf 15369789637))) (node (node (lf 2214731785) (lf 3178833) (lf 2214731785) (lf 2214731785)) (node (lf 58826892337187) (lf 8855337961075482624028) (lf 58826892337187) (lf 58826892337187)) (node (lf 56630151028807) (lf 17046683734) (lf 56630151028807) (lf 56630151028807)) (node (lf 1071986469458690218) (lf 7453232291282698944544) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 100615985504407) (lf 100064618266635) (lf 100615985504407) (lf 100615985504407)) (node (lf 62125695672337) (lf 131952938975276) (lf 62125695672337) (lf 62125695672337)) (node (lf 5436448781) (lf 8191020976244990836744) (lf 5436448781) (lf 5436448781)) (node (lf 17248952529) (lf 936856486981271620) (lf 17248952529) (lf 17248952529))) (node (node (lf 846764701413228684) (lf 13422362631) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 135802505322647) (lf 1116992771199696950) (lf 135802505322647) (lf 135802505322647)) (node (lf 1646745) (lf 7010429357724455305228) (lf 1646745) (lf 1646745)) (lf 1153061708313116862))))) (node (node (node (node (node (lf 90117) (lf 17249018097) (lf 90117) (lf 90117)) (node (lf 2214846487) (lf 1080973869248479243) (lf 2214846487) (lf 2214846487)) (node (lf 9076626847213796245654) (lf 1116992771199778870) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6376087627) (lf 8191020978444014092300) (lf 6376087627) (lf 6376087627))) (node (node (lf 9740205143286557491204) (lf 3260711) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 55528894341157) (lf 98966247473176) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325167) (lf 13422477384) (lf 17114325167) (lf 17114325167)) (node (lf 130307497435301) (lf 7674638249566820237332) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 5436219409) (lf 3359063) (lf 5436219409) (lf 5436219409)) (node (lf 129204361732267) (lf 1053928081825824796) (lf 129204361732267) (lf 129204361732267)) (node (lf 98531217785703672605851654) (lf 126458467762266) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906726117) (lf 7305703374689027883040) (lf 15906726117) (lf 15906726117))) (node (node (lf 819742003734659206) (lf 900803497418096664) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11879702701) (lf 8634112148975479734316) (lf 11879702701) (lf 11879702701)) (node (lf 5436465223) (lf 6493929528659879837704) (lf 5436465223) (lf 5436465223)) (node (lf 811091) (lf 999907981276201030) (lf 811091) (lf 811091)))) (node (node (node (lf 1597573) (lf 3547567) (lf 1597573) (lf 1597573)) (node (lf 12819095703) (lf 14630469643) (lf 12819095703) (lf 12819095703)) (node (lf 136901614280857) (lf 9150639002936354357302) (lf 136901614280857) (lf 136901614280857)) (node (lf 630813) (lf 7305631306099873546252) (lf 630813) (lf 630813))) (node (node (lf 1155085) (lf 3309873) (lf 1155085) (lf 1155085)) (node (lf 99517413499013) (lf 125354526933016) (lf 99517413499013) (lf 99517413499013)) (node (lf 141300197744801) (lf 8634103157169387765832) (lf 141300197744801) (lf 141300197744801)) (node (lf 16577781927) (lf 828750302432985110) (lf 16577781927) (lf 16577781927))) (node (node (lf 5570207763) (lf 3539301) (lf 5570207763) (lf 5570207763)) (node (lf 1351104630041640972) (lf 8634103132980131954716) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1477224663142137864) (lf 128658296356966) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 61030076833871) (lf 855785095276511268) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 10268893321) (lf 810742494416699403) (lf 10268893321) (lf 10268893321)) (node (lf 1466419) (lf 8486403092794760036404) (lf 1466419) (lf 1466419)) (node (lf 14966972615) (lf 7674566185375712411656) (lf 14966972615) (lf 14966972615)) (lf 8523800679))) (node (node (node (lf 4630585349) (lf 3244303) (lf 4630585349) (lf 4630585349)) (node (lf 88521357631641) (lf 15704580202) (lf 88521357631641) (lf 88521357631641)) (node (lf 1581245) (lf 1080969471202000960) (lf 1581245) (lf 1581245)) (node (lf 139652943691934) (lf 882806691430170636) (lf 139652943691934) (lf 139652943691934))) (node (node (lf 647185) (lf 3375425) (lf 647185) (lf 647185)) (node (lf 15503515811) (lf 774704903586414620) (lf 15503515811) (lf 15503515811)) (node (lf 97322144410151951708749891) (lf 1026940568519524428) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1892553) (lf 828759098526138390) (lf 1892553) (lf 1892553))) (node (node (lf 83417800140907063963435012) (lf 3441009) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1433647) (lf 100067101294636) (lf 1433647) (lf 1433647)) (node (lf 14027399305) (lf 9372026978707803340900) (lf 14027399305) (lf 14027399305)) (node (lf 131407411994831) (lf 936849888703545382) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 120407194837147) (lf 12080021515) (lf 120407194837147) (lf 120407194837147)) (node (lf 1387137825643986964) (lf 126455917625396) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1080978823360086160) (lf 8191147077034557440008) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 25233924214))) (node (node (node (lf 13221798021) (lf 3195163) (lf 13221798021) (lf 13221798021)) (node (lf 6644080675) (lf 1080992560946429963) (lf 6644080675) (lf 6644080675)) (node (lf 69823216672815) (lf 139650862661696) (lf 69823216672815) (lf 69823216672815)) (node (lf 15504007331) (lf 8781587004781436207116) (lf 15504007331) (lf 15504007331))) (node (node (lf 1433735) (lf 3342663) (lf 1433735) (lf 1433735)) (node (lf 11879620745) (lf 864776896133988380) (lf 11879620745) (lf 11879620745)) (node (lf 97926681079912863791333380) (lf 1080992560946430028) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13355938164155175485482) (lf 828753601236353050) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1237015) (lf 3539321) (lf 1237015) (lf 1237015)) (node (lf 12819226795) (lf 1116987273641558060) (lf 12819226795) (lf 12819226795)) (node (lf 1053962173398212746) (lf 7305541231908302716936) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1657386792661942320) (lf 7305766433879904206896) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1946329101) (lf 981890277923356683) (lf 1946329101) (lf 1946329101)) (node (lf 65424633159703) (lf 9150449851752004452406) (lf 65424633159703) (lf 65424633159703)) (node (lf 14094467220) (lf 7674755336560062316552) (lf 14094467220) (lf 14094467220)) (lf 141304358953151)))) (node (node (node (node (lf 548871) (lf 3162371) (lf 548871) (lf 548871)) (node (lf 4228112411) (lf 1105996) (lf 4228112411) (lf 4228112411)) (node (lf 12416639157) (lf 125356540198966) (lf 12416639157) (lf 12416639157)) (node (lf 50033349713947) (lf 6272568601973985820684) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 13490069641) (lf 3195179) (lf 13490069641) (lf 13490069641)) (node (lf 11611185315) (lf 8855256894083166552088) (lf 11611185315) (lf 11611185315)) (node (lf 9371810785588483047582) (lf 8412697192288196706376) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 61029808365607) (lf 936849887495585812) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 14026940557) (lf 3342685) (lf 14026940557) (lf 14026940557)) (node (lf 11745452195) (lf 1035913683047989276) (lf 11745452195) (lf 11745452195)) (node (lf 8486430125394151096454) (lf 139652607492186) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906676909) (lf 936849888300892192) (lf 15906676909) (lf 15906676909))) (node (node (lf 18143619768329) (lf 10200743947) (lf 18143619768329) (lf 18143619768329)) (node (lf 16174686383) (lf 7379517383576880857140) (lf 16174686383) (lf 16174686383)) (node (lf 6375989323) (lf 7305586267904576503816) (lf 6375989323) (lf 6375989323)) (node (lf 2023651) (lf 1071971072872398928) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1597575) (lf 3227913) (lf 1597575) (lf 1597575)) (node (lf 18144022470681) (lf 1026940571136852058) (lf 18144022470681) (lf 18144022470681)) (node (lf 9150449853405433594008) (lf 900825484362317888) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 69825364451359) (lf 7674584201973245181964) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 81000834017446539126980612) (lf 3473717) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8412526040113556504708) (lf 136349643374616) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197695649) (lf 8855473093253559795784) (lf 141300197695649) (lf 141300197695649)) (node (lf 127008828350631) (lf 6272631657866327261206) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10403094675) (lf 3457383) (lf 10403094675) (lf 10403094675)) (node (lf 130303739125925) (lf 9150620974244193681436) (lf 130303739125925) (lf 130303739125925)) (node (lf 110514274869385) (lf 131957099724906) (lf 110514274869385) (lf 110514274869385)) (node (lf 110620845065368920025317422) (lf 999900283352629284) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10268876937) (lf 981879282806915079) (lf 10268876937) (lf 10268876937)) (node (lf 3691405347) (lf 981883680853688372) (lf 3691405347) (lf 3691405347)) (node (lf 1712209) (lf 828753600028393480) (lf 1712209) (lf 1712209)) (lf 7986798647))) (node (node (node (lf 2483200005) (lf 3178773) (lf 2483200005) (lf 2483200005)) (node (lf 106113677893777) (lf 16107044875) (lf 106113677893777) (lf 106113677893777)) (node (lf 12953559221) (lf 1035933474257289280) (lf 12953559221) (lf 12953559221)) (node (lf 7181475939) (lf 999900281742016524) (lf 7181475939) (lf 7181475939))) (node (node (lf 647199) (lf 3522881) (lf 647199) (lf 647199)) (node (lf 127005875298467) (lf 9150359765465805717532) (lf 127005875298467) (lf 127005875298467)) (node (lf 15235326147) (lf 15301640268) (lf 15235326147) (lf 15235326147)) (node (lf 1876169) (lf 855785094336987158) (lf 1876169) (lf 1876169))) (node (node (lf 10537312403) (lf 3391859) (lf 10537312403) (lf 10537312403)) (node (lf 7449485359) (lf 105564659515436) (lf 7449485359) (lf 7449485359)) (node (lf 58829979623499) (lf 9150666050922397696102) (lf 58829979623499) (lf 58829979623499)) (node (lf 140203773452495) (lf 7674728331454972461094) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10671579283) (lf 900819985864507399) (lf 10671579283) (lf 10671579283)) (node (lf 169328347742228) (lf 139650057355316) (lf 169328347742228) (lf 169328347742228)) (node (lf 1728595) (lf 909828288926007304) (lf 1728595) (lf 1728595)) (lf 2105593))) (node (node (node (lf 319495) (lf 3391773) (lf 319495) (lf 319495)) (node (lf 11476967587) (lf 7379400274593406222360) (lf 11476967587) (lf 11476967587)) (node (lf 96114251527134608588390430) (lf 9150620994035402981440) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1876069) (lf 7674521155976508391444) (lf 1876069) (lf 1876069))) (node (node (lf 1695919) (lf 3162443) (lf 1695919) (lf 1695919)) (node (lf 1351817) (lf 9150449837458353291292) (lf 1351817) (lf 1351817)) (node (lf 13490495621) (lf 1053962166686400598) (lf 13490495621) (lf 13490495621)) (node (lf 130307900334283) (lf 909828290133966874) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 47830836387863) (lf 3359103) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040583343) (lf 119858310889516) (lf 16040583343) (lf 16040583343)) (node (lf 5436448843) (lf 5903624711100845686792) (lf 5436448843) (lf 5436448843)) (node (lf 132507192107185) (lf 882809992917844030) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 86322065875085) (lf 1026926274868150283) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015777091751) (lf 8855337975369133785142) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232641372183) (lf 5682263784414951669772) (lf 52232641372183) (lf 52232641372183)) (lf 140204310388959)))) (node (node (node (node (lf 286739) (lf 3260675) (lf 286739) (lf 286739)) (node (lf 6375858207) (lf 131948912148491) (lf 6375858207) (lf 6375858207)) (node (lf 12416639129) (lf 136351656640566) (lf 12416639129) (lf 12416639129)) (node (lf 122610245001371) (lf 7453160222693544607756) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 106507) (lf 3375405) (lf 106507) (lf 106507)) (node (lf 125905692565667) (lf 900803493458673688) (lf 125905692565667) (lf 125905692565667)) (node (lf 175926223028256) (lf 9150566955237920948296) (lf 175926223028256) (lf 175926223028256)) (node (lf 13208400242012121219110) (lf 7674728321559367811092) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 11879587985) (lf 3318163) (lf 11879587985) (lf 11879587985)) (node (lf 1417261) (lf 8855419025868775440412) (lf 1417261) (lf 1417261)) (node (lf 1646665) (lf 8634112174264247173210) (lf 1646665) (lf 1646665)) (node (lf 69826572574827) (lf 7305793446681575456800) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1261025489527685128) (lf 864776894657298439) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 16174686381) (lf 8412535051706494795828) (lf 16174686381) (lf 16174686381)) (node (lf 7449862223) (lf 828747002958528520) (lf 7449862223) (lf 7449862223)) (node (lf 1859763) (lf 8781587036667273412678) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1335443) (lf 3178765) (lf 1335443) (lf 1335443)) (node (lf 35736342732817) (lf 1080983766665396314) (lf 35736342732817) (lf 35736342732817)) (node (lf 12819259547) (lf 8486403099391829803072) (lf 12819259547) (lf 12819259547)) (node (lf 12913288357382577569822) (lf 7453232280287582666764) (lf 12913288357382577569822) (lf 12913288357382577569822))) (node (node (lf 95118293049477) (lf 3408183) (lf 95118293049477) (lf 95118293049477)) (node (lf 56628540203047) (lf 8634112137980363456536) (lf 56628540203047) (lf 56628540203047)) (node (lf 9445602264933595545760) (lf 9372026963314640552008) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 135805189808295) (lf 6494001593950499291158) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 12013723795) (lf 3457387) (lf 12013723795) (lf 12013723795)) (node (lf 130304007577741) (lf 9150666010240467468316) (lf 130304007577741) (lf 130304007577741)) (node (lf 13490512009) (lf 139654083887216) (lf 13490512009) (lf 13490512009)) (node (lf 140203907735787) (lf 828759099599880230) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12416393353) (lf 11543085067) (lf 12416393353) (lf 12416393353)) (node (lf 12148170915) (lf 1144013269854945332) (lf 12148170915) (lf 12148170915)) (node (lf 62127843418129) (lf 6494019600652427411464) (lf 62127843418129) (lf 62127843418129)) (lf 16712130743))) (node (node (node (lf 10000343173) (lf 3162391) (lf 10000343173) (lf 10000343173)) (node (lf 864779649745649816) (lf 17046757502) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12685058205) (lf 8412697187890150195264) (lf 12685058205) (lf 12685058205)) (node (lf 6913024067) (lf 7674701295563557027852) (lf 6913024067) (lf 6913024067))) (node (node (lf 1187975) (lf 3195205) (lf 1187975) (lf 1187975)) (node (lf 12416508069) (lf 98966515908636) (lf 12416508069) (lf 12416508069)) (node (lf 14161633475) (lf 16643981388) (lf 14161633475) (lf 14161633475)) (node (lf 1117024664420122824) (lf 999900282413105174) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 10537345173) (lf 3539315) (lf 10537345173) (lf 10537345173)) (node (lf 4228243495) (lf 109962706092076) (lf 4228243495) (lf 4228243495)) (node (lf 99740291233317385855918090) (lf 9372063014101892137072) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8855513644349823500462) (lf 882806693443436586) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1286173) (lf 12214255623) (lf 1286173) (lf 1286173)) (node (lf 846777897163571348) (lf 7379562420672666271798) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1794259) (lf 7231979435594699227144) (lf 1794259) (lf 1794259)) (lf 1941693))) (node (node (node (lf 1368199) (lf 3277089) (lf 1368199) (lf 1368199)) (node (lf 12013854883) (lf 7379472332187444281368) (lf 12013854883) (lf 12013854883)) (node (lf 12953575583) (lf 9372062987713613070400) (lf 12953575583) (lf 12953575583)) (node (lf 1603336999258325028) (lf 828752501322055700) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 2214731789) (lf 3293515) (lf 2214731789) (lf 2214731789)) (node (lf 1515657) (lf 109961632350236) (lf 1515657) (lf 1515657)) (node (lf 47833655337027) (lf 15704342614) (lf 47833655337027) (lf 47833655337027)) (node (lf 131407411765419) (lf 7674584212968361459744) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 84023517438318590189256710) (lf 3473791) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 62126769446959) (lf 125355869110316) (lf 62126769446959) (lf 62126769446959)) (node (lf 5167996941) (lf 7231790284410349322248) (lf 5167996941) (lf 5167996941)) (node (lf 141303419363537) (lf 1071961177267748926) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 103914654638221) (lf 1116998268757737483) (lf 103914654638221) (lf 103914654638221)) (node (lf 105015642841239) (lf 1035927976699068470) (lf 105015642841239) (lf 105015642841239)) (node (lf 12618104422856248672278) (lf 6272559594774731063308) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 1153061708850118878)))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 1106053) (lf 1106053)) (node (lf 14966595743) (lf 125353654517846) (lf 14966595743) (lf 14966595743)) (node (lf 106115288703129) (lf 9150611981338590085174) (lf 106115288703129) (lf 106115288703129)) (node (lf 120410617757850) (lf 7305604284502109274124) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 1155211) (lf 3178801) (lf 1155211) (lf 1155211)) (node (lf 15369347237) (lf 1026904284635693080) (lf 15369347237) (lf 15369347237)) (node (lf 106115691389105) (lf 131954818023496) (lf 106115691389105) (lf 106115691389105)) (node (lf 16577847527) (lf 8781587009179482718228) (lf 16577847527) (lf 16577847527))) (node (node (lf 1204243) (lf 3391845) (lf 1204243) (lf 1204243)) (node (lf 26941055082509) (lf 131951865233436) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535120437257) (lf 128658162139236) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856897071) (lf 828753601907441700) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10268893333) (lf 10470088732) (lf 10268893333) (lf 10268893333)) (node (lf 12953460881) (lf 8043645206227906461748) (lf 12953460881) (lf 12953460881)) (node (lf 16040730831) (lf 6125039683181291503624) (lf 16040730831) (lf 16040730831)) (lf 8523817079))) (node (node (node (lf 1089541) (lf 3293453) (lf 1089541) (lf 1089541)) (node (lf 10625612834976808796184) (lf 15301959780) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 104466222563482) (lf 981890277923455040) (lf 104466222563482) (lf 104466222563482)) (node (lf 139652943790286) (lf 7453250294686092181516) (lf 139652943790286) (lf 139652943790286))) (node (node (lf 774704907479523466) (lf 3244351) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 10847144912193109417990) (lf 9150666008041444212760) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1597507) (lf 131948912230476) (lf 1597507) (lf 1597507)) (node (lf 15504023753) (lf 7305658333195195957270) (lf 15504023753) (lf 15504023753))) (node (node (lf 7748434236364146507923) (lf 3309935) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8707655931444491223180) (lf 8043591158634331406380) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1646789) (lf 9371981942711529554020) (lf 1646789) (lf 1646789)) (node (lf 132507192058031) (lf 855785095410728998) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 85232590831888008332066826) (lf 864790088797028363) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12282388627) (lf 8412697181293080428596) (lf 12282388627) (lf 12282388627)) (node (lf 12396716465226540220432) (lf 828759097586614280) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 1144050661371723958))) (node (node (node (lf 11074117765) (lf 3293463) (lf 11074117765) (lf 11074117765)) (node (lf 1335331) (lf 1053967664244621323) (lf 1335331) (lf 1335331)) (node (lf 35738356211743) (lf 125357211287616) (lf 35738356211743) (lf 35738356211743)) (node (lf 15369789635) (lf 7674737324360576057356) (lf 15369789635) (lf 15369789635))) (node (node (lf 1302667) (lf 3211591) (lf 1302667) (lf 1302667)) (node (lf 12416508041) (lf 8412535038512355262492) (lf 12416508041) (lf 12416508041)) (node (lf 55530236715075) (lf 1117018059967332428) (lf 55530236715075) (lf 55530236715075)) (node (lf 1630363545429098570) (lf 7674737329858134196246) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 10537312389) (lf 3424633) (lf 10537312389) (lf 10537312389)) (node (lf 11879702695) (lf 9371846803936382615596) (lf 11879702695) (lf 11879702695)) (node (lf 129207314800843) (lf 6272523563778688778248) (lf 129207314800843) (lf 129207314800843)) (node (lf 1974385) (lf 882806693846089776) (lf 1974385) (lf 1974385))) (node (node (lf 15944730714125) (lf 1080963973643681803) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638307680295) (lf 8412580088802280210486) (lf 34638307680295) (lf 34638307680295)) (node (lf 14698569875) (lf 7674728314962298044424) (lf 14698569875) (lf 14698569875)) (lf 1720444884563640414))) (node (node (node (lf 40133852274697) (lf 3309861) (lf 40133852274697) (lf 40133852274697)) (node (lf 8338730055520019054755) (lf 8486276976612030644248) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 140200686117023) (lf 1035937872303718472) (lf 140200686117023) (lf 140200686117023)) (node (lf 125909316706469) (lf 7305658332095684329492) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 3288473609) (lf 3211601) (lf 3288473609) (lf 3288473609)) (node (lf 10994466657705893576714) (lf 9150485866255372320796) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 56630687899719) (lf 1035953265466703958) (lf 56630687899719) (lf 56630687899719)) (node (lf 1071986469458493610) (lf 7674593220167616217120) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 6715326495144419672198) (lf 105562176487435) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 62126769446929) (lf 136350985551916) (lf 62126769446929) (lf 62126769446929)) (node (lf 5167947789) (lf 5682272789415183171592) (lf 5167947789) (lf 5167947789)) (node (lf 16174948529) (lf 999906881764573252) (lf 16174948529) (lf 16174948529))) (node (node (lf 846763051944411276) (lf 13422878792) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 135801968320663) (lf 981884780365398070) (lf 135801968320663) (lf 135801968320663)) (node (lf 2039961) (lf 7231790286609372577804) (lf 2039961) (lf 2039961)) (lf 1148553160883421374))))) (node (node (node (node (node (lf 155653) (lf 17249018049) (lf 155653) (lf 155653)) (node (lf 4228128799) (lf 1144024265575612488) (lf 4228128799) (lf 4228128799)) (node (lf 9076653869361651826838) (lf 1144014369366655030) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6107586635) (lf 8781316788803793485836) (lf 6107586635) (lf 6107586635))) (node (node (lf 9740205143287027277830) (lf 3309863) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 55528894275589) (lf 100065759117336) (lf 55528894275589) (lf 55528894275589)) (node (lf 17114325151) (lf 1035937872303800392) (lf 17114325151) (lf 17114325151)) (node (lf 1062975421309026468) (lf 855785094202769428) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 9731940489) (lf 3424599) (lf 9731940489) (lf 9731940489)) (node (lf 11611234467) (lf 1080949679992700956) (lf 11611234467) (lf 11611234467)) (node (lf 98531217821735768226848774) (lf 128657491050586) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15906726061) (lf 855785095008075808) (lf 15906726061) (lf 15906726061))) (node (node (lf 1253401) (lf 83571944112152) (lf 1253401) (lf 1253401)) (node (lf 106114751783085) (lf 9150620983040286703660) (lf 106114751783085) (lf 106114751783085)) (node (lf 6376005711) (lf 828744803935240200) (lf 6376005711) (lf 6376005711)) (node (lf 811059) (lf 1071965575314260038) (lf 811059) (lf 811059)))) (node (node (node (lf 1138823) (lf 3383707) (lf 1138823) (lf 1138823)) (node (lf 14966579351) (lf 14630871130) (lf 14966579351) (lf 14966579351)) (node (lf 12953526425) (lf 9150666024534118629430) (lf 12953526425) (lf 12953526425)) (node (lf 191321063653404) (lf 7453205258689818394636) (lf 191321063653404) (lf 191321063653404))) (node (node (lf 15944059559941) (lf 3375413) (lf 15944059559941) (lf 15944059559941)) (node (lf 125906229502117) (lf 126454038577176) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115557171361) (lf 8855464086054305038408) (lf 106115557171361) (lf 106115557171361)) (node (lf 15503777959) (lf 7305631311597431685142) (lf 15503777959) (lf 15503777959))) (node (node (lf 1812127763) (lf 3359079) (lf 1812127763) (lf 1812127763)) (node (lf 97318390292645) (lf 9150611967044938924060) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912455614661) (lf 131956831289446) (lf 114912455614661) (lf 114912455614661)) (node (lf 61030076833839) (lf 882806693040783396) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 12416393367) (lf 864785690750451723) (lf 12416393367) (lf 12416393367)) (node (lf 3691421747) (lf 8855337974269622157364) (lf 3691421747) (lf 3691421747)) (node (lf 16040714439) (lf 6272631650169745866760) (lf 16040714439) (lf 16040714439)) (lf 8523800663))) (node (node (node (lf 1409392645) (lf 3260687) (lf 1409392645) (lf 1409392645)) (node (lf 106113677910173) (lf 15704342539) (lf 106113677910173) (lf 106113677910173)) (node (lf 1548469) (lf 1116998268757835840) (lf 1548469) (lf 1548469)) (node (lf 1144036915530023070) (lf 891813890684928012) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 385035) (lf 3408193) (lf 385035) (lf 385035)) (node (lf 12282355879) (lf 8043555121041219354652) (lf 12282355879) (lf 12282355879)) (node (lf 13356277955) (lf 1035947767908483148) (lf 13356277955) (lf 13356277955)) (node (lf 16175112393) (lf 7305703369191469744150) (lf 16175112393) (lf 16175112393))) (node (node (lf 10182728842672787832836) (lf 3457393) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 3288719403) (lf 9150404810258172526636) (lf 3288719403) (lf 3288719403)) (node (lf 14027399305) (lf 9372063007504822370404) (lf 14027399305) (lf 14027399305)) (node (lf 131407411994799) (lf 999900283486847014) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10537361555) (lf 12080734260) (lf 10537361555) (lf 10537361555)) (node (lf 169328347856932) (lf 128654940913716) (lf 169328347856932) (lf 169328347856932)) (node (lf 131955422773392) (lf 855785093397463048) (lf 131955422773392) (lf 131955422773392)) (lf 3080313))) (node (node (node (lf 1105927) (lf 3244315) (lf 1105927) (lf 1105927)) (node (lf 2886000675) (lf 1144042956669141003) (lf 2886000675) (lf 2886000675)) (node (lf 69823216672799) (lf 9150611986836148224064) (lf 69823216672799) (lf 69823216672799)) (node (lf 15772442819) (lf 6124994653782087483412) (lf 15772442819) (lf 15772442819))) (node (node (lf 1695879) (lf 3408201) (lf 1695879) (lf 1695879)) (node (lf 1450149) (lf 105563585773596) (lf 1450149) (lf 1450149)) (node (lf 13490495683) (lf 1117024657037197388) (lf 13490495683) (lf 13490495683)) (node (lf 131407546245347) (lf 7453250302382673575962) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 30238247673875) (lf 3187075) (lf 30238247673875) (lf 30238247673875)) (node (lf 16040452267) (lf 981879282807259180) (lf 16040452267) (lf 16040452267)) (node (lf 1053962173196812426) (lf 7453115184498247565320) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1657386792661942320) (lf 7305793455477668479024) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10477894764999764770828) (lf 981890281211904064) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 11437512784544503578662) (lf 109963377180726) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232641470535) (lf 8191291192222633558024) (lf 52232641470535) (lf 52232641470535)) (lf 141304358887647)))) (node (node (node (node (lf 155659) (lf 3187075) (lf 155659) (lf 155659)) (node (lf 6375596059) (lf 622603) (lf 6375596059) (lf 6375596059)) (node (lf 12953526455) (lf 126456051843126) (lf 12953526455) (lf 12953526455)) (node (lf 12765570287405265141786) (lf 6493929530858903093260) (lf 12765570287405265141786) (lf 12765570287405265141786))) (node (node (lf 13490135177) (lf 3244331) (lf 13490135177) (lf 13490135177)) (node (lf 12148056227) (lf 9150404799263056248856) (lf 12148056227) (lf 12148056227)) (node (lf 1581121) (lf 8486484168583169130568) (lf 1581121) (lf 1581121)) (node (lf 56631493189671) (lf 999900282278887444) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 10805715081) (lf 3162463) (lf 10805715081) (lf 10805715081)) (node (lf 15772016811) (lf 1080949679992782876) (lf 15772016811) (lf 15772016811)) (node (lf 1035937878814244998) (lf 8486529214475047567450) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1080994218402152620) (lf 999900283084193824) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 18143619751945) (lf 10201686040) (lf 18143619751945) (lf 18143619751945)) (node (lf 132504104607919) (lf 819754093328646196) (lf 132504104607919) (lf 132504104607919)) (node (lf 7449731147) (lf 7674521149379438624776) (lf 7449731147) (lf 7449731147)) (node (lf 2023635) (lf 1071978769453793374) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1204363) (lf 3260681) (lf 1204363) (lf 1204363)) (node (lf 35736342749209) (lf 1053962166686400519) (lf 35736342749209) (lf 35736342749209)) (node (lf 12819341483) (lf 8043681241621995257920) (lf 12819341483) (lf 12819341483)) (node (lf 69825364418639) (lf 8781388846397831544844) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 81000834017453136398098442) (lf 3506485) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1368103) (lf 139648178307096) (lf 1368103) (lf 1368103)) (node (lf 141300197630113) (lf 9371981927318366765128) (lf 141300197630113) (lf 141300197630113)) (node (lf 135805726941383) (lf 6493992586751244533782) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 12013707411) (lf 3359083) (lf 12013707411) (lf 12013707411)) (node (lf 103915460059277) (lf 9371981903129110954012) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027399367) (lf 136355146301546) (lf 14027399367) (lf 14027399367)) (node (lf 110621361578709332299202606) (lf 7674728330355460833316) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 12416393365) (lf 981879282806915083) (lf 12416393365) (lf 12416393365)) (node (lf 3691405331) (lf 12080218164) (lf 3691405331) (lf 3691405331)) (node (lf 62127843434573) (lf 7231871349203642138632) (lf 62127843434573) (lf 62127843434573)) (lf 7986667575))) (node (node (node (lf 4630683653) (lf 3195157) (lf 4630683653) (lf 4630683653)) (node (lf 106113677861009) (lf 16107266160) (lf 106113677861009) (lf 106113677861009)) (node (lf 12953559213) (lf 1080969471202082880) (lf 12953559213) (lf 12953559213)) (node (lf 6778806339) (lf 1071957875780075532) (lf 6778806339) (lf 6778806339))) (node (node (lf 647215) (lf 3547567) (lf 647215) (lf 647215)) (node (lf 127005875364007) (lf 7084360458003596869660) (lf 127005875364007) (lf 127005875364007)) (node (lf 13624729795) (lf 15435874380) (lf 13624729795) (lf 13624729795)) (node (lf 2040049) (lf 882806692101259286) (lf 2040049) (lf 2040049))) (node (node (lf 12147925139) (lf 3424627) (lf 12147925139) (lf 12147925139)) (node (lf 3154468903) (lf 900814488574951468) (lf 3154468903) (lf 3154468903)) (node (lf 58829174300739) (lf 9372063008604333998182) (lf 58829174300739) (lf 58829174300739)) (node (lf 140203773452463) (lf 7674737338654227218470) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14698143899) (lf 900819990092513334) (lf 14698143899) (lf 14698143899)) (node (lf 99517816152213) (lf 8486529193584326639668) (lf 99517816152213) (lf 99517816152213)) (node (lf 6107619411) (lf 936849886690279432) (lf 6107619411) (lf 6107619411)) (lf 2039993))) (node (node (node (lf 581639) (lf 3178785) (lf 581639) (lf 581639)) (node (lf 12013838499) (lf 85772107743256) (lf 12013838499) (lf 12013838499)) (node (lf 11732696719070564040734) (lf 9371981922920320254016) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 55531981545509) (lf 828750302298767380) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 7600842271574581133446) (lf 3195211) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12416589961) (lf 9371810766343270563868) (lf 12416589961) (lf 12416589961)) (node (lf 15369543813) (lf 1144034160575987798) (lf 15369543813) (lf 15369543813)) (node (lf 130307900137643) (lf 936849887898239002) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 47832447000599) (lf 3383707) (lf 47832447000599) (lf 47832447000599)) (node (lf 1450033) (lf 8412697176895033917484) (lf 1450033) (lf 1450033)) (node (lf 44535388921869) (lf 6124985639985762959368) (lf 44535388921869) (lf 44535388921869)) (node (lf 17248952559) (lf 891817192172601406) (lf 17248952559) (lf 17248952559))) (node (node (lf 103914386186381) (lf 1053947873035026443) (lf 103914386186381) (lf 103914386186381)) (node (lf 105015777091735) (lf 9371846809433940754486) (lf 105015777091735) (lf 105015777091735)) (node (lf 65427317907479) (lf 5903624713299868942348) (lf 65427317907479) (lf 65427317907479)) (lf 140204310388927)))) (node (node (node (node (lf 548883) (lf 3293443) (lf 548883) (lf 548883)) (node (lf 10805829787) (lf 139646433067015) (lf 10805829787) (lf 10805829787)) (node (lf 16711622839) (lf 139650191573046) (lf 16711622839) (lf 16711622839)) (node (lf 122060489244874) (lf 7674521151578461880332) (lf 122060489244874) (lf 122060489244874))) (node (node (lf 221195) (lf 3391789) (lf 221195) (lf 221195)) (node (lf 125906229436579) (lf 109961363914776) (lf 125906229436579) (lf 125906229436579)) (node (lf 1441187619047604256) (lf 125357748158536) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 16040911075) (lf 7674737328758622568468) (lf 16040911075) (lf 16040911075))) (node (node (lf 14027071633) (lf 3342687) (lf 14027071633) (lf 14027071633)) (node (lf 26941055131685) (lf 125354795368476) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535120453701) (lf 8855491117547673960538) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129856929871) (lf 7674728328156437577760) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1261025489527668744) (lf 864776894657298443) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 106114751766673) (lf 8855256909476329340980) (lf 106114751766673) (lf 106114751766673)) (node (lf 14027448523) (lf 7231817306008113594376) (lf 14027448523) (lf 14027448523)) (node (lf 1728691) (lf 8781650087062056714310) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1597587) (lf 3195149) (lf 1597587) (lf 1597587)) (node (lf 35736342700049) (lf 15301640199) (lf 35736342700049) (lf 35736342700049)) (node (lf 12819194011) (lf 8633977051981774651456) (lf 12819194011) (lf 12819194011)) (node (lf 105785658223678075989245982) (lf 7674593209172499939340) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 6346382602072256233604) (lf 3424567) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 10846928735012479320070) (lf 9150620972045170425880) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 9445602264933595480224) (lf 119852807929932) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9076870067985174806694) (lf 828753600967917590) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14161207443) (lf 3162479) (lf 14161207443) (lf 14161207443)) (node (lf 130303739076749) (lf 9372062967922403770396) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027399365) (lf 139654620758136) (lf 14027399365) (lf 14027399365)) (node (lf 132507192090831) (lf 7305703377987562766374) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 6789122479188201341064) (lf 11543863340) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12148170899) (lf 12080300084) (lf 12148170899) (lf 12148170899)) (node (lf 62127843385361) (lf 7231889363602151653384) (lf 62127843385361) (lf 62127843385361)) (lf 17114783975))) (node (node (node (lf 11074084997) (lf 3211543) (lf 11074084997) (lf 11074084997)) (node (lf 864779649745649808) (lf 17046683659) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 12684992669) (lf 8486484164185122619456) (lf 12684992669) (lf 12684992669)) (node (lf 7181459523) (lf 7674728317161321299980) (lf 7181459523) (lf 7181459523))) (node (node (lf 1302673) (lf 3227973) (lf 1302673) (lf 1302673)) (node (lf 1368229) (lf 8486313007608072929308) (lf 1368229) (lf 1368229)) (node (lf 15235375299) (lf 17046683724) (lf 15235375299) (lf 15235375299)) (node (lf 1925227) (lf 1071957876451164182) (lf 1925227) (lf 1925227))) (node (node (lf 10268876933) (lf 3252619) (lf 10268876933) (lf 10268876933)) (node (lf 7449468967) (lf 8412616112101741101100) (lf 7449468967) (lf 7449468967)) (node (lf 99740291233317385788735498) (lf 5460866824533992112136) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9372026984762365821102) (lf 891813892698193962) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 18143888236565) (lf 12214919222) (lf 18143888236565) (lf 18143888236565)) (node (lf 846776247694688404) (lf 864791189114060854) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1728707) (lf 7305766411889671651336) (lf 1728707) (lf 1728707)) (lf 17181802684))) (node (node (node (lf 1630343) (lf 3326241) (lf 1630343) (lf 1630343)) (node (lf 15235080355) (lf 774702703892070424) (lf 15235080355) (lf 15235080355)) (node (lf 17114341567) (lf 981894675969966152) (lf 17114341567) (lf 17114341567)) (node (lf 1603336999258325028) (lf 7305649324896429572116) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 3288473613) (lf 3342667) (lf 3288473613) (lf 3288473613)) (node (lf 828759099600830600) (lf 8486403079600620503068) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 56629748359235) (lf 16107044950) (lf 56629748359235) (lf 56629748359235)) (node (lf 129207851638955) (lf 828753601639006240) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 84023517546408279781031942) (lf 3539327) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35737416605713) (lf 126455380754476) (lf 35737416605713) (lf 35737416605713)) (node (lf 5436448837) (lf 7305577260705321746440) (lf 5436448837) (lf 5436448837)) (node (lf 132507191877809) (lf 891820490707484740) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 720662262378037388) (lf 1144019866924613643) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 100617327796375) (lf 1053942375476985910) (lf 100617327796375) (lf 100617327796375)) (node (lf 12618104419007622332438) (lf 6493920523659648335884) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 1153061708850118846)))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 1138821) (lf 1138821)) (node (lf 10671579287) (lf 139646433148939) (lf 10671579287) (lf 10671579287)) (node (lf 136902151184565) (lf 9371972910223507357750) (lf 136902151184565) (lf 136902151184565)) (node (lf 999919527894007962) (lf 7453178237092054122508) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 1269899) (lf 3211569) (lf 1269899) (lf 1269899)) (node (lf 12148056197) (lf 10201251864) (lf 12148056197) (lf 12148056197)) (node (lf 106115691389089) (lf 136352864600136) (lf 106115691389089) (lf 106115691389089)) (node (lf 16040911047) (lf 6272586621870053474326) (lf 16040911047) (lf 16040911047))) (node (node (lf 1543675923) (lf 3424613) (lf 1543675923) (lf 1543675923)) (node (lf 1351106279510458404) (lf 136349911810076) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1477224663142154308) (lf 131956697071716) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 69826572574799) (lf 828755800930730020) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 88520954929289) (lf 10469212171) (lf 88520954929289) (lf 88520954929289)) (node (lf 16174817457) (lf 105565196386356) (lf 16174817457) (lf 16174817457)) (node (lf 13893198023) (lf 828750301493461000) (lf 13893198023) (lf 13893198023)) (lf 8121147495))) (node (node (node (lf 872488965) (lf 3326221) (lf 872488965) (lf 872488965)) (node (lf 10625612834976808796176) (lf 15436144742) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 104466222497946) (lf 12885524544) (lf 104466222497946) (lf 104466222497946)) (node (lf 122610177917086) (lf 828759097855049740) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 774704907278172292) (lf 3277119) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 88859811120685952352403462) (lf 9372062965723380514840) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4765294659) (lf 136347495612492) (lf 4765294659) (lf 4765294659)) (node (lf 1892581) (lf 7674593214670058078230) (lf 1892581) (lf 1892581))) (node (node (lf 1220629) (lf 3342703) (lf 1220629) (lf 1220629)) (node (lf 8707709976289488486540) (lf 98967589650476) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13490495625) (lf 9150639028225121796196) (lf 13490495625) (lf 13490495625)) (node (lf 140203907735759) (lf 882806693175001126) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10404368998033136959498) (lf 981883684142137396) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1466531) (lf 8486484157588052852788) (lf 1466531) (lf 1466531)) (node (lf 12396716465226540187664) (lf 7231916385199915925512) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 2039929))) (node (node (node (lf 13221601413) (lf 3326231) (lf 13221601413) (lf 13221601413)) (node (lf 2617548835) (lf 1080989262411497483) (lf 2617548835) (lf 2617548835)) (node (lf 69823350956087) (lf 126456722931776) (lf 69823350956087) (lf 69823350956087)) (node (lf 15369789603) (lf 8191264172823892541452) (lf 15369789603) (lf 15369789603))) (node (node (lf 1433739) (lf 3227975) (lf 1433739) (lf 1433739)) (node (lf 1515687) (lf 9150404801462079504412) (lf 1515687) (lf 1515687)) (node (lf 55530505150531) (lf 1144039658134208588) (lf 55530505150531) (lf 55530505150531)) (node (lf 1630363545429098538) (lf 8191246163922941165590) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 12147990677) (lf 3449251) (lf 12147990677) (lf 12147990677)) (node (lf 12819243183) (lf 94563771973676) (lf 12819243183) (lf 12819243183)) (node (lf 129207314768067) (lf 6493884492663606050824) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129856716849) (lf 891813893100847152) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 18143888187405) (lf 900825483422728203) (lf 18143888187405) (lf 18143888187405)) (node (lf 34638307680279) (lf 8486367065097252634678) (lf 34638307680279) (lf 34638307680279)) (node (lf 1728709) (lf 7453376393276635529224) (lf 1728709) (lf 1728709)) (lf 1720444884563640382))) (node (node (node (lf 9739988966106397196292) (lf 3162407) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1351717) (lf 8855211858086892765208) (lf 1351717) (lf 1351717)) (node (lf 12819292335) (lf 1080973869248512072) (lf 12819292335) (lf 12819292335)) (node (lf 15906676933) (lf 7674593213570546450452) (lf 15906676933) (lf 15906676933))) (node (node (lf 5435957257) (lf 3244369) (lf 5435957257) (lf 5435957257)) (node (lf 90068884478223274941366282) (lf 9371846795140289593372) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 56630687883331) (lf 1053968763756265558) (lf 56630687883331) (lf 56630687883331)) (node (lf 1062978719843958954) (lf 8191102054232423186464) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 711652314142883974) (lf 109960223064075) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11215908654132681342992) (lf 139649520484396) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12248998395249496195084) (lf 5903633718300100444168) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 9445818464107209818288) (lf 1071964475802632260) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 846764701413179532) (lf 13422362635) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 7010591510958326464662) (lf 12214517814) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16644636824) (lf 7305577262904345001996) (lf 16644636824) (lf 16644636824)) (lf 17249067257))))) (node (node (node (node (node (lf 286725) (lf 17248952513) (lf 286725) (lf 286725)) (node (lf 6375612447) (lf 119852807847943) (lf 6375612447) (lf 6375612447)) (node (lf 9076653868811560468630) (lf 119858981978166) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6107521051) (lf 5682272791614206427148) (lf 6107521051) (lf 6107521051))) (node (node (lf 10268844169) (lf 3326247) (lf 10268844169) (lf 10268844169)) (node (lf 10773132750418740527108) (lf 8412535036313332006936) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 140200551833775) (lf 1080973869248593992) (lf 140200551833775) (lf 140200551833775)) (node (lf 1892455) (lf 882806691967041556) (lf 1892455) (lf 1892455))) (node (node (lf 10805715085) (lf 3490135) (lf 10805715085) (lf 10805715085)) (node (lf 129204227498147) (lf 1144000075715411996) (lf 129204227498147) (lf 129204227498147)) (node (lf 98531217821735768159698950) (lf 131956025983066) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175177957) (lf 882806692772347936) (lf 16175177957) (lf 16175177957))) (node (node (lf 18143619768341) (lf 10200743943) (lf 18143619768341) (lf 18143619768341)) (node (lf 132503030849709) (lf 9150666019036560490540) (lf 132503030849709) (lf 132503030849709)) (node (lf 7449747535) (lf 7010438362724686807048) (lf 7449747535) (lf 7449747535)) (node (lf 679987) (lf 936859785516154954) (lf 679987) (lf 679987)))) (node (node (node (lf 1204359) (lf 3178761) (lf 1204359) (lf 1204359)) (node (lf 14966841503) (lf 1026940568519524359) (lf 14966841503) (lf 14966841503)) (node (lf 16711688377) (lf 9372062982216054931510) (lf 16711688377) (lf 16711688377)) (node (lf 1826911) (lf 7674566187574735667212) (lf 1826911) (lf 1826911))) (node (node (lf 80999653353768227677749252) (lf 3391797) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 125905692565637) (lf 128653061865496) (lf 125905692565637) (lf 125905692565637)) (node (lf 106115557105825) (lf 9371972920119112007752) (lf 106115557105825) (lf 106115557105825)) (node (lf 131407143526599) (lf 7674566193072293806102) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 5570224147) (lf 3408231) (lf 5570224147) (lf 5570224147)) (node (lf 97318390292621) (lf 9371972895929856196636) (lf 97318390292621) (lf 97318390292621)) (node (lf 13490512069) (lf 136354877866086) (lf 13490512069) (lf 13490512069)) (node (lf 69826438324303) (lf 891813892295540772) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 88520954912905) (lf 94563100622859) (lf 88520954912905) (lf 88520954912905)) (node (lf 3557187619) (lf 9150485879449511854132) (lf 3557187619) (lf 3557187619)) (node (lf 16040845519) (lf 6493992579054663139336) (lf 16040845519) (lf 16040845519)) (lf 8523800631))) (node (node (node (lf 2483134469) (lf 3293455) (lf 2483134469) (lf 2483134469)) (node (lf 88521223381137) (lf 15704612970) (lf 88521223381137) (lf 88521223381137)) (node (lf 1548461) (lf 1144019866924712000) (lf 1548461) (lf 1548461)) (node (lf 1859683) (lf 909828289194442764) (lf 1859683) (lf 1859683))) (node (node (lf 385031) (lf 3440961) (lf 385031) (lf 385031)) (node (lf 15503581351) (lf 94568469331996) (lf 15503581351) (lf 15503581351)) (node (lf 13624713411) (lf 1053962166686400588) (lf 13624713411) (lf 13624713411)) (node (lf 1974501) (lf 7453277321781414592534) (lf 1974501) (lf 1974501))) (node (node (lf 10182836929063844724740) (lf 3482023) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 3288719399) (lf 7379562415175108132908) (lf 3288719399) (lf 3288719399)) (node (lf 1646729) (lf 8855491124144743727206) (lf 1646729) (lf 1646729)) (node (lf 140203773485263) (lf 1071957877524906022) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 120407060603027) (lf 1080962874132037643) (lf 120407060603027) (lf 120407060603027)) (node (lf 169328347856916) (lf 131953475846196) (lf 169328347856916) (lf 169328347856916)) (node (lf 1080978823360086160) (lf 882806691161735176) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 17249018103))) (node (node (node (lf 73735) (lf 3277083) (lf 73735) (lf 73735)) (node (lf 3422871587) (lf 1144050653250650119) (lf 3422871587) (lf 3422871587)) (node (lf 11732417495893667069982) (lf 9371972915721065496640) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15772442787) (lf 828744804740546580) (lf 15772442787) (lf 15772442787))) (node (node (lf 1433759) (lf 3457353) (lf 1433759) (lf 1433759)) (node (lf 12416491657) (lf 8412580074508629049372) (lf 12416491657) (lf 12416491657)) (node (lf 15369543875) (lf 1144050653250650188) (lf 15369543875) (lf 15369543875)) (node (lf 131407546245323) (lf 882806692369694746) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 47830433718291) (lf 3219847) (lf 47830433718291) (lf 47830433718291)) (node (lf 12819226791) (lf 11543429164) (lf 12819226791) (lf 12819226791)) (node (lf 8634058124478159274122) (lf 7674476113383164837896) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 202317723467824) (lf 7674728336952530599984) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 88521223397525) (lf 12886007872) (lf 88521223397525) (lf 88521223397525)) (node (lf 11437512784544503578646) (lf 8486403093894271664182) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232641470487) (lf 8781587002582412951560) (lf 52232641470487) (lf 52232641470487)) (lf 141304358887615)))) (node (node (node (node (lf 286731) (lf 3195139) (lf 286731) (lf 286731)) (node (lf 4228112407) (lf 1138764) (lf 4228112407) (lf 4228112407)) (node (lf 106115288719513) (lf 128655075131446) (lf 106115288719513) (lf 106115288719513)) (node (lf 122610245066955) (lf 828744804203675660) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 7379382255801213173892) (lf 3260715) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15369281699) (lf 9371765728147973521432) (lf 15369281699) (lf 15369281699)) (node (lf 35738356162593) (lf 8634058121173113978952) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029808136231) (lf 7674701299961603538964) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 11879456905) (lf 3244383) (lf 11879456905) (lf 11879456905)) (node (lf 15771984035) (lf 119857237147676) (lf 15771984035) (lf 15771984035)) (node (lf 1035941177416278150) (lf 8634103167064992415834) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1957999) (lf 1071957877122252832) (lf 1957999) (lf 1957999))) (node (node (lf 1261025489527685140) (lf 1026904287253135384) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12953460909) (lf 8043600170231632674868) (lf 12953460909) (lf 12953460909)) (node (lf 6375989319) (lf 8191029983444245594120) (lf 6375989319) (lf 6375989319)) (node (lf 2023603) (lf 7305793463174249873470) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1335435) (lf 3293449) (lf 1335435) (lf 1335435)) (node (lf 18143888220177) (lf 1080983764853276679) (lf 18143888220177) (lf 18143888220177)) (node (lf 12819341467) (lf 109964048269376) (lf 12819341467) (lf 12819341467)) (node (lf 69825364418591) (lf 828753600296828940) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 81000834017453136196747268) (lf 3522869) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 30239724199971) (lf 8486529178191163850776) (lf 30239724199971) (lf 30239724199971)) (node (lf 7121298999747529801888) (lf 8855491107652069310536) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 135805726941351) (lf 828752501456273430) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 14161191059) (lf 3391851) (lf 14161191059) (lf 14161191059)) (node (lf 130303739125901) (lf 9150638988642703196188) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027399367) (lf 139653681234026) (lf 14027399367) (lf 14027399367)) (node (lf 110621361574202983892762670) (lf 7674737337554715590692) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 10805780617) (lf 11543085063) (lf 10805780617) (lf 10805780617)) (node (lf 12282405043) (lf 1035926877187440692) (lf 12282405043) (lf 12282405043)) (node (lf 62127843434569) (lf 7305658325498614562824) (lf 62127843434569) (lf 62127843434569)) (lf 17114800375))) (node (node (node (lf 4630814725) (lf 3227925) (lf 4630814725) (lf 4630814725)) (node (lf 7084274890716363292816) (lf 16644104312) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 12953559197) (lf 1144019866924793920) (lf 12953559197) (lf 12953559197)) (node (lf 6778806307) (lf 7305766414088694906892) (lf 6778806307) (lf 6778806307))) (node (node (lf 81605370723245044590002182) (lf 3457347) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8486322024707295297670) (lf 7379508363183486566428) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14161600707) (lf 15704342604) (lf 14161600707) (lf 14161600707)) (node (lf 1974473) (lf 891813891356016662) (lf 1974473) (lf 1974473))) (node (node (lf 86321931657349) (lf 3473779) (lf 86321931657349) (lf 86321931657349)) (node (lf 4228243499) (lf 900814489246040108) (lf 4228243499) (lf 4228243499)) (node (lf 99739700883462732043010058) (lf 9150666053121420951658) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9372026984762366017742) (lf 828759099868315690) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14698111123) (lf 900819985864507403) (lf 14698111123) (lf 14698111123)) (node (lf 101716973625493) (lf 9371981916323250487348) (lf 101716973625493) (lf 101716973625493)) (node (lf 5839151171) (lf 999900281473581064) (lf 5839151171) (lf 5839151171)) (lf 2105581))) (node (node (node (lf 1122439) (lf 3211553) (lf 1122439) (lf 1122439)) (node (lf 15235063971) (lf 8412417942723020161048) (lf 15235063971) (lf 15235063971)) (node (lf 12953575607) (lf 9150639008433912496192) (lf 12953575607) (lf 12953575607)) (node (lf 195719848542276) (lf 7305631310497920057364) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 1187857) (lf 3244363) (lf 1187857) (lf 1187857)) (node (lf 1515697) (lf 900805692481929244) (lf 1515697) (lf 1515697)) (node (lf 1026930679425286276) (lf 15301640278) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407411962059) (lf 7674737332057157451802) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 47832447049751) (lf 3408255) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737416622125) (lf 8486484153190006341676) (lf 35737416622125) (lf 35737416622125)) (node (lf 5167996997) (lf 828743704423596040) (lf 5167996997) (lf 5167996997)) (node (lf 16175194321) (lf 936853188446388286) (lf 16175194321) (lf 16175194321))) (node (node (lf 88521223348365) (lf 1080969471201902603) (lf 88521223348365) (lf 88521223348365)) (node (lf 101717107859607) (lf 12214435894) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426780905495) (lf 6051198665889813790732) (lf 65426780905495) (lf 65426780905495)) (lf 140204310257855)))) (node (node (node (node (lf 548899) (lf 3318163) (lf 548899) (lf 548899)) (node (lf 10805829783) (lf 1106006) (lf 10805829783) (lf 10805829783)) (node (lf 136901614297241) (lf 8486529194683838267446) (lf 136901614297241) (lf 136901614297241)) (node (lf 122060489244826) (lf 6272586616372495335436) (lf 122060489244826) (lf 122060489244826))) (node (node (lf 352267) (lf 3440941) (lf 352267) (lf 352267)) (node (lf 12148121765) (lf 83568655695896) (lf 12148121765) (lf 12148121765)) (node (lf 175926222913568) (lf 126457259802696) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504007367) (lf 7674755343157132083220) (lf 15504007367) (lf 15504007367))) (node (node (lf 14027202705) (lf 3514795) (lf 14027202705) (lf 14027202705)) (node (lf 26941055131661) (lf 126454307012636) (lf 26941055131661) (lf 26941055131661)) (node (lf 40136939708425) (lf 9372063002007264231514) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826572574823) (lf 7674737335355692335136) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 88520954929301) (lf 900805692213133323) (lf 88520954929301) (lf 88520954929301)) (node (lf 132504104607917) (lf 7379562419573154644020) (lf 132504104607917) (lf 132504104607917)) (node (lf 14027448519) (lf 7305604282303086018568) (lf 14027448519) (lf 14027448519)) (lf 135255098540210))) (node (node (node (lf 1597603) (lf 3244301) (lf 1597603) (lf 1597603)) (node (lf 87045020344130017658339344) (lf 15301927012) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12013887643) (lf 8855337980866691924032) (lf 12013887643) (lf 12013887643)) (node (lf 140202699612367) (lf 828755799320117260) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 702640716170477700) (lf 3473719) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 10847144907794593103878) (lf 9371981900930087698456) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 9445602264933327044768) (lf 704588) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 16175128805) (lf 7010510428015306260502) (lf 16175128805) (lf 16175128805))) (node (node (lf 12013756563) (lf 3260783) (lf 12013756563) (lf 12013756563)) (node (lf 6936768500368374268044) (lf 7379508371979579588652) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027399365) (lf 8634112179761805312100) (lf 14027399365) (lf 14027399365)) (node (lf 132507192090799) (lf 7453277330577507614758) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1269787) (lf 1026915279751708683) (lf 1269787) (lf 1269787)) (node (lf 1499315) (lf 1035926877187522612) (lf 1499315) (lf 1499315)) (node (lf 12396576851988690042896) (lf 7305676339897124077576) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 17114783927))) (node (node (node (lf 13221568645) (lf 3227927) (lf 13221568645) (lf 13221568645)) (node (lf 864779649745617040) (lf 17046790270) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1564735) (lf 8634058116775067467840) (lf 1564735) (lf 1564735)) (node (lf 15504023779) (lf 8781532961585907662860) (lf 15504023779) (lf 15504023779))) (node (node (lf 1433745) (lf 3342661) (lf 1433745) (lf 1433745)) (node (lf 12416589991) (lf 7084369465202851627036) (lf 12416589991) (lf 12416589991)) (node (lf 8338874188302428700867) (lf 1035953265466703948) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61030076801099) (lf 7305793441184017317910) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 12147957909) (lf 3375481) (lf 12147957909) (lf 12147957909)) (node (lf 7449600047) (lf 8486403088396713525292) (lf 7449600047) (lf 7449600047)) (node (lf 120410416439491) (lf 5534653800828964536328) (lf 120410416439491) (lf 120410416439491)) (node (lf 9372026984762097385646) (lf 7674737340853250474026) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 18143888236557) (lf 12214255627) (lf 18143888236557) (lf 18143888236557)) (node (lf 846777897163456660) (lf 8043645207327418089526) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1728659) (lf 7674701293364533772296) (lf 1728659) (lf 1728659)) (lf 2089087))) (node (node (node (lf 1122313) (lf 3178789) (lf 1122313) (lf 1122313)) (node (lf 12013887651) (lf 774702704563159064) (lf 12013887651) (lf 12013887651)) (node (lf 140200686117047) (lf 13422395464) (lf 140200686117047) (lf 140200686117047)) (node (lf 195719848296484) (lf 7674584206371291693076) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 5435957261) (lf 3391821) (lf 5435957261) (lf 5435957261)) (node (lf 1400875) (lf 8633977032190565351452) (lf 1400875) (lf 1400875)) (node (lf 47834058006599) (lf 16643981398) (lf 47834058006599) (lf 47834058006599)) (node (lf 1071986469458690250) (lf 7305658338692754096160) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 100615582834835) (lf 83571943604235) (lf 100615582834835) (lf 100615582834835)) (node (lf 62126769446957) (lf 128654404042796) (lf 62126769446957) (lf 62126769446957)) (node (lf 44535388872717) (lf 7674512142180183867400) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175177937) (lf 909834889216999492) (lf 16175177937) (lf 16175177937))) (node (node (lf 846764701413228692) (lf 109960223178824) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 105015642742935) (lf 1080963973643862070) (lf 105015642742935) (lf 105015642742935)) (node (lf 2040009) (lf 828743704692031500) (lf 2040009) (lf 2040009)) (lf 1153061708849987774)))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 1204357) (lf 1204357)) (node (lf 12819095707) (lf 14630469639) (lf 12819095707) (lf 12819095707)) (node (lf 12416622745) (lf 9150620988537844842550) (lf 12416622745) (lf 12416622745)) (node (lf 745549) (lf 7674539165976971395084) (lf 745549) (lf 745549))) (node (node (lf 1400971) (lf 3244337) (lf 1400971) (lf 1400971)) (node (lf 15369412773) (lf 1035911484024733720) (lf 15369412773) (lf 15369412773)) (node (lf 106115691323553) (lf 139651399532616) (lf 106115691323553) (lf 106115691323553)) (node (lf 16040911015) (lf 7674539171474529533974) (lf 16040911015) (lf 16040911015))) (node (node (lf 1812111379) (lf 3457381) (lf 1812111379) (lf 1812111379)) (node (lf 11068262641749675245580) (lf 139648446742556) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12101424440460528091144) (lf 136354743648356) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 69826572574767) (lf 828759099465662500) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 101715631349911) (lf 10470121500) (lf 101715631349911) (lf 101715631349911)) (node (lf 132504104607889) (lf 900818886621462580) (lf 132504104607889) (lf 132504104607889)) (node (lf 14966972619) (lf 7231844327605877866504) (lf 14966972619) (lf 14966972619)) (lf 8121147479))) (node (node (node (lf 1409359877) (lf 3162383) (lf 1409359877) (lf 1409359877)) (node (lf 10625612834976808763408) (lf 15435874315) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 103366039781530) (lf 1026926274868248640) (lf 103366039781530) (lf 103366039781530)) (node (lf 139652943790238) (lf 7305703363693911605260) (lf 139652943790238) (lf 139652943790238))) (node (node (lf 253969) (lf 3309887) (lf 253969) (lf 253969)) (node (lf 11745419427) (lf 7379472334386467536924) (lf 11745419427) (lf 11745419427)) (node (lf 5033730115) (lf 139646433149004) (lf 5033730115) (lf 5033730115)) (node (lf 1974503) (lf 8191102048734865047574) (lf 1974503) (lf 1974503))) (node (node (lf 29138736029715) (lf 3375473) (lf 29138736029715) (lf 29138736029715)) (node (lf 8707709974640019669132) (lf 7379517379178834346028) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13490495625) (lf 9371999957110039068772) (lf 13490495625) (lf 13490495625)) (node (lf 140203907735727) (lf 891813892429758502) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 87421711769747) (lf 12080021511) (lf 87421711769747) (lf 87421711769747)) (node (lf 1466515) (lf 8855419039062914973748) (lf 1466515) (lf 1466515)) (node (lf 131955422773448) (lf 7305703361494888349704) (lf 131955422773448) (lf 131955422773448)) (lf 25233924214))) (node (node (node (lf 11074183301) (lf 3490073) (lf 11074183301) (lf 11074183301)) (node (lf 2885984291) (lf 1144039658134208523) (lf 2885984291) (lf 2885984291)) (node (lf 69823350956079) (lf 128655746220096) (lf 69823350956079) (lf 69823350956079)) (node (lf 15772475619) (lf 8781559983183671934988) (lf 15772475619) (lf 15772475619))) (node (node (lf 1695883) (lf 3260743) (lf 1695883) (lf 1695883)) (node (lf 1368201) (lf 7379562406379015110684) (lf 1368201) (lf 1368201)) (node (lf 55530505183301) (lf 1117019159478976588) (lf 55530505183301) (lf 55530505183301)) (node (lf 1630363545428901930) (lf 7674755344256643710998) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 12147925125) (lf 3473785) (lf 12147925125) (lf 12147925125)) (node (lf 16040468655) (lf 981879282807177260) (lf 16040468655) (lf 16040468655)) (node (lf 981897982089117834) (lf 828739306377019400) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 202317723713616) (lf 936849889374634032) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 2214830101) (lf 105558217064455) (lf 2214830101) (lf 2214830101)) (node (lf 30239992635415) (lf 8633941017687197483062) (lf 30239992635415) (lf 30239992635415)) (node (lf 1728661) (lf 7674737322161552801800) (lf 1728661) (lf 1728661)) (lf 1720444884563509310))) (node (node (node (lf 79791760533807327459983364) (lf 3211559) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 29140078338083) (lf 9150359763266782461976) (lf 29140078338083) (lf 29140078338083)) (node (lf 12819292319) (lf 1117002666804346952) (lf 12819292319) (lf 12819292319)) (node (lf 15906676901) (lf 828759098391920660) (lf 15906676901) (lf 15906676901))) (node (node (lf 3288604689) (lf 3260753) (lf 3288604689) (lf 3288604689)) (node (lf 10994736874783047434250) (lf 10469605404) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 56630687948871) (lf 1144040757645852758) (lf 56630687948871) (lf 56630687948871)) (node (lf 1071985919098699946) (lf 7305676353091263610912) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 819738705199775878) (lf 9060401163) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 11216124826914795126800) (lf 9150611975841031946284) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1695823) (lf 6051207670890045292552) (lf 1695823) (lf 1695823)) (node (lf 974947) (lf 909835988728627270) (lf 974947) (lf 974947))) (node (node (lf 1302559) (lf 13422911560) (lf 1302559) (lf 1302559)) (node (lf 9076653869361651925158) (lf 1026920777310191670) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1794139) (lf 7453151215494289850380) (lf 1794139) (lf 1794139)) (lf 17249067249))))))
set_option maxRecDepth 524288 in
private def p38021 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d6215bc06b056d033e42280cea1f30c4c87bc051020a414a87ac1170b2e03b2879c11721e316640765079a0f202aa1c4c38901d943be3ae85b8a1db025c84350eb91b2209a40dc0670132206c86150e98d7e170a873c86311b5431e03390c6a1cb104c1ff50e380e614bc352850ea1c314dc2e150df9296249a85dc4c12175416682c80cea05f0d3481750db822e436a86ec8db11db259c47650db813e0d64076483f80ce033c41f8965104e020400390b4a1ab0e64076505b8226094246ec0cf20b605ca421c0cf107e210c4b28955104e237486a85008acf02842b350d980e60d6c07650d78a3616da867c20b012a433a86ac0090101434e2478adea1a30f8481f50cf824a43361f09086a19700f405550c990562232863c3811fce40ba861c58100ce130486150c580ce430e28c8502a06f40dc06748499092033a860c7d908d942fe067883f12ca209c04050bd80ce062c0b950bb8db2155285cc82b11f942de41f80cea16b40c415b50b382ba178a4a5c96912961e22858c0fb205942b603390ac913f20ac44f50af81f202160338084a15b010403e50ab831603e41a3903ea153019c8275067891e0e0281fc06720ce244c44282b50026001c81f506780ce20bc42d9066a0b3416415d48bd927222f2820c0cf208208fa853c85710c9411600c80cf208a203a448c9131121429607585c6a14701c4112817c91ab255446a48e39182238a83cd079019d210642080cea08f033c82381b89f83033c2de8fc1107d428684d8496a13f019c07880a700fe4276415883685f7025c17d507f9202230441e433181360424198907ea137256c4634817902e240284cc913102924264b48908a12f14bc2e1495b92ba256a423c847019d425681183c4a12722bc46689631f4925ae4b6896b204d42462cd80eca11f169c3205055820a4152846c0cf208a222a444c9651111422e132868f057922064aa8880a11321c4415c9551055420e0359082a10f01a4067905b02e9421681187c0834f014c0d35083807e01f241ac967106940ae815837e8173026c05c50819f56246283fc05b016941f64b3888aa0b3416444040b9821602e2837c06b20dd158e0508562a0f708040eb80cf015241e641f8965106541de07a831b06fd415604d8051016921f6028805303f5206e4718817819e206c424480d90fa22144068817104e238482a50759086033a82ad055010141ce4aa88dca0e3221448988e0a0df099415b506d862602e2835c4c10bd6141a834c11504ad419e03e800502e14196053837d20c720d4830c9671139417e050905d8b2a03b282bd057019d215e4aa8856a0b7215c82cc9551085415e4228fdd02e1228e40b88a2a0ab00242815053813602e2429c96510a54146034804101f2062c827c07d128b033c4a2882690cf24e4433504d813602da81dd03b10f9412e1048170a093259443e486392ce218a46cc96511b1411e431904592ce2102821c86d047140de81b8846a0832514436485990b224e4441503f82e201f481ec85320772594413486f90de40e64b3884c9fa301447e84fd381423f4a81bc2b5206b205c442503392de24be4b4892ea06322140678817108d40be13282b4a05b0df4815c0cf113625164b2883e903f207c4a24fad8b46191245cc79b1f59208e3ff87390fe909d641188b884e709cc13a8796878704f413e83c2904b20944b550298f3a1efa813c79b0fbd40963e183c720472564453c969114d20764ad881d118e1242481c903104b20944ab87c2a0430db4248501f8f5213ec2f8501d875e0f4a80dc13d078d40663cd87c2a02f09bc01c50158f4e1f7a211c44902a2108a458c96d1161108e1d8842307a5404e123815303ed40462229010915322a4249881d118d404620f900ca01f0e941e3500d8762055c1e94f938e2e13ec7c9500b82da0f9a4a6c94d0f11217e3d787f49043208442f5009903a22d41f3500792da240a802c43b087a0ef4188439f92ba22a21c6c39f071a03b2801c7690fa9400601980350cd13ffe13c836506213ff60b685f29ff70dec11a84969ff30d8418848d189c20064468896510153fde3ed875f0b9325ac4b6893e8b7f16fc06c85c89feb1e9c22e83e484db09b4135843e9fe710ec21f809f04d60d8c1884ff188ea10ea7f7c3cd025a05827dec4cd1f793fb6050859d099a159a7f5c41908960f427f4c12902c13f9e43e896511353f96223843e9fc7200422687d49fc3036407482508a1301d428441a780de04340d3808e9fbf237c7eec93910b13f6e34b86a10f2d3f6622283b107a13f5e06f80e5007109be136826f0f2d3f5603a859d0a113f4e2cf85669fa301bc08a81af0a86023a7e7c5a701d93f362cc8fcb843618f27e4c10d00de06bc29e808e921b2594486425981a6038412a425384b203541294fc78b32171a7e2c0e704a93f0e2db88d91f83259447c4fbf86be1d5a7dec0a10b3a157a7ddc21b04a118fe05084c71f7518ee31f80e90c7514e603781110a72023a7ddc5950abd3ee6154829500713ede22a87d49f6b113c3ea4fb38f8219c47d8c959123725a448d4faf8f2a1e3410e821f08013eb63e087dd12ae3eae4b6896a9f531e7c3e14fa7827207427d2c7a10f853e8e2ea85d700713e863e1878107893e7e1bb87669f3b09c41b082ce9f370ddc18e4f998b62334a7cbc4fb0a39) (ReplayFast.packedGroup 6 0x475e04d810701d9475626285270a11437e86f8692a3a7042c8e8c05d2099473e28190eb0101473610d811521e13f7e03485eb12a23f7c0ba51cb83ba029a8e4c65f0ded471e1a4848f238b211c25b8466a387010c28b8503238343ac03f4e599cbe1a3c72c5111826244428dfc6111f4d46f60be8413030546ee10783e102e146e6340853b09dd46de07b80490aee02aa8adc70322b546d64138080a35701748295037812a01ac1a9820b206d446610b91aa8d5b199c88c46a78d4e1ab43cb51b38ba6186a8d8c6690f2d46be0738256a35b0d741d051ab893e095a8d4c4d1099e1e5a8d3c21704ad411e04b834f208d423604b834f211940ee81d82b6894f12b425387d4a34b150c2e351a38a5a143a8d0c52d0a11467e39e87f2a33b0694851519b84ba42b48ccd03b0569465e1d783d0a32b14cc04751938b4614428c8c585122d463e038822301d9463602c9052a31700f428d857700fe462684e80a8a30f08940bd5185833e093a3c4c78904ea0f9a8c1c75b0e55460600d904ca2ff1c0439986faa2d7122c224916aa2fb0e3c82a50fd80e243f28bdc0f1007a01f28bcc35120e945de2ff81bca2eb1dec2e35173824a06e28b8c84b028945be10581b8a2db122c8b5c3b7087d45a623980eca2cf0d7411390f2a2cb089c7e751638cbe1bf28b0c4bd0a01457e39a80eca2bb04a40c15091844601c4848514382fa00d428448cf8b4e450a261c4c3119d3f3e1b58fcea2b7196437e51598e021bf28abd0890471450e3f89142a2ab15dc05451538b2e14228a8c3c5114e2314248481382e63f74409514da29645328a7c5970b81453608385c2a2971de43bb87d4a293186c3225139868a44e48415147806e13ba89cd139104d45162f58174a087245c821514386d61d5a8a0c033055544fe2628510a273099489c513d84de0aaa89dc82b010144e644482fea26f1694262850aa26b074c0a25133820e095a898d083109b00fc426512f90322292896c219093a095a895c4bd0a0544a624e91278362095a892c70506710cee094817a866f0cec3e98336a24723e42db51018fe20dac24550f58432095a485c10720a5241e483890aa1af20ac04250cf905601f2865c84d00f9431e382833ca18b232c24944c9899613243cb50bd841a245a3f3c36b0fce122a85dc8b1114942de1a3906581ea011c18d9064a16b04542e050ab8a62143a202c18b209502de02c80b687fb0ff43c78404a13f41c4281508b87b20994817887f20fa0bfa83dc1d304a541960499064a0f3024c83c506b80d642d282cc06b20b1419e079907a9037162440d5051868e431a406c06d101925b6101905092d303f486b49678b0a16f24b2c34920cd257604c90ba92ab0d4c867495380da422a4a8c58b20d5253e049909e929b080c880494980ea43d24a3c203217924f610190aa9277160c86249358126432a040c067010101f6033807c8107019c041407f80ce01fa0dcc09503710ad603582b48157024c05540af812602ba17ec09705f906ee04a81ba837b02540de450380da140a053c093014d154604c85508a0301b4280450780da141a282c06d0a090ae603582b8857b01ac15e42bb80d60aea0bac06902e905ce034817282e301a40b8454f8132153a2a9c0990aa502a604980a8815b024c05642ff812e0bfa2aac0990aa924ce4ae894c92532574494490592ba241245ac95d116924764ae891c91ef25a447b489592d22252435c96910d520464aa8810909f2554427491792ca42da405c965101523ae4b28934919b259447548cb919a232a457c8cd115d241e48b890691d3245c47444c3928e130a496c947126524ae4a3892a91cf251c473491f928e247a40cc96d103124964b6892c918325b449246259182189249cc8c11279245646089149203230448048d79182235a489c913127521ee489887a922324e44884873927221ca407c967101d234e4b388d290f3259c43c478992a61e22485c9510f11233e4a78788903325243c4462592161892261c8cf0985006640c8018902b205400c481390260062408c8110031203e40780189017202c00c512184160d3c233502f80d640ba825c12500d2412a88dc2012235438e2cb90e2a01b11148064fff813e3ffa7fcc09f1ff13fbe02f8feea23f04547e3455f8142157a05ec09b0179158605085608acb02842b242cf80e60b3a188c09f0621142e03a850a82f701c40bd418180e206020c1c0710305023e037808e816b026c05a40bb813602ea0bfc07102fd05f6038817c9f4f02747d341d1813a0742286c0750a19143e03a850e9fab13347ea4fc980ae3f227cec0731f3902de0f780b6a1230dac848484d9052259c4268144a23b01c410b819f02f5446e04a811f03aa06e288cc6650071445e40487d491330c8c45589471131445602c904ca10703ec8415113889a0ce2888c071042e06740bd510f891a095a886c34901fe123c1be506182661102445d0611115442e0288105209902de04d8107016d41b604d906ca2131dbc2e3451180ea1442883c85711754416223843ca2071ccc45fc7ff0ff112de48988be895f12dc3e884ae91eb230447a486192ca2182818d0310579426604980f50636011c0534885803242644425101823a061c0b850ff813a088487950fd842e03b287dc1770275423684682fe8a73015c29c484586ca)) (q (ReplayFast.packedGroup 6 0xa0c33b53718cfa13ba9b7c0e101a6061412b934ea6db1c042b0536392fe23724c1c0e101a601bc4c193630f9a4d942fd825726da146428a8dc70bc24d3c4c4536d8bf61f344c28988a6d74d846e451cf802e001c8e75363a6c617ec4c45369808601fc27188d310514d9e0378dc69ae701d46b985190a363a426b9c07500de35d428a8d72a69f01c4037934ea6c701c43e6807326c611bc1fe53638f9a260c9b193650a32146c03a80711d9e3dd40c485e11d114d962fb89faa6c71f344ea8a1700e201bc0b68d8482cb05a40b29044a6c3146428d8f74a6bf209c46c8500a6bb1c2c7f1535b8a323e0a9acc70b0fa94d5e85688270566245a8a8c3a522a1470e25e91c2a6ab44bc1e25353a43248c29a3c8d309c13fde3d187171fed260e07280e11306190c9a3534fa69a4d3c6b7807100de4d460c38d84a69f01c49a6806f1b394d369a6818b031a399a9a6ce6d03123a8a9a5c2bd10b205d29a4c1891da14d1e3e685f726823e229a2c18b1e194d0e07080d304ae113c128534181ca034c2e0533f81c2034c12b8251089e03948a585c6a67b109c12b533b9b9e3b4c0c48e8ca6730edc201533788ba405499ac4912667232c4ba5331914e0f1a996c18b031a39aa4c1c7cd130527de22287d4939b11d422184b4932301cc0388481076e101a4c1c6d10bf6039407080d300ea01c403786c10d9a171c7688f811b9a260c99881891d1617847bc82570a2e4cb44fb816d1399261603a807100de3b3c6e4818b1e11260e4c8898309f62612998c07100de3b446e6818b1e154cbe07280d322114cb6039807108ee0ff2995c82d11be1464280800900fd4ca61a3906a901b203415b53278f221e5413d5325876e4c8e223843aa64308740d1817ca63f097498ec355056d4c6e2db913ba27623f298cc051020a023a98bc5810ad24c562a784e12627235447753119fae142a987c5a50a15467e3ff919ea61b03a406c81a104ad4c2e06c80d70fe21d62984c4c70abd4c1e3db87f4a60b0d2c07a9074a60718240de5301812e02546dc92ff886a3662860c21306ae430297ec209024a05d297dc0690422211a252c49d094a10e297cc4d50f2d065e0cb817ca5ef184c7de52f5869a0af28fbd1f70f894bce2d086ef09aa1582978c925114948ce2219232a5df01c40be802d01d94bb64ac891b0cdd4bae22187d48e731ce4974c7b50fe54b9e3c283c8a5cb192c33752ad8f6e11dc95652e389be19ba970c21924b54b7e3e9918d83f246340fb52dd876a05341ea52db8e22194436d52d988ba124a96bc05d0179458e050809f22c54b5625892d386da1d82968cf7d1ba2145c7c252cf9b563cf428b8f3ea59b3cc47a086d91e8d4b2e48e8942a593192c3389219a432248a963c09b013e1c2c152833ea07740ec04048238f6a208a71bc31b1c6d4b162d8875ea587028404e8618a5833eac3ee52bf8dfa1bfc3808756a57b1c3c3ee52bb923e22aa95cc3a502820f1a95bc09b013a07ea849d093078d4ad62c6872d1226211a959c64b0ce14ac63d6900aa55f028404e91b2a55b20043fb46958d2a1e5a955c81f0ebd4aa63828fe2a54f1c2419e52a38f424a8a952d00912e14a7e94f83e6a5470f9c950c7c3253f09d44b1529d807a01fc84e8934a5370f1c85d83e6a533026c04e81f8a52f24cc4b8522d889a48b23b1c36d0ec509e613b82790f2d4a563cb8279087d4a4e04b8345108d02e605c8455209943762c484c10a0e43742aa529180d60974405528f8b1a13043478506a51b049446e528b8132162c48b528986a6084c83a528782120c9c82952858daa0c42941c7a30fb94a06089821901d949fe089927d843603b293dc5a50a1d49e624988c5118e229c93bc95b1f4149d602a808e92d725ac4ab52738c963eca938c6771f633ec43e046758c9619d2937c56d0ad237ea936c76124d7207c4af5269a3ee3e9260cc6490ca230628e0d1c10a01499e2af86fea4cb04540838e00a4c70c5417d5261807a15b4054525f8c12153a8b9c20922e5433e8678836a4bb03f42c088dca4b7027c1b180eca4b304740928deaa4af414c38485c4a4ab144c2e05253901e20a246ec06911b9429e10481b9214e05ca864d0c905f5494618b924f84ca0bea926c10d035e023a925c66124931ee43cb524781b2035c3f8875491170d141be888b05f549161a2825f062a0bf2921c75d0701490610e8131030548fe2d1850ea43b167490e523d875e114c1e9523b8dba48e622b82f7087148de219916aa46b0ccc0849052a46711bc1db8438a4631924338522f8d26230448c522d871e12e2915c42107a548a60a883d2a44f0a5c1e85225900a1f52911c7130fb948861b1848aa43f1c043ea521d899a142a90dc8030fa9486645783c4a42f0ec421f52158ba6178a909c1c903f548461d2845d07cd483e22587d4a41b112c1e94893924a224a905c3091fc91b7e38986dea413196437b5207900e0e7425c5205900e1f52901c65d0cb600e2900c5d30c2947fe23a84b0a3fb026404b86dea1ab0e1c86a51fb888e1f528fcc7c323ef426c24951f588921f528f9c15d07a947c61bb8320a3df174c8f6c1c90c2d47ae18486f8a3d30c2421c51e784d60c428f2c099012e476a8f1c95b126147861c784b0a3bf1fbc21d51dd92b61f0a8edc64b0dc1476603588e120e640d483a800f056d) (q (ReplayFast.packedGroup 6 0x362c101811d030e05cc42a907d00e636bc1a6924e9b2f034c00d80b5062601cc03a806f1b5e0c9c6df834701fe0dfa6b4c1dd1ad135ce04b8265101d35a607980a88bdb01d403780711b16047428993a7224e01bc03a80711b1612746ea820f00e636bc2548dbf068e0f842f681031ad2421c4aa80931b2e07a46b14d69836201bc03a85810b5e3774524936d240917b60d880e101a609422f3c84f10c9148626c92148853111c05a42698f22178a00cd38900de01d403d8dc91ad210a403780751bbe01ec6e48d6900e2362c0d88da11ae616142f385ed020204740398daf149e148402687bf12ae099c134898100ca1d6c00c86c7146d006626f84db0b76240400c4d7380ea01bc03d813d01ca03846f089830c7a293c2e9879f0bc61364290c7bf216e14826b4c06f00ea01c46c5851301c2034c2fe8d69267a36826b4c187131101ee28980e501a6170403d8d6900ea01bc6b98dc91b8e14546e64d9f80ea01bc6cf8da30a2a36826b9c07b1ad239b46b94dbd8a2a36c26b0cd670a2a35826c4cdbd0a2a37026bbc07100de362428a8d8c9ae701bc6b98d769cd749ac3af407b81ca01ec069925480f739bc28d807b0a2601d47c08e95035a39aa749c3e112793a460c58e7da2ae01f273dc82700f939d618d80aa9cdf01ec6b480751eea3a44736c7cd035a4e924bfc95f0f8901ee289807b12fe39ae3e685fc9aeb0f6482c497f8a3235a428980e501a601d4735407b8a2635a428b85191aea06140d685190a2e35a403d851301ca034c03a807300e24e347668f3d0b8625fc3bd8f5a9cd717049c64d75a6823a4a6b4c5130bc235d4736807b01ca034c038806f1cde06142e08e6b1e2a35a2735c07300e214647358e7d12fe4e5a737ce6d0f9a4e92734c44507a9205e40b85ba9aeb39b403d80752712178474a807500de35d473d858500e239a4289802b003643a473784ef0d0226044b68e74a1d31f3428981b10bf9421612e82b49d0307a48264e7b80e601d473d834705de3a02818c7170d21407e38b845d25053e3e85b851c9cdb3e3c037851300f60394069807500e601c42f08d6f1d12399c73c858f042217ac80f8e6d0b8e4cfc3bd818512fe39fa80fc0731cf201c4733806f1ade039406980650452062c0da89771e5a45d473f4f8f80ea01bc2f08f659ade3a2428c8e8a92ff163c03282110bd625fc796c0fb068e245c46e8827000a01f278ac5eb142d3c4e132906a9daf0a0c1e592bb0ced3a6e1a6906e92d725ac80c4e8fa6e21f52741c7a11cab42148074dd98e821fd26bcc1c9076e10ea4c8c7b71321261678585191e1117be78985191e29055e8ab90ac80f701ec0ab8a3d09f6285a0abc5ef0bc217bc03d81570a260394069806f130a371c28a90e91b9926164c1851326f617ba0abc5e10a2e146428980e501a601d403886bf0b8e4e3476c81ad1312062c72a82e91e5901ee6ec85ef1d06260c527851301ca034c03a807300e201ec0d681a902ae4d849c68f3f1d9e3c2450b89c10b8e1dec3cf8f5d0f7e35e449e407b80f628dc3638989130a260c527851301ca034c2e38a490f8a257c40f901f04d33a3c524407b9312261403d8983149e260428980e501c2034c03a807300e23a6c2e38a490f8a25644af891b103e407c28d85af1e923b5c33782ef031619241348f651e264ca412b820f093a3e3a80fc0e101a601d403980711db63d343b3818b05d23c5c9d0825104ae074c0f7848d2745261603a93612722261274dc983149e1afc51e879d0c921efc4ac891b25c6282a74cc45513613766741807500de376474c8a3709be282a74cc07500de144c07280d30d8e171c5248ddf1d1f16c45054e838bc217ba6bcc959114e403a2f7c51300ea00ac00d85ef1af23a546b98e71941613bc2d886c7149135e62f785ab0a26039406985c70d7e28f44c18a4f0f3a1efc4af895711ce401c28e84d90bc6172c80f8a168bdf17bc28c851326823a6428c80e101a601cc0388e6b1d1639f46bc8989031639c412b849d081a3a3c73bc3e113a935e673b842505de3a6c7414d71a07a251a2f7c5130bde4dfa6b6c6132611099e1348267103135ae3df881912ad17be0378d6f0bde06c46b545ef80e201bc6b4820300e635b46bc851301ca038403a80651306260450b86430c7a293c27d85e90bde13dc2e98a3d0bc61ed49a08d7702021efc4ac891b27521e5c35a83a30fe2252c6b8826906a60f8481853a989b2191c33c866f146d4e9e9a08ddea74b144c2fe50b791d22582833c2ef1b813d9e04a90669cab17849a081ad01c2034c0398f151e96449c12884a903de3d9c24681d3216e39529d1d0b71cb54e8603a93411e5d4e7e476887ea73b0d4c868539b900e4baa902d127268648129ccc8a7079539de1748e769d3701cc73e834701f609740388e6b01c2449c738932d040624f485690d107b2209c747904922020adc3478e9aa24f03840699126a72f0bbc741539583624d0a9c9c03d209d4e4628980750bc24cfc9c6538f9d9a062c783538d9f024e2e28b8f78a713144c9a0518181a64602770d3891dc2076c711538983ba075470d53878cfa1f529c2c07500e23a940c48e6ea707192c97687c4a7031e6c3ed537f930617f29bec25d26514dee0d685fca6db0394015936ca6f313042a7528d84124a329bbc8a707894dd6324866ea6e7) (ReplayFast.packedGroup 6 0xf8c1a380ff0406061403d80d300ca006c4bb85151ba625e411c81d303aa02d46ca8313086a36d4132898385f62244949497984060474037806509ee025c04a8db5086a36524bbc1b11b3e123c1f1834701fe080c0c2811d00de01946ed8dd7097a01344bb88411ae636e443d806f03aa4bfa4bbc06f260121ee08e887a91d700641ef83e300de129c6c48347028e06c46cf80ff0406061403d811d00ca024c0ee84f7047121ee48b917090a301bc07280e10b22163c6f38de50bdf1fc432144f790e221b442b891709ee05ca253c2ef028d0f8e039806f1b7a36b21efd389003201ec01f8147036206141f180f907be01f401f811d1b410f7e174811d07be03e428c80e501c201cc71a8e2b215a209c4299049109a251c8dd8e6109f6394c321931f0fe2398a1efc0f9007e01f40ee83de87c7144c28b8519007e047403a807300ca17bc77d84a71c4e024c07882e91de609741f190ad09e6494a253c4a705d23bca253c0731df600fc42843e384ba024c07890ad104e214c824929102e613d406482b684b31ffc3ea414780f6051c03780190a2601c412c8d850a324d049a4425980f6051c0c4825900de01ec09e8147269e061400c851326ce145499f8dcc84b3051c03d813d26de144c015801b09de19f4039806f028e01ec0c48dab027a4d3c0c2807126861f5425183fd1cee37120a3c06f028e144c03d80711b0a04749c48dcd0032160c28a8dc707c608442f589771b7623ac42a903910f600ac00d84ef0cfa1a042538da9009605140e9825892ef01bc0388d8500e636ac1a3810326c50f8e0a3806f00324e246e685151b8e01cc6d5807500e2373c4c18a4f07c627541fe845712d6294c3f887ef1ba2100c34787930d6a28f21f1c983149e01bc6e780711b0a01cc6d5807507c20f8c6e2896b0f7e294c4ac87f10fde246c6e8868f147a4ea435a48eb828e01bc00c93891b9a14546e3807b00e2361408e80731b5601d48dd8dc5109a373c4c18a4f12d6294c3f887ef1ba21a3c51e86b50f264ea4201891f13aa257c1f187be90f701bc03d8071027a06d44c44147828e03e407d80f100321464289887b1ebe38f46b18f0090f7144c07280d322ea144c03a80190a324e340a380f11c9201ec0388ed1023a01cc7a1803f05ca3ca4428c25d01a600ac00d84ef20a6365c335831310a20cc643d8288828f01ec01f807d104e214c41480190a3201ec0398071028e0cc49c48ed11e8604748dd8f6f00f6006428c80711da204742899039007e00ac00d84ef0cfa05140e9825909464baa198d38900de01ec09e8071036a25dc41388531052006428c803f00e601947858ed11e862534101811d02e613cc27b8331101d213610885eb02e50cc61578916828f006428b80731e7a14647bc882f1146209c47590490a26039407180d300ea01bc01485c7265e1d6c3bd92d11eb61644347834b06fe41bc3958313250a3d4a00cc019109a01d4289807b00e23b3c0c493411f0203f408e80731e7e01940a38f83042216144bc83311eba0d1c8418827122e025c04a8f55086a3ba2198c84d003201ec03880751d9e062408e8513007e0cc49a08f8101fa051c7c182110b0a25e407080d3093e09540e990ca92f301c403a8ecf00e63cfc03283fd1eda0d4c1f0897920ad051e4268075066201c476780731e7e189c4c18a4f028e36dc22b83e107fa27526dbc0751eba08a47b6849f13ce125484d87c4828f006403d807100ea213476781890a2600fc19893411f02189c4c18a4f01fa04740398f3f04520394070806f06da0d1c8418827105220bc17a88532072228c13e91bb1eda051c32192790fe2490c7c24da1905240e46cbc0d3003644d48264d6381ca034c00d80b92299240e18d80a6909b43a419845ed86ee125a261c1f30fa90cc603a83311e12130c1778f028a9b034c00d9052898701ec03a807106623a9408e80731dee04f400c938521060d1c413888910a646ec78884c30a9a388c770843524a23bfa2a6c07b00320cc42f684c380ea01c4752811d027a4e1403991311ded0cc603d8019007e01d40398071031a0cc4261854d0192080c1028ecf1d763b14841882710521f348249039028a004c09082b52546293a2a6c01900f6063407c803f1cf9130e198801901f201ec01f807500e20bbc4818ece87bf04740c6884c86634e2400c807b031a03e4069807500e601c400d81d303ba07541ef8f4d1db6396c7778203016a0c4c2618331064e3cbc7ab90ad04ba0d3486444c380e201d476d80731e9a3da46cb908321a2209c7c88889086a493c7ab43df80f607740e9807501a601c400d83df209a38421efc1d300f6077403a80d300e6006c1ef904d1c610f7e101807b023a074c00c851b1ac607740c680f9007e01d403291811c8a0bbc71f8d97210624f4868882710520f8c1ef8e4f10a610d44a38e39012e44e46b989170b9e153432a84c29b2f01d41a38353069a3d8c21a8f509ac7074c03a80d300364134770490384063a42214c9030be107b6069801b03da10a22f6c1d323010066037807500e2362c03d8dc9003217b46d08203023a061c0b9885710e2144c9a08ddf020208e40e981dd1ac60404037807500e2362c101811d030e05cc42d88a31fba01cc6d780d300ca006c05a83131baa36dc6cb83270b5e36fc4c08347019d3756037807500e2)))) (q (q (ReplayFast.packedGroup 6 0x73c30b52898f1e38aa942c4810f6e1fda940c3b7249549e6266859d0ac143168628974a4af0a6c19c4fcf898e3f3a8b6c1d122d936d66da87f6a4ab0edc23f8438a4a33f9421c821f03a1493e00c89faa12b0e9484a524384622a8a657c44d195d423684687c2a45f1e143705229838a07ea7cac7211f29408e81187c4a41305b495150fb829243ea902c0e90915473e38986291049472e20683fca37f113491251b992622474972518b8ffa3d4a502c0191409460622e9268a2eb115c1f25171874a0f22850d0a10f8545563d3845d0fb9090e12180eca29b07040fc5135890244d289cc6510f3a35aa89ac7b70ff544c63da86570d6944663da86b49b1b1e746c692da9ff3429c7fc8970a2031c5c45c50e98802434610e813103a1432e84a87c49eab11d47aa50c98b421d5285bc95b0f893e563148f94a14f1e8c38b87da9f2b13ec7ca4cab8e261c84655508da7322562841c62919e141be1ca83409eab20047aa506d89f61a42833c713104941461358684995f0e3c1a04ca9995232ba823c713117140c649689730fb93ffe15386849ff3256c80c4ff18e2e4a0a7efc21501d91d3e1cb874e9f9f0a6c3424f918dbe3da68f190289ec71e6c7d94f57a3c61b7a7aac7f90fee1ed46b94f538f5e1fda7a8c21504a93cbe3c383c69e2b0d943aa4f1181fa4c6a781c06323713bfe10590469de7082c846490381fe240a777c7a320613b8607e932a9d9312fc98b4ebd81264c1274fc06b25113a661088fde903703f440d4e9181f641424bdc09b12f5051e38281469d1f044c88c4e75808e39d273ec20d260539de08592569ce303dc8aa4e6f86ba4a02736c21b0c85398e09290a69cc301148e54e5381ee462a4b3c10112cd259607f896492bb16244ae495386a2254a4a8c06d12a1253e01e894e8a9f16042a743df84420f7a727c22109ed38fe22992289ad301146b44197842e065a71cc131264138d622e90149c63089c88040b9821602e249ac0f1126938ae2218ff09b2f20046cb4d9587623652713c7032411388e22892c68e731ffc39c4e15844246fa708c6f11ffd217e3fe885e9bc726743118a0c9127378c0498097136628e44498a449bcf1bb41978ddd9b7a37748294de58ac615842e984c70bc5378e4d982831471377e2b1856109a647b26eec02100460c4407585609bb71f3c3f987f90f1a10d430b4dd78d1e20326eac1c90c31374e3e98dc1839236fe30b8795087d36f606b80d9062200dc2b04db98b4e0d940764db78b4647526dac78f08713686141832291270c8c44991e49b3f0edc1ff4d998efe1efa6cbc477260d365622284389b1b478c3e14d8983164e726c1c76724d61f126bfc795080535ee81e807e9aef0ec4222843a9ae716841b286f30ea520368e7880c9acf169c11387f10c81358e13292f49ac31ea43cf87a51a99355e6548cad0e2232c2654c7170e2632a2505c43f064a3fca4bdc06f020a3f3a4bcc1a30a864c624bbc25d06a60ad24a6c5d30c2d21ee3cb84c910a3198c01c48258f3620923a8c4c522a51d3e403877c8a9f12fc2b4854e8a9b122c221843e89eb1a7498744a782221514047427184e23fe21efc59f0c2619020f6c74f01d61d420a3c309067102d632492310e2e48ba03dc0570a7e023a015c79d0c924bb43e0401b8d1e4c7200cc07100de02d40a380190a2600ac00d81ed00f6129c6be934107be3a3c42844a780e2144c07280d30056006c28c85c110a2129c753407b816a051c00c807b09ea144c0c680f90a3200fc03880e501a601cc015801b0b82214475e84ef0cd61a041778eb11d9209748568829106a21e4481828920da385227ac06f016a01c400c938910a23634289802b003639c20f6c147272a01c403780b5003201ec27a8d7d00de02d4038814700f60ba46bf82ef1b0621ec6ab81ed0a9a35ec22a81d5133521ee03d81dd06363a644cd44f5a72a01c409e803f0a324e241748eb11d4e4cb407c90ad104e20a441a887b209201c40398ebd04ba0d1c15b84f5120638540f68e9f012a047c948490383ba240a43dc2ef1d9121460388d770a2e146476c40b5828e1f3405a93a49097185c2b34825904a1f6a255c87f0569129e74783df8956449a157c1df047102d603d8019028e0f7c05a84a7055e144c015801b142e13ec51e8a0b0b6213bc35b8a48855f144c015801b09de06c40c2811d00e601bc0328851012601149c48de31b62368c2c484c104060774079814510f6212c429880b055e2532428c51326822142475c5ff0c7921460d8806f1b46359c833820300de378c2c4809900e636c40c2811d00ca03fc1a383e320ae17ac1f08de51bae039407080d3003618f432187e90bba186c82981ed26b1129e05a83df028e06c40c2807b023a006409e851301ca034c039806f0056006c9a084ef0abe23ac6d88da30406129c6e08851068e03fc6b39053209a11540fb86131bca163c2f5936291d7006450585b1142e292427d86b71479214602285ff023a368c10181dd028a212c4298861109a06ec6f286131b3113de30981d087c7080c07f88dc816b4e2400c83df07c601bc2538d89068e051c0d88d9f01fe080c0c2807b023a019405a823f09ee10944bd40b580de0f7c25380191b12051c0d88d9f091e02d42c188511bad02d603783df094e00646c481470362367c24788eb1ac2) (ReplayFast.packedGroup 6 0x15bc76c537b96d60ddc955937b180d4aae5b5837719d21e9420b8457266a1f727c8c95f0b624aaa72bc6c716d6341c389940927be1e6c6608ce91cae301c1d28f91027a0f1c45793fb92c63ea27c8c3a50bc6172c3e189591296194435e8d029caf341c38992f5246607040e282f704e24fec3c687b90bc607b468181eb1f2215cc2b78e56a7f711bc1db84071b3e103c0be537f8cfa489299bd3e926fe1b1c9fd87130c3e4f8465b86290f4a17343ed8971266e4f7c9b78bef074a24cc32886b919994cde65b87a50fb625d44658b6106ee124499b8457082e2fba9bfc6c708924fec30f871316c2406445c940712b2502c22b8315114e0bdc9bf83c4a8171c4c4ac8957125e3eac36f8603270150261bb9407a4da40629ffc7170ebd4fbe30f8ccc8c03112405086010b3e0f7c32093d581ce089c802460187821802735ce6b20314dee8aa845d2669406e17b93d49187406c2f14601a7de224c8f788c326f63fb42a493fd27fe158c9eb85950b421ae42fb9403074a1e9c3008ce91982340c6448f938b623e4a300c61f0c0233329ffd1ef0aca134c26385e302a61b2c2fe4601a5b619449c289310c0224ca9bdd2330ac64dec2b248c3a3de230c9a0cb6b1c83187c5b048c3a3de15249ff8e4127be0ddca0393d711861174a0148c389222314461892f1f564d049eb540786ee501c20bc7b3076e112421c843b04e207040e28416a80f152422b8491118a230c35c892f1f564b6c6948cf10e261e943ee54058892225c4638491092e115c114843903fa0bdc0518320a807301ca00c61f17dd4d0638986db0efe1f72720c54927c2158c2b293d727be1e6c07580d90b42008c26984c70e260ddc82983a10bc64d04720813d063242329ffd1ef27fb341c9fdc61f19a14fe61db848108754fde17b93f5876e120421c487b8f6a21ea9f9c039077a21ea9f8c2830f364dda9f7d3e923de336a9b8c4c70ac94c6e3fe931a9eab110c7aa880126e145461bb828322a1408e81183caa7db0fdc22053eb84e243929bbd0191f6625643c29376a4330a0c93893730f0248629f2c1e703a1224e44993e527d3341430f8ccea7cf34143108b18a7cb47bc4498cdaa7c71c248fd4cdb999e188c58c438b87160bd2449c6cd1125105e2038d9f082e05f2449ccdb11264f866848cd38c3e334a9e9c1eb08794f0e0a985fca7731ee43318796a66318a467b52c79a12188458e489399b6224c92acbad0c3e2ee28cfc6bf17853da613884389bbf0edc6ef812b087d395621f843b06c60c426edcad30c422ee2449ccdb1126158c2ca85a10e9e49542b280370ac603ac2ca85a10e9e0c4491984c709a61b1c2f1813d0e9e376c9eb879b211a1f0c1418959114e0f1c1d28b429bb734843cd8e551815224e66d93d30ac6159426984c711261ffc942919f0b4222fc22b87990a92376c22482590e124f7c2f1813d0f8642349a0895912c6229c46583c709220e9418a8b429bb72b9496387090e0e4f0a449ccdb0aca131c269856301d203ac9e9854927c2376c9ef85e3027a224c38493310f364f5a449c64b0cd6224c9eb879b1ed242349dc828316864a045ba53d799aa187c6854ddb8cd600d49eb93c305ee111c6ed53e199b64f729efcc3d0c3e3142998c5e3027a11249a0908d05ee09f4998833ea7bb1b1c9edcccb27b3187c68053d7a75e1e6c9a0c5e3027a1f0c9a08958a66311242f1813d03d61f0c21f895907464cc29e9ccdb27a54f5622b843ca7a718849e8c62319814f3e3148ceea79b1e4c21c53cb89b2178a9e4c62319cd4f1626c9388a76701842774cdb8d8e336a9d6c79b0f3a338266dd1ef275a4eea592cb250c46336a9d6d3b323de4f149d653c788264bc29e2d3c527874ec432593c3158d4f169d8864b0c462d849e1c2831f661e0486553c189f605b476753bf89b24ef609e85e2a76747bc9d993bb963a188c66953b988ba0e947d29181254625644ab89630406229c49788b111964c0c36d8ff509221c9c9dbc0ff26f94ed661e862315c94ece38491fb0ffe47bc2a493af1ed24ecc31186bf162d4ece35f8ccca763332c3118b14a75f33543118b1ea75b47bc9d5cbad0c462b4a9d4c5d3274f018c9d2c05f0bc54e8e39092ff20664a0a9d0c3b70f661e5a828d05106211d3e384874ea58f4b1c9cbc36d103b20743e05395891610e29c8c3b708814e3622e9150a7133ec49724f699ed24bfa9c2d2ff20664e1292ac7ff088611d43fc8db50b421cfc92a8566a0a3197482853858e421e8c3ed4d6b874a35aa978c2c925e14dfe1d18438a6f703ac92ac037062145b601983109bbf0edc21f925503a1376e0e8916d0879374e6e98ddf0b42376a9b8c4751b694dbe1db923308de1ecc208827107fd4db63d9841107fd4d3e27d934ea6cf073424286170f1a1fda9a7d34f0f854d8e4608956a69f257c4958690a69319243ce8fb2a6870e943d58818a683229c497922f078d4cfe328872120d9408622b90209247248c48f88af12be3e8299ec39d09614cbe95d83caa65b1ee4201532b8506425684a8fa4a64309c46cf531d8592439298dc7af0fe54c5e02d80bca60b0a0c981c3a5078937062248dc0a5f3134c97c53018886489297fc6510e421b6a97ac443076e11bc21d52f18f72367a976c05b2099313e3cf8c4ea5a34bc437052c78b2a16843be52938bb6)) (q (ReplayFast.packedGroup 6 0x11247ca83b102ba0a7c1ea4f958892038c0ab8ec70ba64abc8f781c90c6e18e42f1861b27f2054c2b080371caa0e8c3c7942b1e6f377422b8bb517922e449048a829e43194438886dc9d534f0c2f140e38892502c07146018b3e190a071c44901c63b1c252c3b102ba0f4c2f192b707aa10742ea85d705523ee406991271d51038e0ab80e302ba4952071c4490bc64adc3ca85d50bae180476383d507a63ee414a82a901a6038c8298311094a07f2763c15724a918062f18795089218040ab88091d8e1f5277ec61f17593be6224913308763bde10c81f69d8f19fc1ea8bb9176a2f145e58bc9239e2f1a300c6c50bfa1c1c22487d50d6e055c0a985e3256e1e442ea85d70d0a1db43004ea9a0a607f2300c50d0c02493c7dc46018c762ee45da8bc3178a2f2c7ca8ba082af180480481570ba647bc0e4863726fe186a753c43b087a027c185415782ae4024224860127be20049c34dc3813a027c21e4157a012180422481570ffa4e1a0abd00909d2055c2fe4d9b81a2036c12b92989afb112418580390daf071472a460588924fe40e2844927f250940e0817c8b53036431e415782ae189c2248153256e1804a06900909da13a4273924f27d20c2c84981b7038218f406c85a70b4646ac0fe8d9b1e4210e417b827122624f84a0e94031afa16a47d2860512b24ff437089090e221e0c3068d028c0b1b5c1d28fa512b24ff44a587110c0a340a6cdc4810f6e509421c819f2641055e2248601281a402427684e909ce370c79081568b5335f46cd41578892054c95b924f061610ec0e28039087206140e985dd27d6500c13c8157074a5012185c3bd077e00e20abd3e9280635f492781850aca16fc3eb8449087610e404e81c1038a490417b8271007221ec185826b0a1a055c12380ed0b521c3c6cdc6dd0ca24fba6bec93112b63e949f0415788b2116c2df81d303fa46ac084810501b203bc3a981571afa366c77e4d7d87c23aa47538ea51afa146464b4d9b9df6366c77b8ea11df217ac08e809924b93aa61f08ea50d1e3aa20abc48f02ae508476383e11e6d4fae9f0941d0f86500ca08895912c64a8c9349025114e232c08e820326061244025941a9e434024274924f02a613b427393e1283a500c1d2845708921f0c934895912ae08a445388b103fa07dc98183e501360714219843504fa0ab401c865d04f5370e2248601076e12043db93eb0871055e24782051e42055c6e154218b16081c11c886d121a180c3194ddd8892401421e80d71bba095c0fc5419887a10ec04f878f28554a269449416a81311d425954058f3240949f0513383ee44cc0fd509382a611240fd8e552026008482950098892180484990090ba64abc8f781c90c6e178c30d813d02a615242b080371caa0e8c3c7942b27f250341e388ab114a229c49688b1118a50143fe94092852115ca0c86b928424b6c62e941f16e950865bb8c5f283f0ddc2485409981e304496d86b9181950166968d310bfa4b6c35d8d26a013424c2248601280a40242f1813d0296054c85194252811504e1ac8310a8131124300940d089250249f0885f0b4e3f2c31e929920a308849ea5009a80a1124300905108ea115c2ea856528421e548045405a126112430094052825506667a92b11551504e2f1813d283e5034a04918b27c1502622b847528060e941e388a7118a4f7c24893fd06ee4d02a02c60108921e343ca940528261feaa02c5d50aca1124300878d282e50643ca84572013177c2248601281a424c9f09403074a17eca0493df0c3e33445b08a99196e0ddc0b687ad20125012849c6010892424c2e991ef0392178c31b861b27f204f42b080371caa0e8ca0e9024a857200423a9429a00a10f4a13c3650fe950763cf87a117f9505626b8038a1271124300941d282a178c0a581532146424ca12c3b709021edc7b48406a82b507422486010b965084828941527d141463ca878d087210ec110863d01d6169c82894238f9e1fd2a0ac457044e359c23a863d280615fc2d1941125461e84a0a82030f864f7c4ac895712c6229c4a588b111960f1432883e509220ab407f9131147e4df2a10c5d70f2a1e34224848127f210e41108271080e46f46cf541d88921804a0e941f2127178c09e94112126500aa0fc3b7226a12043db8e11887238443cb541d8c021e34a0b844928321e442e587bd03a64fa4a0194110f4250743e1818512b217f44a586510d764fbe9f78d02a83b1e843e18959114e0e9481283c527be09f402586850f9e1fdc22b92a3282a2074101811d283703fc437c14510de08e2a0cc795226a1204a09c43906ca504aa0bc80108ea1fdaa0ad26927bd504e3ca878d0fee10e43e79050a8230e94a01540f8c3e3412a06c70704b1180622486012817174c95791ef0392186c2cf93d50c854dfe2638560a6f71c4c9c05337877a19743cb523b8ca21c8491d9282a63b092c25a48c38b961e1c46146018c024f5a72bc3a307891d8e3dc931c8c03112436393e9266e341c389860109d2330464485b11cd634249bd937f18a118063638d070e2618042248cc11cae34249bd8c5126de301ca0483a519d2054c550816d027a201467487a50e260f1c45588a5115a207c7d588210fba115c2fb818f191208a42d88763096950266038ce91982341c2f185f70bf6175c2df8c89154205fc2d8816d1dbe) (q (ReplayFast.packedGroup 6 0xec41db86d7178a181469646d79e6e409c325841d076e3bf436b841d0f2a514279bc41d0762495420e83b1204e1b5c1db8b910f422f2c3ca8449039247b430d86270a92406a36bd0091e6e409c20e83b70dad402620e83b124aa3cde813841d076e0e8c3ca81c923da186c31b941d1bca04f4812841d076e0ec422481c927aa105c3ca91ed0c6e186c6f2815320124abc1d18f36a04f105c20e83b117924cf45bd501b8f8625644ab892f1f56476c80d9026a6ef115c9515355889207249ea9450a67b10741d1944c8daf1b5c9a04efd8dae2d9c5b58b430b9a1cfa36bd32b2805107690393411dfa1b5c9f8841ca3730a0c9bb441da40e4d0477e920723724f5c36b8efd083a4caca0051b98dae342c20e932b180d214633088509dfb105c90393e09d8f072421d46d78dae112476384171dfa2f1452191b89dfb4d5499e8efd0c9611240ae83d526df09f496053558dae11247638417240e2ee451091b982ba0f4c8dc83d4a67b105c5e48417089205741ea83d3149e1b5c76391b8a58325fc33852ab8692040c816529b881a201c99e441d88921072915d3c50bc522661d28898a40f0724224843b0ba647bca2887ef25292fee3cf87a117f546e620f829d051a402c7d185e320a313942fe500b851a0a7401c4f699f66377613e8fea9ba710949034d6ba0fe16da5bbc8cd106525fe48f897e948f46e4a2a4983868a260a490c1030eba24161a5902a8e7f1e846b5460596ee4cac607441d89021edc30284130839108e39f838d263a03b220bc0e3082e108c665890527b1108e20b80e31996108c9f5945327b1108e20b80e319964f6420b80e3181628ec0e494530ba647bc2118cef0c3617ec31b863917821eb46ee8de515460e9422b813d02da4a6a3c4d2c1127d105e20b8789199e503c482c44903924f54a294789882e4fa420b8b7728962f141418a470892072467994530ffa4fac3ea8c0f1ba60e9498187ad0c72229445885d30c3617ec6ee8aa708ae402a33ac0cf122218c220ec3b71ed2367a20bc9210c96112420b936f20a210743c48675120a33e630f8cb6920b192c3d285cd0c3e2eb45b08bef05060e949aa467597722dac6038283074a0f14455891f0cea17dc915441d8892105c40280e308391e266858cf916f9105e4908789289650dc20b845727be4f5c92a92ab0c3e2d8465b82830f4a173431487df12de25c44ba88a7120a232c2fd943b15314aae4908789286e4f5c9ef92ab0d9a341a955c713255550de49093411242512ca1b543b89260f2c0c385f2a66b0ddc99a512f8bee2e8236bc44900661b5a67ccc1519f244bc5e550938c5232da5a5cc0708ba342a3c4c789124207047a9845727d6424c5a594378bee192c92a940305060e9498188ab114a247c33a922b0c3e50ec65b522b9982137c6444b4b8c962cf45b58b4b16862d9c1d285cd0f5a506440c894b118e229445984930bf60f1c1f3818714f144be14183a50b9a1eb48979302a1271e2449081c11ea610cc9154f538ffa3d4ca22863c8f134fac3fe89210c96038c22487d50846424c1d194370bf610f46cd900508ae121409e8789078e229c462870d27be124c11492df01b218f43b4931aa87717343d688188f132ee45c88bb5150617343d6816d0f11424e84984490f5e4a542ef8ef888470ec4211815d1df150e63fe9438a8330e943d68932a8230a0ca1d441d87621074a0c83d303ce5044975545b875a252aa2cd08125655046a08870ca45711249155457827a063a44cc2831131401622481f72266039c10c9004a06340c4a2ac64b0db9248649094538ba6514294ad2951ca951460e4844923da186c8048600a89f230c4a5544d85064b22a25c449076248ae0ae922aa89323242485447a5961d9aa1bc3bd086250daa22c7fd10be169c7a954438b3e18f2a20c283246150f60e491b29243038ca1e48e9924223a4291543d8ffa50f2a1fc4c909dd50f622494398d9a50e2a1dc3a526a550e638687d4a86f217c1b28310a8330ec420e9418a86b03643214dd38392374c30c48c9903e2322a19c0e90b8150c62d3863ca85f04d40bf542d8f6a1fd2a15c11504ae03a42e25429876238fe20f8e3ea84b04f41ea5421883638faa0dc713280d50667f983d0a823109c903540d9216502e02e81faa80b1c4c8aa5221887e488421d53fd86ee1d829f5c481082d2306460893ea7ab11d4a0c53878b3e1582994c2f70db94c869ff926b20514a6612f8811111a0bea92ec26b2825242e0fb890b03f5493e389875ea493195c924520986ee207244cc899078945761d287a107c92f3e3ce8bcea0271a3c994500981b64f52012c09d004a3a9a7cac30b08713b1e04e802f1ca930863cd87a10f3a30826bec17d07f91ae632e828f0d09038e07184ed09d2139c22486b90762057495b83d5052a493c6be46b981c63b1c2e991ef0392186c252c59f26fd055e0a99013235607ea071c4491f2a12940718f95089250342fb85fb0c0a055c80485d323de072431c85e30c36457493c86b90b7e2ed45d68bc717222a0c5d08bc302da16c427d8edaa0a31ebc23a941710be169c31e80db20a140260ab80e31f2a1124a0685fb0bee18148e785bf17722ed45d68bc5178e2e445418ba10a9605b42d88edf201205fc0a585e2a39f158c898c59f0b424c6a804c5d50bae15940bf8ede9f2b) (ReplayFast.packedGroup 6 0x1744a2d426791620064038806f00ca1fb43f5826709520f9c6c383ad24a512a61ed881884cf01c403785d10bca4a448da8d8e81cb006436189fa814b00644fd80a50d8628f2052c9d526ca293c3cf87bf12b2098405280e10d1a1a3c072894b26ca293c03980710746101c22b89911172294a072c26101c21a3c343801913f601cc03885e501ca0ff47698ed50d9e233a072d365149e1e7c3df8959114e00644fd840b1382230c2749005146d03869b28a4f0f3e1efc4ab900712be24ac00c89fb00ea01c476785f505de150436787831d8a3b6c524875d0d2102964ea898926ca293c3cf87bf12ae401c4ac88a704c20384069807500e201bc3db8a530952102c20689c104ae02946c58ea50bea063479740a593aa4d9452782610f6e294c254840b138210344f380e501c2190c3c689890f3e1efc4ac886b12ae2604032868d0d1e13f427f88b9104a0d4c10985e50c5220641338a2107520ad48f7861710fe22044cd81b7101e41d41188141014a0792254c07500e601c476783fd0d1e526a130c07300e23ad41309365149e1e7c209841f13aa53444e0426180e201cc9b28a4f0f3e039407085fd0a263ad413084a9027a3afc31e85d31b0314ec2f144a980e201d40398ebb0b1e4d9452789890bfa144c0378d810f3e26040328261007e06347509127093a12a475b8eb3042603ec1a490be84c301cc038898900ea3aec0378d8101c2034c73285e11d7212f40218261138210640ae89e704ae266c1188ea084c32624038806f00e636049b28a4f13020384069806529a2275420689e704ae3a848469025046a09841d49253a4a60202a68c3a525420fa29b2c01926c9290e45c8457076e10e417b830928aa290a983c7ff260d533ea2a827d05ee0ce28f4c44723d153361b684b0a92f1c2c1348684a8df47ac18493cca3d71c148f5488584ba22144bb40b58f4602d2481c0451205251e0c38946a8132004a04535788a651ba4bdc22712f5051e22381469ceb03d473a4e6181e6398295ac445292d065e0948196a38f01ac9ab416580d205928e0c0992569415e0349056a13f08148e350718d1e4a3c83882ba9dc31a3c84f801a928f080ca4843958a36010c03f400583163b8428c8fdd128e005400291c0870b0e541c280eca997014c04754c9909224e4397522788a2489aa63c7b50e9a1fd2a62c70f0ebd530e14b8fd8a983218c8b941578fea0d940ab843d026e0742a5fc141204952f625894bb86be49faa04c443281141be058906e8eab035c06c8754a973518c0fe54b788020b4c203516b81b6190c96140258892027404f80db01ba45ac01254b58cba0a3c16083b904f552ce3c9878b080152c6160827aa95f218c41446af8d5e1e5aa40c30b290151d62769474a95b4adc0a98d9aa9033e8ca408038a957035c8d75331a6623422a54c21903e9358601c81c51d4d33fe6b08cfea6a30864910524b875e492a9a6d34d1b3a4d446b754a789ce17542f14f4f813a027c21f4f1d8fa207f271bcf4f1c6e3c72a52cf6b1ef61f647be54938142524aa51c227087552862cc86429b7f071c6df549f827a408aa4ec35906be1be2a19c0d52865526e22b88b8a93308740be4e71809239c2a4bc3b107a5525610e813102f550861d89420a927131c01c5491823a05caa47c39706815236269855ea917100c1ff9489844605f2454c8a9078950063ca87932801107606a841ca90f180430d475986d61d620dfc1bf03ee085c09d52118f4e4842946c5eb251926164c28d9ca907176c0e39483290b4e1c30d54838c2a185c2b081c71fad42ee98190bb2421070e0e18616a903052c22481c5027607dc0d08ef8a53f1e6c94f9018a8ff1ee4a3b8796a8fb00fc03f547b88060ed609a879687670ecc1da8038a8eb114c2739474a8ef0ee4a3b547981ae03643ac5477877600e279ac5990b813ace79a85eb1d653cb60358f2ca8eb0574a39d2dd07aa0ecc01c54719f161f647b74e57914e395aa37c15107ad51b63ca83fe9f2f16c47cb546b954218a454e54698386186aa33c8b512e151963d99460825f04b4097879698071e6c601546381b203a412b546187760ffa121c24704853f8e3e68f789de709947794fcf816207e26dfc5db0c2d33fe3ce8cfe979f1f0480c8bce940b115432c870506121be45028fcf039236fc21e836b0fe2089c8b54a058cb21c1418486f90dfa028422a945d1f9e07246df843d237e4594527945d0e1e11540e48dbf087a3f8c9cd862722ca233c35d882514093f3e18486590e0a1bf437c85a11f9e157a8b4c47122d1517e0e0843ca8bb1154058839506794b2632592c8a0db41b491152c985063ecc3c092c8a8a7115c911545188ba22e2a1dc64b25c550de314937aa84f072430d541d821646aa40bc75d102d503e06b80d50915500626b830aa7d715a478853d9898a14329aac64b0db53ff63148ffca67b30843df520786ba122a836d23928a9409e141901ba1961e1496043d1a0160f42804c45d09213ff62e68ffca00b13640154f378e2241b277ed07f0b75300e3d287a718051b5e22e90c522a9181647688fa883b036432244178f9a3b320abc483284e10e2071c41d01c6332c30f8d010c0a1e54071841d082e347c1db8c0b0f420e8c1d88bc1204a04f42f18a3b089207249aa81572009181620e80e3240e4f6a20ec417083a))))) (q (q (q (ReplayFast.packedGroup 6 0x13baa29c1871bed509646b883ca34f04348d35133a266085c0fb5381826252627f4c0531fd14d960868256a68b06040bf80d5003e023a995c59d099a144296ac0112597005c8354a178e06285a955c5930e5d4a5e034806b07d1444e3849112a47b215c40885cf2921477e094817ea38b088c0c051b58faa1c040714dd38492113c6e951458b0216e2844c06305553fae1d88feaa1030ec43cb4f6982ba48f27acc7910c2e186c26a93868fbf4a5c3ef4b1d8e2e48c4816891b08ae250496a499d8b62137c33fc75f259619ba18fcae5063e46d433f8b1d0d9a2c6c57f87cf0fa62c5c4ce836d0e2e3da458c8703162a19243b08941123619bc26f8f589ed31f3c3e98b17133a0e3c3ad86d50d921c324cec4270962115c7f889731ed21b2458a467fa36a2c5c18f867f15ca422458d899d0e062c6457f901912b2257c497881f25b615ac9ff499da36a2c5c572831f0cfe422458d8717133a266458a9081081a22e48ef902915b211942319144a1032c548448b1b0f7a4202844c7090e0e1c045638b15163247148448959203146d635f8ae5063e19fc8da50899236422495951b596361b0458e879b236a106456986bd162a40648dc895912be2b1c497881f0e0a2c6457f92a58e264e249aa926b8ad21d7a8dacb1b0d82420435e8b14a1032c743cd87d30f9e40644ab8fab21022b1c1c787050962514c58c5081963a1e6c8dc90808cff2b9413e867f162a46d458b86c1163a1e6c9388aff09be1b0c57951c5881a106456c932b15a546d63e987cf238a2c6c8da86cd1639477e3d18419084e2b4c8dc8b1ca38b19243d18717246240b448d84571f66250458e8761084e53328dad231123e257c80c50f1842616148e250ef8b0a084c95550bb88ae0ab41ff508d925625ca82ec5b127fd3e3e7c787be9ee7112c7b94f698e2e192448f892b103e19bc777875f0a2a3d663688af2863f2b9482e895912be255c48d881f1f560c7c3608427100a2c5c3648b151eb21b3458d87171fe248c43b0845706da12c4226908c9eb341744ac86c9162a1b0458b891b04fa48c218fc31f162a3d643638b1a9eb32b9482e8f590d962bcc4af881f0ebe16c457f4f598d8e2c6c38b86bd162d0c7e5728b1d0f3641744ab8fab12be207c4ac892f21762c6c8778ac723722b4c20c831f27021f743b0862708ae0db4257899f00ca365495a8fd91aee0bdc02f828d02560854a2a803903a22c642ec83e58aba185218fcb1d0f3642ec58d8ac723722b4c7b4841920ba255c4588fab12be207c4ac8909112a246c4ce80650e1e1c4c38e871f0e2e2c6458b865f23921be417b92b51fb20c3c186805f04fa19c43c1864f21e21f7c7ac846f15b20f941f3821120d60de43b380f7063d3d6620c8fd90e1e35dc17284af1eb23a943ae9470a1e315244cf806508ae1f646bb81b70256183401c855d161d3da63c283a31ed143be57290bb16362c7482e89571f56257c40f8959123611341c790ef21e2051c58c514592ae3eac4af881f0ebe4e04893cf2f0ec143c63898ee0a1df0c4c3cd8ae5133a266413e86712566191c58c830923d648cc3878ad90ebe4e043ee90bf8ec2084c2318f2ea17741744ac891b0d9e1afc5798b170c924b8c57f508d958e422614190819fb22b4a82ed01926022c72816cff1210248c280ac40f049212ba802c40920393dce20491969e5f040c2c2902c9dc3192c48f892d299e19c276dc44d072e201c25a4ec580c6524a75fc70927353aee0388ea7026200e275cc7a721753ade3048ee29d671e9c95290149d4b085404e811520b93a8608190ee9ccb07ac0e84d9180ce42fa6c7c6a5227d361e01f811f03aa03e40dd94af00fd294e088806f044e43c2527c58909821402524c11f040206ea521c1311c9d28f61089144946f150c0888f3494431bcc78a4a178cb21be24fdc0fb0101279e32f91ea93ab07243ca843a93831e3c3c681c923da11248ef45f3823a17442f949b185661a4a4cdced3268a373a4c8cf730d1e3db24c4c1c91303112421d47878b2209747704765900e487a346c6f30ac112a61d294be892b050473343db81f208dc844807e80cb019450b40e5a4d61f02032c06501ca28f2133cf3f04c317ac7a240a58f261e2c201406580ca27549b28a4f0f3e00643e089fb12b21b3c365891b149228dc918827d01c202944e040e188163f62052d365149e1f044ac891b246224bc14189b126ca293c4c8844714a61c5c521406580ca05b44c480190bf227ea032c01913f617e49b28a4f0f3e1efc4b188cb12c220844ab900712b2246c130807100de262405280e5147a0ac4070868d0d1e13f413384a90f0e0e8c1ed83a5075a17cc45c89c10c4e294ca0b844513ce01946c2819105d25092032c01913f626040328a2101f603e424a44a981ca28f407084fd04c21a3c34680a505624d944c48a4f0f3e1efc4b0882112be207c4ac891b003227ec4a585cb0ba2266c2548d8701f61d943678a489b0f00644fd898100ca2882254c01913f6260403284a91443288492980430ce61b2c51b4a2180824a448da499b832204f46c044a981fa04040c9426781ca28f407084fd04c21a3c34680a505620f649b28a4f0f3e1efc4af881f12b2246c4ab801913f62604038806f00ca1eec36786cb149228dc918802b0ec21d7c027810304ce364404088271016) (ReplayFast.packedGroup 6 0x60488ec1a51bed067eab08ded223a067c09981311bd6082c6fc849d1df2094aab0c2011bd60694a4a555f899200e2aa9c2f31bed538e34784bd0b22141a886d10d091e0814a7146958d361a52756c52909e9330e3108cc2983b3e9460e4e0d888e554a704ce0906320c547064e099c120c5c756538fa71e371aaaec4cf0bc53a5eaae8e970ae23802aaec5770ad237faaadc3491b2144ee07e913b228955662c98916a53b03c494e51458ad24512a9ed53d067d555e1048873047155560e68d76802b005428055539fca087c21c55518f261bc42a6554f872609f40a3554d8222532aaa5c2310dad55263ea8c770c46112457955478142027c04e84410f2a186aaa2d2af141e187c512553d803a00bca9e55438206222aaa0c45302ba4adaa9fc09b013e431aa9ec393055545ae06f916aaa77026c04f87cf0fa20cfaa9cc4431e9d458e3829162a1d700f487594e6a54f026c04f92a6aa6f3c140c58ecaaa6b062474255338b9a4d0a9cdc0df01b64abc31e4da7876e3d3a6aec09f013a0edc7f24d5b8e0e4e6a6accd5b1b4e356418a8d5c9b4f0c5c18c8da6aa6317743cb552f8fa63a9a9c8c09f013a12049c852bf81be0374050809f257d54b60eb8238a3c311348f05105813e02748825217813e0274873c443087936ce04f809d088a485a6d2c95121ce39f26adcd5b1b4a0c6c6d95357852e4d5a90dc709243554ae3cf9388aa532b943108c50aa4f00e40e78ea6aa4b196401a8309077e47ac8ad8fe50b42073c2af5523813e02848ad4fff8e1613b47ff55218612111c0a3833f02124132a8fc6131f9554763c283c4aa37072497a551989122a92a8bd0eb149d54561849232863f0c7c58f5513868e0adaa88c5830b6d543e1079490aa1b03f41ca54fd8ada3c42a62c17b00660b3aa5ed46b155951663dc8406a6df516491152c98e0a197c37c505b842a416a935c21b042a4a224fbc475288a462c42f8443100227da907c42723c127dea5e940890f71c4493592da891321ec55387410fae1a1c35e8aa30d7e2aa424486c1155627dc4f38a7893ef261c4c590271506102c20c8a8515221e841bb87c112be258c40f88cb0bda3e7c3b08491040a04042c38459299121ee35e8aa30d7e2aa43608aab091227dc4008a91241e102c54287a10f824e244af881f10f629e47cf8575153121ee4fb87d10d7a2a8c32586c115561224907840b150a1e847d9827d10f6200454887c112b2258c4659389125e4b2417b94c4a5930ce48108d94a41f12243608aab13ee200421587d10f8a4fd417b86bd1546192c4ac891b125e531433749f78d7a2a8c3608aab091227dc206841929fa2a0a4fbc6bd15461b04555848910f627dc2058a832592483a4fbc9f70855483e8fd8a78a32f14cc2844ee186da3b82244c4890d822aaa7d8c4d30c1e159a244c87b0f6a26340328fb1154e197c3a086f923924dbc541920f150a0ebc3cb84d3232e1f442445197a32e407402f826b025e00e2244c65f0f6a0ebc3cb887b0e8247243fa87f3091253e4307863ca41f4dbc541887b1f622a9c3a0865f0df21afc554920f0f420bdc3e08959112a0c247ec8a7904fa3e6a9b7cfb1154e1d0432f887b0df21af45519027061229e27d8d36f1f622a0a9b7d36f298629e27d8c6bd15463ec4a7ec64b150a53f43d083a512b2255c9c48819114e542e26c88c2aa0f0ffc201822328f605f2a80c801089a11dc8f054c58dc24e0e2b78a98a41f2a44400920ea6df1af4551936f24e609f41418fd915054dbe3cf8a9c9f631204978487b9532540443d4923860a3f9243dc7d30d7a2a8c3da898d00ca541c3608aab124613942758fb115060ecc3cb887b0c8e4dbc96e4fb189d6139426c898d00ca4e0ca3b87970c8e2a74337879f1f614e0e54287a124324e2453c8705154d248e3608aab2a0e1364a628a830d7a2a8c491828314f21c149c18aa692471af455189230ced531635e8aa30d822aaca8384d9298a09f4031867709de247c925895f29f9531654c86bf15522a542d886c11556541c26c87d30f6a53a454287a10bc21efc7c783d507ae257c278879305ba207ca6286b4aa131c3c6cb51478042451aa83c6bf0d7a2a8ca838a99155217dc54a85bf09be16c47f155078d8617f2a82c27d1f65540e3a08d96aa03187c2e98aa0a9ff4ef41e454fd9f4a2a12a7dc10d04a152ee2d394baa88f511c33b54f98b4e167c8e454a38442528a261c4c30e1646aa6c5c0671b15368e07d80ff0206368a6c5c06900da362aa7bc06701f60d140675065891e0d2483254f58fa607e2014c037005e00a401084491f29227e44f90aca1f7174c1db81cf21f521be08e820310dd4c4e25f85512626138aa79c7130db953c63828309087a10e43c981371c9e1bf2a77c05f1fde05840e7843aa9db1dc46b954eb8c4639d2a74c40b232d1cc639891c8a8db1e34a364dd78b22375aa73c0f1010153960f687530b4e1fda072c0e50ecd538e11e94e190e62282a6fc03d014d537630f8ac4a9b704940b954d9824a06ea6b6c59f1ad9535e2cf9308a9ab17fc0e8489f913e0df2820c3492081534e1a989168a4b14943a854d18982162428154cf807a01fa2e1c0d501d2170aa66c135030552fe2ca937ea8b7007ca2d549b844a0602a4cc0630072139c8445471812e025470b488b84be0c54445545b806a)) (q (ReplayFast.packedGroup 6 0x25546f482231bf20d4c29b8e01042e37b408087511aaa14642c1880d0d1e381429b8e0112aa37a410b8ded0202160c10e8deb012a07fcab28df100d6088c6fc8353044a380c3a88d550a323f043ad80cf122203a407386870eae1f5c31985ff0c1237fc6c89309008637ea3a8d5651be201ac29b8e0112aa37a410b8ded0202160c10e8deb012a07fc1118df906a641d4440854703461d441ec93449e5b14548b049558a6e38042c195651be201ac0ff89551bda040479685eb1c06089c1108df91bd649641a983e1012a41d482b8881030a062c6aa85470ea355946f880d524ea1d4281bc2f328a53cb629b8e0112aa37b42c18101000a561a4aac5371c02160cab28df12aa6085410d82191aaa37ac7018df901fa17ac4aa4965ab22355244dc58f12ca37f23a8c9771bdd14deac395651be201ac0ff889b1bf20864111821f044e57646f68de91bd6496470180f9012a14dc7968dfd12ca37dc17787511bea37ec1a38043209d25962c9858b1c0a25946ff4f2d913637e410f8deb012a08646f680f9044e380c1118de924b25764ab28df103fe163c2f5884d1e5a3f746fa882d215a579a29bc5130a6e14bc6fd8dfd008635ec426489b91364d2a4b2c4cd09e9226e81b8de9042e37b407c821d1bd602541128e0301d20354aeb95651be20d4c03581ff0eb61dbc4b28e052ab2226a81bc0e901aa412c81b8e050a824422825d5651be20f841a995e5209637b407c8e932336578aaf3c2e51bdd579642d90352aca37c41f081ff273a25dc07d95e39bde0b946fa55dfa07a0212aecc219044637b40c58de89b1355946f881ff044a089c10d8de91bf236246f655d381f6561eaa98d54a097085c10a8de9209637aa202c2190446087c6f684051bd142aeac38df8a06f577403390371bda085c10a821b043237a46f58e031bf255946fb8df12bb20bbcae995dea06f37dc81b82dd1be140de07481852bba062c6f48df70f9a578c6fe80f903fe019c1118df906ae08746f5809520ea41cc85585fd0a2614ec81b8502abc714c4af0d1d52aba1422855c6870d1e42ac6fe55df86ae1f6404a81ff01d221244aa89390bd61cb46fe8687215557762c885870b1a37f47008dff2bb714b47ea45058bd61412aecc0e901aa1d6c1778df50eba3804aebc5410b8d5756adb8d54aba703ec6fa55d181f656e2ae7c34b2b7110162028deaab9b42b46f755cb85ae37daae4c0fd1b21571e2d28510ab8b088c0c155c3808256a2ae0c34906ae37d470281170b364362adfc18502e2080c0d88decab7b104c6fb50fd822643f2addc581097e1542adcc2d91be956de16d8df6a69737d497ec2ef1bed0af6107806907c24bf483a90871102004c15e52fd801a003c9a54fe78eba040c1a1836706c637c46f9957d1bde3a6c7f3958a90b30af442c92fcab6b56c411f43b582660ed2ad9c49b1c6156c60c2818b2b5f05ec6f45263868a498aad6c5eb2b2d3f062c28fc0ab5714b47005149844e1fc4379914886ff1d741bf55a99bee0b4c6f742e785ce37ba0b9c8df11c23f7481a817300260ada3b8c6870ee21d5a037c06f021e03b2ad3c2050692245aa76cd7329da1dbc08c55a5812e0d3c83a50db868e0d346fa90db1be5568e2cd85eeab434994acec5830b02161c6fe8dff1c0a556e34e932aa223068485144a784ba0d1c2c1806d020603642d385a11c0637fc04c84a71bda081c48b907511f241cc88885151bf606cc03d51118b0616dc527926f0bd601ec0d18de8894f02642c1806d2b1e129c4709073206a41d415a8211041a0f646f491111bd55316ac7806d1bea040c0208081104e4124a628df1068e0974abc82b51c0a0f642d385a11c0637fc9458211041a37a49208deaa98b563c6fa8103008202044188901104e23642bf959d0d0e559c70285a70b42380c6ff8099149e17ac6f481a1298a4e041fb8deb1bf2082caad559f862a37caacec57f0206430c6ff85a11c0a566e3ae85bcab3304349328d552b1e0104aca5597830637a2529c58f14a6380a81bc4bd1bf5129e2608589149e140c2538e050d1e0b7c6f844a7ab2e40dc6f48217094d40de2f58e031f9248547e544a7821a06740be938103024bbc00f8deb07b20d7c1b5836506d2129c6fa8df91be637c4700810304ca40daacbc0e90b4e380c2f58de9035e151c0be924d803e4932acac0fd0101564e6fa959185da37daac7c5190a2a35547e48dfaab1b1ffc9f1558b862a0dfa1f7c3ef1bed56260d185389f63167c7d8558787d637daac2cfd51bf9560e035884920d623d400b85548e5310c43eb80d9085a0d8c1928a0b07421b543a3875b0e523812ac0c0971e25557e03181ff040e081410182011c0637e46f48deb0b3201c404e81310c8618f492087ef0c220fcc137955eaaff0aec82c9049000639eaabed5792ae555ee00b801a836706cc6fb557982060d5428c8dd694a716242c18dff1c0202845295577812e02546f99575886a37aa395c34700d641ac423902b04b6099448983131be61cac21684350daa10c472a55739aaa0b9e1738df6aae338043438347207620fc2c185871bfa1a74702503b8006003c81d556f8fe239b2ab6c44903f955ae0cf8df6aacf37d41a581030a32375c6f895672ad30b4c6fb55679bea14643ae8583020637bc0208081106224042de556585ba37daab1c2232ac3) (q (ReplayFast.packedGroup 6 0x67e0cf872f1bf206cc2028e012aa6355407d80f91bea37b424f850a833f1cbc6fc88a11bee0fb40cf48a18afe0fbc6f8806b026237ac04a80c5003e033c423907510ce40d483988a11c0a24dc2ce85951bfa3804347957b0afe0364281893b0a2635540d1808e926f04c46f58095018a15fc1f78df100d6033c43388a11c0a41d483980d90e5e37e408d801f1bfe39f470185a30b3237f4700868f0982430c2818d550a26558c0bb808e9143046c505472f826237ac08d872f1142219c49b8a0b8b4e168450549379142219c39788f1026237ac105845707de37c404a81350266031401981b3126e1a1c3538dfd1f8237cc3558d750daa1bcc7018dff0b1e1824ac14fc18416031408d803504ca560474d81bd0b1221fc2ff8dff20fa3bce2b386d505fd35d635586f10de61e5c30d8fc0926f2284433872f11e204c46f5820b07de37c409a8133023600d449b8ef31fda37fc6ba91771fa53fb60988deb04162284433811b0c0e06f27e0c7eb0c893bce39788f1026237ac1f78df1006a04cc09a89371142219c08d8e030d5e37ac4258d7580d61b543798ef31be524de49b8e030b1e571c6fe49378366571c6fe89370b1237fa49bcfc1270e1ccc32148a18e5e23c40988deb04160fbc6f8806b012a04d409980c5019e22842c185811bfa37fc353932a914300d409981350e5e04c46f5820b012a03141f78df100d623c4067802d004e06cc2bf80ed1aea380c450888308ae00cc700926521e637b46fa848f07021d6c49b8dfd0b1237fc7e086871d3637cc37986aa9f831d4c3ab86ef0fd61e5a6bac5850b1e37f449bc6a72b564c3a478c027005a06cc077840501da166c700472f826237ac105845707de37c409980c5004e00b401981b31c0a1cbc077840501da38042cb85990b2a37f47018dff0d1e1f643048d75126e23c4955895d0daa1aac6f94d75880a38042cc8e030b2a37fc30480c3122218ca397ce050e5e35d26bdd2cb0a0d35d60988deb012a031410583ef1be201ac7e0884911ea211c48980351aea380c6bd868f1bfa4cac28687511bfe14a470086090a9e37ea6bdc7d9018a4aac36a8d7a9aeb3f0401a91931bfa37dc6ba81a5293535d61f78df10d1e04c46f58095018a082c6ba4fc18b2216346fe932b1bfd1cbe70283ef1be201ac09881b30d0e3fb43da8d7b0e5e15fc2c98fc08e5f1b543438e051bd6082c22b8095018a00d400f8027108e033c48988670e5e1f6470190ab2a5e53e2855c20b023606cc8bb86449af704c46f5820b08ae0fbc6f8806b026603140198d7a9fdb1a1c70281311bd6082c22b83ef1be201ac09a8133018a00cc3cb865f1af71aac6f982651af60bfc36c8dff2b0200d42bf85609af70254062811b111e41f44338841037a16442c685ff1bfa3fb46ff46aba6460c421f7c3ef0d551ace16f90db1aa91aae09a813300660b3c6bd8dfd0d561acc3cb4d7b826a04cc01982cf0aa638140988deb018a42acadb8d552ba235ec1068e030b32380486dc2d92acd35ee2a995b71aaa38142c8806d012a35ec86d50ababaa00b401381b301da03bc09a813300660b3c2a98e050b2201b40988deb012a03146bd90ab21b7570c82750ab805a009c0d980ed041a08047018ded24ca362693f95669af706cc0c28180818b0d0c6bd8e05006603146c4869f059d412e0d98a3d1f83190c7014d89818a572c6fa8349215535eeae780c49417380c357ce7d1bfd1aa628c95868aa71aa4357434da64609c422040c581820d0c08d8035003e009c0168033036637c41aa8353068e0d347028df91bea37cc0628e6f01da01bc6f68d55061610d42168deb0aa60c4450590d51bde491c3a98e030d2a04d42ed8de90ace062c6ff90ad295e39f22a9cdf1069a37cc1a98df9086a03141aa8e050366154c45dce0310d31fc48a485db0c89154e6f8834d1be60d5470286f31bfe1b541a98df9086a37ac062802711763804066811b0c1239f443488f50aaa154c260926f12cb47546fe40c59be20d5470285a11bfe16946fe84c10b4e380c013834d1be60d1c6fa83531bf2033406380c5023600d400f802d061610d42168deb0c1239f4432886911ea155436a8a0b1bde0974408804112c922ee1aa8e050366166c86d4859840e3f023a8c52f22a514de1aa85eb0d1e2162235c5870b2216347008dfd1bfe02844a443eb8fae37b410183d901de03446fa81b300ee062c08c8df707d637e4ae0848f08d622ec41582d32b99142e0d09068856740d46b141b3ab0e06cc29b8e010ea237f4074851b23aa37ea0d9c5371c0210140d985851c060acc6c48d54856714dc70081b30b0237fc3a88dfd03b314cc7ea41b383b235540d981d91aaa1d446fe85330a6e380420282b30a1655946f881ff01aa49d46f7937d2b252556011808e8a171d446fe80e9013237fc266919683b3142c6f685371c021014ab28df103b20254001800d1bd6087410f8de91bf2062c6bd91ba83b3142c6f685371c02101415995651be207fc41f83531bf2088c10f95d91bd237ac042882d03b2555a285c5371c02101415995651be207fcaa98215043235546f58df9012a0d4c41f440581fa561a159d5870d0e1d446fe81ff01d20acc825850b243a13146ff8dfb01322552159d5651be20d4c1598df92bb2577c202504b8ea214c46fe4955808636423a8d5651be2) (ReplayFast.packedGroup 6 0x126626085eb0d5214021c0cdf52ba6067c6f48209018a0254034853710922454420907d2aca37c41c08df707c237e41ec82e1002e38140db8035003e009c01681b30932380c2a68df307de55946f88265072a37f40cf8de90bd6082406280350fae18d42ff86091de637fa2a6c3951bfa067c6f481b3036e005c7028df505c20e041ec95651be20f846fc8df70932380c2f5802d004e03b4ae98209018a02540348537109224544208863023600d42a687d70c6a17fc3048dff0de6159a2a6d4790de61aba24cc02d004e03b401a801f261638c424c830b10d210fa29bc19f1bd255946f8838107c237e41ec8df505c2005c70281b7072a37f401a801f004e00b40d9857f0b1e16240768e031bfe1fc498586f307df0c2c2a643819bea0b84ab28df1072a37f40cf8de9004e00b40d982e71bf20e042bf858314a603b49328d55127a37b21c0cdf505ce37e4ae980171c0a067c6f48209012a0e546fe80c5023606cc84385eb1c06169c2f742e785c2574cab28df10d4a0e546fe819f1bd2009c01681b30afe160c0768e01022249946aa8e931bd90b86ae980171c0a55946f8819f1bd208241ca8dfd018a046c01a81b301d60dac1b28df91be60f841c083ef037a163c2c485ff1c0637fc2b38749211d005eab28df1033e37a410483951bfa03143478591002e0b846fa95d30e520f844508df885c3005c07583951bfa55946f8819f1bd2082408d81b306b20d746f98df904ca0f8429b89531c0621fc43188eb0379005e1ca8dfd2aca37c4347819f1bd2046c013802d0366005c077840501da38042cc85951c0636946ff4017872a37f42c895651be21a3c0cf8de90412025403480c5108e212481a88e30e520b846fa82e70036355400b80070a0e05b482742e1833e37a4ab28df11bee0e546fe85910412031404a8069108e40d434782e1263e37ba394c3951bfa16440cf8de90412031404a95651be21a3c82c46ef872a37f40cf8de90236009c01681b301de10140768e010b3216547018e991bfd1a9e3f8841c8d4b067c6f480950412046c0629057030a01a442384b71082218c84f8467037237b4246907a87df067c6f480950412046c0629057030a01a442384b71082218c8b7912103a6427c24682531bd90e561ca83ef0d4a37c21f7d5531aaa0e54343884b033e37a401a83e107de37e405f8211041205a47018deb0b4610d46f98e9b2092209c37743ef806a00b40cf8de910960f846fc80c5072a1a1c44e95531aaa22841ec81b31bee0fbc6fa849b12923804202848b00d256046f984351bd60254835883f108e097428989131bde1ca428443ef872a0fbc2d280c52ba6227434395531aaa56046f9819f1bd2212c1f08df9006a10d46f58509012a1a9a1f7c0c52ba622741ca86872b0237cc0cf8de910960f846fc8e0507de1cac04a957487df381401a875d07dd22861ae83631bea37ccae99580913b2274ace8e00913b00d42bf91a08a23067c6f48027005a06cc8b381171bf243641f08df0872b00d41ca8510911710d46f9439590960f640cf8de9018a046c00f803301d603642bf85a30b3a165c1678e031bfe38046f88211013210141f08df91bee0e5446e81850a62023c8968d55031637b21cac5971c0210140cf8de900d215fc2d18e03042203142ce8dff0132245c413884b006a05b428685270a6637ec1ca8d54909700d442585310a19212e42585a31c06067c6f4857f0422165c7008405018a16746ff809900d2211c81a86870d4a0aec6f8484b806a14c4284472f8e5e02023a8c9fb0e5f001c15a438190ca220413282c787c20ad20cfc19f058e38141b2836b02624182163c19f058e37d4098835d06b24182163c72f1bfa0e046f8819f01d600d416385108e5f0e046f895531aaa019c0988deb033e0d9c6fc83611be6574c06b811b0366164477f81d30e5e12342478ded230a37da397d5d3111656a2173d5d30d1e4df417346ef810a144c2844381806a0e042c385911c021d446fe4381aba6561c1c081311bd60254062819f01d600d40d986ef1bfa1a3c82c83d92ac11bbe28885090d0e1a9e289883e8703067c07580d7026237ac09a8133018a00d4013802d017e0834100820b1c0637b46fc91652aa639bc1b38e051aaa37d46f886a71bfa375cabc85131e6a38020cfc135026600d40cf83811bfa1a9e7ed851087df1d4470043ed9bfe1a1c99543818702381401680270366067c07680ef0e5e37e41f78df1026237ac062868f0b220fb46f6820111410fb6077955324ca0e36ac78dd71aa90e060d9872f1bf20fbc6f88131026a04cc062884b14161b541c087970de255448458df28703212c0cf86a70eae1d6c0d98131026604d43978df914161bbc6ff802d004e03b40778deb018a046c1fc83ed091612341c68df5070222744318e7d11751a9e0d98131026604d43978df914161bbc6ff86870d4e24dc6fe46ef8dde1bcc1f687969417212c0cf872f1bf204d409980350eb21a1c3538dfd126e15846ff4937805a009c0d9819f01da03bc3978df907de37c40988deb018a162445082011bda554c932958f101a3552450c09520b20f64ab1484b805a009c0d9819f01da03bc3978df907de37c403581311bd6025409a8133018a046c01a87ed0fe21e5c701820d109637fc2c580cf10ce39f2425c6ef10950fb63f683f90a99)))) (q (q (ReplayFast.packedGroup 6 0x3554abc8e008273071c0048df1072a37f40cf8de9018a04e40ba82d71c0a1a3c15e8df906ba0d8c6fa8df31fce3a6c700888711c64a3ca718dff0c7e37ea0bac0eb038e00246f881731c060e546fe819f1bd2046c05f84052ba638046fa851106be0d640ba8e051be6216c34782b285af071c0048df1033e37a4062811b06d60d946fc8df3041e0f848764139838e00246f881731c06005c6f5819f1bd2031408d86131bfe026409c82d71c0a0dac6fc820f21990b5e09c80171bd605cc70186131bfe17fc0e380091be20e546fe819f1bd2031434782bd21ba37e436c83631be504e607581c702e6380c0cf8de9023602fc20295d31c0237d4288835f06b205d47028df310aa23b409c41c7801237c40b98e03072a37f40d981c7080a574c1278e011bea03ac288835f06b218f47028df30d1e358c9cf8138838f0e546fe819f1bd200246f881731c06005c6f5811b004e00b416b8203041e05bc6f68df92aa612746aa849b1c0a37fc34784c1038e47347009579127637d446f927f093e3f74a3195bf1bed071e06b80eb1cda3f2c23c81c71ea10b5e0048df1072a37f41b08df905ae0d741b1836b1bea37cc702809704ca404a16bc2d705c20b6c70242d7833e37a416b816d06c237e41ca8dfd00d2031483a882b05da00246f880171bd60314ac0888a85db13ec042958685af0d846fc819f1bd205cc70180c50236009c01681b305ae0bb470282e10b4e568c24e87f122ca415c1ad8ded0ee2514c179811886c30e546fe819f1bd200246f88069018a0f841768e0505c241d4415888106b613ec4bb872f2ae637ba1adc0c5001241646f842ed85ae00246f883951bfa0314347905905b70e546fe80091be21a3c38781731c06005c6f58035004e00b40d98097013228fc6f98dff0b3e184c2b380ed083a1bd488c42d7801237c40b98e03002e37ac1ca8dfd006a06cc07582d7012e02646f98dff06ca184c2b38e050c8a1bd43479119147d0b5e0048df1033e37a403480c520ea220416b8e0506ca40bc6f942d7872a37f4062868f057500260b98e0300120d846f983691c0a025c062835b1bea574c0cf8de900d20d9c6fc820f109223d409c80eb036618f209cc0171bd60e546fe85ff0c2625746ff400982e6380c00b8deb027204dc0cf8de9018a046c013802d006606cc127800905ae38142a982e10b4e0b3c07683d9210e083c6fc87f1039e107216bc2ed05be35541ca90db1bf9002617683951bfa00243598e048013067c6f4800902d605b417685ab02e6380c12780171bd604e409b83951bfa01a4062811b004e00b401981b30aa60b842d382cf122e033c07688271fba412c3f887b7296e10046f782d705b6566408c4009abaa0e546fe819f1bd20bb40b98e03049e005c6f580c5023600cc24c80090406083c6f68df9093a14dc06c854d039e18ea2a6c1731c06005c6f58139026e00cc0d987ef0f2e1a641678d972b7a095a29bc3951bfa12747028027005a362224ec5a72add126e2cf951e893305cc70180171bd600d404c8dff07df167c1c0c6130abd00260349057109242a41ec88e300120b3c343893a85db05cc701824f002e37ac0cf8de9018a00d4013802d036638048e685991bda03b410181111aaa062c31e86131bfe02648548043008237ec7818dee849f009c01681b301de101407685991c0105ce0b981bdaaca37c20b9c1731bda06f46fa83951bfa0e04702868f033e37a40628df7049e03e4176424f842217ac0374173870238140de8df5002e37ac1ca8dfd033e37a408d81c502e60d746fc83e12182441c51e4173837a37d408983951bfa0e04702868f033e37a410885eb002e37ac062802703660fbc20286ef1c020f847528df91bee37fc24d8951049e06140b943ef872a37f41c08e050d1e067c6f482110bd603140374381837a37d40cf8de904220e546fe85eb002e37ac062811b03660d7c47882e111ba421c1c0818507c237b46fc849f0226071412742e1802e37ac01a82e0870306f46fa835f11e2067c6f48211072a37f42f580c5023623740c5945305db0bb46aa41bd837a561a173c68f00dd06f6ae9819f1bd208441ca8dfd0bd6005c6f580c5006a01bc3478e05037a0b8604b80991be637fc2d086f3039e159a0dec19f1bd203141088df7072a37f42f580171bd604dc08d88dd210e06140c583d907c237b43e68df9093a10ac1748e6880df476496a8506802f0e546fe819f1bd201a40628095041255946f8806f1bea0e04ae98687002e380c2f5858f1092238c6bd401785ce37e4016806f1bea0b8401381b32ba6126407680171c0a55946f8819f036e0e546fe8de9006a007c3f881bd0b12160c5298dff1c0249946aa8ded127a1dbc1ec8a2107dd06f600b8e0505ce37e43f8802d00de37d417080270366574c24c80ed033e37a4104809500d2031408d884110c606f42ff841c85cf01bc6fa95651be2067c6f483e105cd01be00b8e052aca37c40cf8de9041202541ca8dfd018a046c013802d03660d7c478849901da01bc08981171aaa37b4700818b0b0637dc94690571c060f641f095b31bf1126600b8e05033e37a41048095072a37f403480c50afe16842d3859b109237fc7018e0111c612621c0c0171c0a067c6f48209012a0e546fe8069018a37d4ae985371092238c1c085a10b4e166c6ff8e031c02) (q (ReplayFast.packedGroup 6 0x37f403a934b2aca37c41a395531aaa00140d9818302fa0f640c28265104e412481782b5057637cc0038687013e4cac89f80ed1bfe37ec1b282db1c0909960cf8e01001a37f4aa98d552696574c12780851bf6144c262850882f7067c7008019001a37f49a595651be20d1caa98d552ba605ec6fd80430a36364481d809907d905ee00c800d1bfa4d2cab28df1068e554c6aa95d300ce13140bd9075013237fc13286872076144c7ea4265801a37f404c8dff0b3a44fa0bdc00d1bfa09942848265033e380400c800d1bfa4d2cab28df12ba616942ce8e051bfe1d7404c850d0d0e05ec3958df884cb554c6aa819f1c0220ac1278dfb001a149c6fe424f8086146caca419f833e00348a78dfc82f700649a595651be20d1caa98d552ba6019c00281b320d6416400383d907c2413c0bd8de8833f00342968dfc803315fc0068dfd00ea06ccaee8e050032380c2c2858b1c0237fc296905f243a1cec2e34019abba38140068dfd1b6e37ec00c8e010a5a05ce34e927a8033554c6aa80cb001a37f49a595651be2160428d8dff02e64caa006c00503660034065801902d344740be400d800a06cc00683d92b2e099400683591bf206cc1018ded225237da038c3d9000a06cc0c281692b5d003613280711c02554c6aa934b2ba655946f88347049e0034702880d0a2e37ec15d888712720b9c0cf90711bfe1654a5f90e10daa460a0cfc185000a06cc0b5819e85cf55946f880711c02093caa98d5526960d1c15d888712720994ae9800d1c0a203428b8dfb0a2600140d9919b1bde557c6f680c51bd208447018599223e39b43ad87d70e590996ab28df100e23804127934b068e554c6aa95d3000a06cc00c818302fa0f640c2957e849f1a3c127401980e2380400c824f801a381200cc24f0d0e554c6aa934b2aca37c46f480711c020d1cae981b31bae16441738513003256042f58df31c0616647e3864324b6208a127cde9269655946f883472aa63554ae98067049e3814347859105ce28fc8359059122e001c0b68e7a849f01c40068e0080e313c49a595651be20d1caa98d552ba606ccabc824f0a32160c702880d0d0e09946f9809f06ca03b40388de906b60d7404c897d1bfe1b3c6b9435d80ce245c83a8d911086209c4408007010a05b415a435b841e0d746fc4265aaca37c4aa98d5526960d1c2c195d30a32203434395791c0a13c4127800506b637e41b5826506ba37a48c7809d1bd608341008e03222237b21aec209042237ac70188cf0eda1da421787d484cb55946f88265012e160caa98d550a324d2c1a395d300ce00140d9891720ea210c4138881010a0ad40c2816d033d0d6eab28df104ca025c2c195531aaa14649a583472ba6019c00281b306b6245c83a88271102021415a818507c2067a1add5531aaa14649a595651be20d1cae980050366083c6f48359056a41244138085030a05f21acc20f1bd20f64ab542ed92261cb2170c5192b290b6e2d5851b1d2e44ec25f95950e22209c466855085af56c46f6417b830a05ea15ec34b20e90ace2c185152255093e6fe8df1056637bc1278e052af2561a159c34700da10142bf8005036655f470285a10b4e37fc701809909821aa40668847122e41d481a882720e61404ad683d90e5e55ca066c207042237b40668de8849f0d1c1b685a11bfe169c70186a9013210142bf80eb0366129c6aa8041298a36441038dec838f14c491f41738b56574cab840178cb21a12006d2fd1bea37dc0b982dd1be20ba40888d551bde01041a380d702ea37b4ae9876f0b3600140d985410f9a005c1278dfd038e003434380810ea6209c36a8889237a49146f48df312da53b404c8dfe849f1a7489f84f50ea61b4c26887030d0900361a395d3000a06cc0e384fb237a37a40c5896d215a00346b841c784ba0d1cae9800503660adc8248827215a06140c5819f82fa37a200bc005002e380c004919d1bd105d608a81738ede166caeb4139898a3ab2066c005036603160d0817c818714d42e040738e0a0d02037c2072515005e2c78dfd0a5e226a004cded1aaa062c06180cb019a002403980171be237d46fb806f1bf256cc1ec903e80df030c0658073004f4e746f84009aa8a06cc004835f21e5005e0d9807300de37c2004cded1aaa37d4004857f036603b40628df1004e04e41f58016827337e42478d550316030c06695691bde1a7c44f8f9d2b3d03160d9806f9d2637e43f8857f0c85009e3f880178afe06cc321400986d20dac6f88e931bf1001601a83951bfa005c6f580050afe163c2c481751c05001600b8deb033e37a4062811b004e00b40d981731c06071c09c806f1c0a0b842d380ed000a380493290ff022237b46fa8d5503160f8a002c13902e6380c0378e0505c2093c0e383951bfa067c6f480c5023600246f68203000a237481b8d54801304e40378e0505c205cc701824f038e00246f883951bfa067c6f48069018a009c01695532976563c6aa8df510860acc47088e3206a20c43a8816901090ace1ca8dfd2b1e01bc70281731c06071c2d380171bd600d45278175870237fa037c13902e6380c01380171bd605d46fa90ff1c020e546fe80091be21a3c12781c7033e37a4062806f040637b4aa9838c82eb0e546fe80091be21a3c0b98e030272093c0e3819f1bd20314013802d00de080c6f69553239a) (ReplayFast.packedGroup 6 0x10344454df782da14da6fac44f0736092c25c48e9a5c6137c47443eb84360faa6f9c45524350b2e165827a9be3246c323866e9bdf49b43e04ded827a14da6f5c7170f462d426f4c16b02ce41126ebc70b089a0e3c92b4dbb85064d4a6d2cda51a961c846a74da58e261c5c6a44d8f9a9a354c3888d509b1354dc6e24d879e1e3b540c58dd09af7024c03380f1272535d643f883529d642626b8c207040a25aa6b1c649214e42347774d558dfa1bdc1b2875696a31e243af43818e2e0e02434c8691c12382a529c11304ad28f638b8ff1211a1a4a505c30f04f527ee997923092fb428c8c5496d9dea3ad40c58daa92cb0bd41b382ce92bb087c24549538c422d424a8d0f70369252623a888b9116505a478c24d11e1005e3818016927b200422191fe9273160c2dc493780921384a1280a88d4b0a0c35249158506246c453951d0ce11dfe323877f257a1be20c9c06900ce064a489c6ad22b123d678d8f2307c23aba478c39b097123862a085be9177056c2f09414913f227c0e48d669143080c11c489f889207e244ec18d1b0d226e2358669200200840b0488b900212cc25894bb0fe921a60518e091d560c6c760486381460c5c71b484ba3521422422c1070175210e3899454907f1ed43fb482f8b2a157a411c58b24bd2036170858326bd1dc60fc805903ed1da602f805b03f51d4622383092a4a2814928473b908a1d6421c47378e0a46fa152d203054a0d62397c12b03a11cb6095821503a11cae8d4850c8e53106495a46f58bb617647dc46ef8dfa168498446d9a66234d2359cdbb1ebe146c7ad46b183565532357c70925bd1aa63828309088e0cfa352c91b114e4b9c338449982b2126233fc7330fe918fe39b915e8c6b1144a39460188963dcc02f90048bdf05641ea45a58f3e33a22a9c23123ed153622a81f68a6f1f140c7882112c114bea2487608a23114414b94e8894f16c4660449da7a22c3a24cc2a3001d11ae01a802302c11076050859f24f910163e787d309610ffe7688e8b031237321f6c22128850fae7f08642872b1e343ca8400871b20149b682d909610e06324867e86c3174c3cd922a86bb1c443af435b876e09921acc70b0d090b9e3878a1685b7114c8f942658892099216bc0ff20550b4e38292c906721c3c96942bd889e201c8da42bb8e061c2c0714265a3da50f4a518600838f089c32141bd8e0a0c2437e41b382be4ea4007419f842a4ad409593e482f71e4c3c583fe82d316141098916823304ac73240d381fe0af2066c1dd20c9032e08e83e1110901e622784b480e3014c8ca4027843e52a200cc10123210036225900480130174a49400783da1d5c2d086fc800b06f46fb8005068e0bbc6fa4005800e0014ad080052aa6009c0038119001237fc00c95db1bf900260068de92aa616342c58008804f01c400280cb001a37a400380ef01ae554c6aa81b3022e044c2358e011bda38142c280270316380c6f88df72b664e746fc4071800a0f640388df12b3a00346f480072aa635547009265022e37b449e8df480e300646fe802721c63802013c0191bfa16142c38e031c0a1ac40e34019801a37a400395530b0616442c78e0124ca002670280091c05003e1d88e68800b06f4aa98d55003237bc12e800701de0014013882720920ad40388889001e37d49318df3056e00346f49577086a471c1048dea80e300646f7825d004e209c82482b5000a001c07795531aaa019c0389577122d009e00c8def2aa63554020800d1bd2001c07780d900fa062c6f69265049e0b844b28dfa80330ba46fb400f800a55dc0068de9000e044c6f68203022e380407780d92aa635540338917209e209c02180851bf614644b24005801a37a400380ef2aa635546fc820f000a37d40898ded0316009cadc8005800e03bcaa98d5500ce00346f48df9041e003c83a8881122e209c06680d9003237ec0028df107c24e7482c875102f61a1c03c82e1227e37f2002d5531aaa570c066800d1bd237e410795531aaa019c00380ef001e245c41380191bf600140d9904f2b6237b46fb82d302d237ba00cd5531aaa010c0cf400f819a37e40068de9000e034c00280970132000c0078df31bfe00646f7826b1d8a37ec0cf882720920b1cab48df0833f001c07795531aaa00140d9824f00fa499416b4019813237fc066800d1bd237e4107800701de554c6aa819f1bda4994ab28df107c225dc00c90491bf6209c29d95992b09067eaa98d55001a37a4107800701de00140d9818b091e42b441688732b69033606681bc82d3001c06c816882e305c481e90ac82f7001c07795531aaa019c7009265022e37b484f8df482d356646c78dfc819b00346f48df9041e001c07795531aaa4e741ec800d1bd237e4107800701de0364aa98d55031637b493281131bea00646fd91d51bfa14641ae8003001e46644fd40198086093c28d8d91104e003c82482b4801b00140d98168800f00346fe817b000e168c0668e02800f05ec0cf8e01001a37f403a95651be24d2caa98d550366001c6f4820f041208441018df91bd6380c6f6925b013a45946f98e050eba00640c28071221e3a4200cc00d1bfa4d2cab28df102f6001c6f4820f1bf206cc1048deb013a01d41088e0322ca38140cf8e010eba496c6f983472ba6099441788a32b1637dc1748dee800f067c7008019001a))) (q (ReplayFast.packedGroup 6 0x11140e4920d23da0564894520f92824ff28a8cc9517ca45445a943e580ca42b41f28038a41b003c1d8844503921da4905890aa3ff112490951f789024f1a8f9c6ad0f2d478e1df83b102c11ab603286aca3b31d044f351c9893246821e8c06507a1471e032828d2016199485e51bf87da1bda8dec4830e921fd2464c5ed11924ff28ddc0b120dd0b9e17b82e6a34f1c143ea51a180ca37048f683052159467654a8c97278e2f920b8c0fb02e13e467c887bea30704a40be43b5876a05f27a5c5171e953cde3288f36a2ef0ec49064787897a138220dc4bd0f0d0f5620d92b503525022120d17707a908ee0ae9182817f090405f823aa3371c449fe4d79889235e28c8c125232146662c18500a32b17fc2af51938abe46462ff81baa30b0a5c007518385b645de3ca85e2a2df1c2c7db5167852e0b6a8afc4550671456605f807e82a3054495a514982ba4ad289dc3b11d8d44b60ae84530bc61e541e9512b8cbe1d0488c4fcf84963f3a894c795215a448e187843ea23b0184a0551138e0a0c24905843d0f260edc11387d50fce47aa7d3c5d31f4d443e21b87969293110c23a8dc31291441e9e58676a1ff109480650f38c6e2532478c42511e125469208950a1db08d485080fb0329438ea4d91c52315438638886db8db61d7a86ec4810cfd436e2b68934963f2c3c5848629163d417e2a690f69fbf02747ef4bb9a0be2ee286cd0d91c92040c71e50d981ea03dc7af50cd83464d12863c3151c51387604980991c39183e307859f29193ebe04e8faf217a1cba862c447087105563cf8154a0ff16042b685b720fe02aa860cfa30bc542f63cb90ad8bb6176401c50ab89a6492a84fc5872b35426e48d892f25ca15bc96d508f837a16848f5508d8c460c7a845ca49295e01f283dc7050cce0c1c37c507784223cba838d5351b8941be2238309218d23964728cd08d1b1684346506b839e176c09d4db9813e36e2831c095217941862c0810100de448a827c0fb00ce0d2c2c8904ea0bf2f2c3148bb4a0974f3c69046db8ad21b6a7c9c475088610e253bd02923c63c8253aca7d150229ec53b8f9314e91bfe332855d0dfd1bae3c886eb0c3541261859220a07f037c2ad86190c3645943c886fea07b1fd4a5d87f680fb00fc07c818d00f9369604b834520e9363e6d28d8ea077200423a8078a02f0c2450b50138f2a17542eb900b05b540168628ff09b3319249714d17860e199ca584cd38c42334a67cce7520c641da676c7412391334e30f8afe980b16842af4bfb8926426c80c4b3585160a6401c437d81fe0df4a70823e96374f2459a48e58c462c6a406cfab25051ce617a8f9d066d0d3e1a9834f1e610b1e12e8d75058d1cc67838f091b3a3bc47858985097a013c406451d98be2c641188aa686d33e741678369142d10a609995c480eb0ef403a41558f421e6c60240758e6217ec03a8cd319f213c43cf85cd0c3e3354314842880eb01d42fc850901be05247ea85a32402143427a85fb0f2a13c439c92e902aa1f3c8e485e309b213b428e8c9d19063254a958c988a3b4f84472851d1a3a33bc2d8879f1f1d147628e85b119ea54ac69548e5996e332ca958cce8a3b147447288e71236257c6cc473180ea17e428480df0292168c27a878f0e62404c3fd47318bf214247ea85a3240232245fd80750bf2142406f81491faa168c900850d09ea17ec2788d0b19d234242d28ced0e62389c6839037094e3e3a676d2010f2a341467686b720ce341a676cd01279654aa5fdc0750bf2142406f81491faa168c900850d09ea17ec3c784f1202e1fec6448d1717f6345c6768c890f2a40ec6838c89207a1b1c802503d8d6e40da81dc4a7207533b63cf879b19d940ee9e58f8e97f71e543988d070bc60edc26c84a717f63e3a68bd3311a2d405e03a85f90a12037c0a484f51faa1e4c80b84310dfd405e03a85f91faa14242d192010bf61e548098155202e178a81bcd0109be330280bc4d909da4012809c5f91faa14242d192010a1a13d43ca807525d21f3c3e885e302aa1364276901282ab037c18541498292055401c50138bf617e4277806300ba0ec4218833f1a0234245dc921916d5401668086d919d254ac6824e69840239a244ec20111390b1e1a982c68a0b163c2825001888e53c27fec44f26393fb6226920e9fd3025ca7b4ea18b0e3a82755c0331d553f9e227906e9fa716249bc4fc18ad256ea796c5831e5919fe3ff867e80e306ac038450b842e142a062c21701893ee620f9356833306647f44f51881a5402791c0f1299d0e5e1cb91129e0700f4a734eff833a469a510c5a1144129260ea8a48804b00c40124cff8f7a33fa74dc7091d351ac62a186b08e5b079c39647318e021cc2779c09328e1108e403842282af120c0ab4d6188923582760c3bb28f524862c389209d5b1e7c9a74eab803e520a3d2c7a51ff9009600e802499ff1e6c67f4e9b889a523a74cc44327a93a5e31c93669d270ee49dc4e91898a5572740c10723a139f60838e8087db184c1f64e7b80be405a734c0f32a59399610494da87f7162c2b4854f0c0a25a21fac03502fe0fd41fd91a89c570c5ca6f4e0b80ba131c2774e0986ca1bcc8f34e058a5a453a6bfc78d1afd380e9b58f809c031e2c3c9872a9bff056c0a588509b3336649714dfd8e123eda6fdc7950f1a505c3088e2a9bf3) (q (ReplayFast.packedGroup 6 0x1ca2119cbe505ae18ac99887a12032255c4b18fab1162232c4a989971406280461b8ba515f211748aa8e352372484496c84910b2608441198904932f2b7c80c89631196255c4588fab12b2229c3d0845d22aa38d480f922317f612443878593186a081c84a900f22ba077c4cb93b692a732945a38c308c570b5c56f8be505ae18ac64d901912c6232c22e896b0c4e22e438787170e2640241bb895325262d4c0d98db324a232624a9caf712a62afa57bcaf70c4232344f38c8e95ef2bd44f38af6968f117480c88b912c61c3c38b871311963284651900913ce0ddc5aa462ba6620b5e6458c792392074c5f28389168e30b480c89571f561e8422e91551c6a164c8098a03140232445d2862b237220745fd834b05ad404e80c89571f564554387845d12c6232c3d0901f24464d2c61ad013237e2cda5a3c1c908921e8480c8959125e375461b8b9727e22d1c9a7845713aa10f42a482f70612476c61a534fa032255c7d588b91fe2488c3878c3313ce30d26eac9571f56256449788a7039200942248e350c4e47b46e08dd50f2a0bdc2a48ec72442476c10c8ef70ee204f4032900f17894d2e80c895708ba22c44ac88a70f42406c40e900f24222fec142837b10df061c43750139746279c5e24c8b87620b6c13e815d18f20e240128be50f42404a24cc3b10932482c0e2925098f347245f28c3108ba31e464591ef0c4e25aa63cc61f18f147261c48c9ea02749c426c90130bc544ee0e48449076244ec8e4822724412fa638787170e262f9c4f38be8a6630e2457e532f8aba1bda98fcc890c52320a640d54120252bf657e862319014c763e090190f422fb28dfc377201146d63a1874501d9440e1db8225044231d61a684068cff1ccc380867f22061e3c3c591bf08750e261c487ff2b1a46d45794af198ea2bc296fc7ff25ab37f48dac44923690e261c48af29293109c4a4503da07a2be26ecc7b51bb14b4e21291e0a59753943fa492592322494a2a52c98f6a252263bc2310bd92bc6578861f15dd2bce579862318ed48d622885e30482175c2ea82a3052200e28cec6ad0e1945461c1839101d940f63118c7c9f8b035c7e24afb98fe188c57d4adf95be188c614503b8fa21fd27fdc21703011ba60fe805d24690e263748475242e4b241c4438583820e127e5c24b048a3f2c6dc81c921cd0e26374844f10021f5481e870d07123fec9e181fc871311d490b844f10021f547fd903b021248d496f91ab02b607042f183890f1a1d1c3fa503d8dd240f41c7903aa07b1ba47fdc2490bf93c4e23a8333065e40ec0f490e6918b200424f903c915b22b4462856d0ad2390a462cf770aee391a456ce491f0e15c47bc48ab868a3cc2452c7530ff1217e02083da8e2b113c6fc46e9985e326c8ce87fd23ea112438a870d0dd232544528ba116a62f948a88283074a115c9a9885f0e82325a452d44b23391c568ce87af259632542fd8ba118ee1ff48fa87050f5e112430f8c890392174ca1e90f327f23d642a4813d0f2e0e8c4fe8a95190632645f283c702da1eb445588a5115a229c49688b1104223148ed92db26aa4ac41f4818f1ff60d4438a82051e254b2e1d8815d2596003a8ced19d192a4b4c9708c9ca5a750a42fe519d993617f40a990f3193a112464a8185285246745d050f3839247bca1e90f3222637928ced01b25aa4fa49698be509024fd417b8a7723394b563e28959114e476418492d527ea136433692e917c94c3e30f8c28a5a71f144ac88a727d24b4c32592fd89b24ba6461873ea2cf0ec48b352e7a4ca100a970cba1204e2d4a96ad3e10056325a969c7c512b2246c9728c98a267043c0474ec9a70244ca5d3cba726922e8a301c6031d913bde10f8ef6a59755040ae82a3052250fc86052c9884e27da6fdc4751002505ca1887f4873737ec7aa8614833f11d420c819f127a5024aaa839b04a144a61cd83889c2338540e883bf1c21067e23a8d770832067ca04406580ca44a2860c065218136e60328db89fbf01947ef4faf80ca3eba85ec065217942b603290ac929301944a44e7b80ca39ea809c065202540f6032903c966b019459a414980ca052281fc065207d4126032904893ef01944fb4dff80ca37fa445c0651115244e03289129177019445d463580ca18d237ac0650de90a9603282a4883b019420e485180ca214231fc0650c7d002603280089d8b019476252bd80ca51fa955c0652a4d480e0329202871301941c4528f80ca52627cac0651f290e1603283849d4b0194752528d80ca52ea6b0c0651ac1090e0328242a5170194a00527f80ca520293ec065292545a60329168876701941d9526f80ca51d2936c06528e54996032947688470194211500b80ca402a185c06506153a9e0328ea6a4c701949f9525f80ca4b8292dc06524fd39be0328e6ea1ab019486a51d780ca475a8e6c06523994596032916481db0194076403980ca00e27d1c0651f4545fe39987ff23d60c243c9878b22fe3f941f687f2985b30a430f8c2c8dd312049fa86e910bd49669fc9257a7021002928c6ad23d5487e3ff921ea49709f49594df98f6e019423b8df89dc3207c7708760a48f1ed43a0942319d931d6311862118e9444e2239112a4570c249e681bca433019422481c9287a15747535213817a4b5c02c85e293ab11244ea9426a41b04f4007415980ca) (ReplayFast.packedGroup 6 0x8b411a813d242a376a115cd1b19e6090428e8375027a00ac26c921527cd06460b68df7032208ac1178d908e47188c54c4235a41a08b60b68df7032208b411a8d9089ff194439184ff0d2111465848623196d0f3e328872513610dd66fb8aa68483402c0fb87bf12b2229c48d83cf08a2090463c87bf12b2246c49789611042258c4658375186a1efc4ac891b256609f49068bcc86eb2da46258b0b153e33ec11892b30bda0dd2228c1f70f7e255c22882b715aa4d5c645445196162edc2548a9e8483402c62e900b03ee1efc4ac891b114e0f3c653829708a209045908ded155d090697284d9048204f45e6cc911bee2a92530cfa3060a4c9a1e7cb2918d234dc5308cfd15664ae41188bc51bee440c09e828d053a4ad47d183ce8d731c2c14d8359292e1ae432d815b12090ade51f8aaf056e2f3214ac29f05294aae3ff8dfca4df2edc9ab8cfa837f05fc0c08133037d077e0ef85eca47b2564453895711864d0a15bd095056e3a0a881ccfd156637b463443758462154c24b91810326116c22c8375062a476c8e0945495ab2b549ab8b2098832c5c6488c40854b114496e82a502be0902336d09509b219b497441cb805a072a763d5471d8d126623f910284671ef411943d59b6612620cfc3d5033d468696191a082b34b0c0ac4fcf889a3f3a84fc103213d38ae0788e2a9c4704047114295a4de550414a512daa8244b2915c44724553fb64028fec9d5700d47554e1d812a3872214c3f3085137a60348de89177177c45d4127824e48f2377c6ef0df10e36208838c819701ac065488580d62212929c06724a5108e227842282af039c0ab44a98f4212a2431c36d10c54a8607f95a68033081c00c510d81fe44327cad54725553aee38295208987041c2614e23840e08f26e1cdc31d750a9671182a49e6f370c7ca4bd98f523cda15bc04b11620e9494b82b68c9b136c326866e95b34ec49ab8bd925422b629afc5b11f3d4d5e3e28959114e246c9a7c64b25fa4b929a5c447269549beaa0926e9647188c59152d984624b629a5ce0d27294b869f492e527b52e963da8ba49bdb003c0b682311bd92a5e3118a96974b21445d2423baa8208ec97082daa20f404480543cf84fa0f3c883500b8d86419a1ebc9cf20160f5a6eec6470f26377433843d18832112c3ca85d70baa0f42921c4d915364ec43d0938919b529be9218a6e858711d4965427b858609ea998c1530a990ade09f82b6a48705b458a862118b634049219457242919560b69376856f22c40b692b107d209741a982b710fe203c32a85cf10310aa63899450852b057411d85e305520a5298eca6323ca2972936c851168d330e0c091c5042e12ca4e5c9cb0c46330a13dc30504f5422e4008475107d3a9e0ae923509d6139414b926c917f1eec3cb47e7843e1f9a3b5c60921151abe0e6861a8397111c01a801f1f2a3a9c18081cb01d911eea51922080f31ffc06a847b048a1abc03c82210ed622fa0fbc79d03ed420e8418d02a61b09f48dcd1b9153541ae1df906aa25b0574229912d07a64b8627584e507653b1e224830b1d8d2a6e54d8ad8a54308c4542495d876211147ec929b12ba3fca94dc3b1088a3f648f38438987f039c188847388e63652573cc3f0c462b9a949c72128a130060e4940c83ef1e7c3d08c00827711540e28d6103f63f940fb813b0162128c986925e991f323c19c4295852a3e8a8dfc4e7007125462128950a2bb038c5794b13a2ba2c1430f8b12a2bb188c3108cc89c234a848ae4cdd844238424a8c44f02a609240fe895103ed2c9e66e8623164d46e684a93aa9537188c5f74a6f94de188c54d4bf195b6188c5f847dd8f361f728b8c45d2061458e805800e835b06a40d684b2a1e30edc3cb50e98252428a833c7bd0bf9412e24094b6a0274e04a5b4d79942e456c3a3855e99b3187c5b54cd78c462c5a653ccb90c462c2a57ac62315e932962ea8ca38bae31d2650c3b7247531d6150828f00712e7e094812b18e92b3e5cf8623159d05e60bc847f07f9324658b82311549323e976833c991b036407482549917188c5d74c7995d231063118c40986b2c843118cd69863335c91d8cd8985b1c3c9834bfb8726051a5f5cb170c4633325f4c44308de4a6a5d4d04b1a012e9e0cb83fc974b3e8c3cb4b5b81aa50d25aac05d03f92d1e2e98796963f014c2f14b019f464af257ec141163d2be6182833895ef11f423f80ec939f057c4e74abf9da2062c6e64a03876e367c92b834c8e8b174c3a24a01876e11bc87492f4939f053401c49cb9622187c5804997a702101a4a9c4811af11d2e3a6874b01d924160a580388e8b4ea489e472988de1034978462b869205a2201c1290805180e223946e846708cc30192e1192908ce1198af3284217f2301caf319360e24315931d12be207c4ac892f123632543948c990f361c4c833938925661d7c9aa804f0c051ca6119862b192a0e2498e848d12be207c3a28729263a2564453879b08860e3c3a1953f028e09f414c828b174e49c48b88fa3277d1ca68b187288e8b2fac4e589cf17d21d8445c88250ebe0d2408190f08e870ec420c92268e531c1418489e728ba1d0c3a2916901da0704873462b84660e246538bed0f4218ac5d483a5204e4c745ad895912ae229c80d827d071e051c658864b2712542c40c462b87122bf411982d782ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31e666d88e52776506c9d74c5f9a3e25ac6904c5da0e23b2a61fc41905ca3f6260bca9f15e51d0e9848d5488e710643a14279982e112c13c929508e61cba60cc72d1aed305e1d8844b1caa30fc3974bffa5ea11bc5f0d38107f91a7e34f82f495cf2aa42d88a988e872b9c7ec844b0e860a741468db31f462b6c33287c921012f765ee8daa95ab06247674743a1fe17f436690ff0e8617f24eccad513b12b6e1d98ada894f2abc84984a697bf57246c880f11c912f7679f85191e852f6e00386f897ab2f347df80070cca3f5a5e6c6f90df602843564a6f94de3c2a5c6cf711da60f847a24b6996d22e325dbc6a110952e5606b80e704a10c96192925c971b2e346d84b93a63e327a5c6cdad0a2a36ba5b4cb690a3614647a44b699e963d32590c03f007a001256acd5715a92c3e07c823e92cb25942584b0b8e262d4254fce03153e4e2c6e64af984ba35d4a894ae7a1fe17f23a1c7430d92112c386922495b7273c1e94ad9a47e49ec98d4ad5995632ca557ccf51a6618a46834a9fa6c214546e34a6f8a363c1a530d35b1f11283e19587d493b332a465849d3a6c61f024cfc22d0fc72bfc310c62119811c8e5ec8cb68ad715ac31194dc8ad72b043108b5e8a43174c28ec51d098e186a1f3d1db28aa12fc2c6931486a31edc1a8416baa322ab2014c029181e00a40b583e71536500c0a9872287cf00a40b58a9b02a62ff43cf9403242a13649c48c0a805300a41f380e319b50f9e1f3802919b513fe09e852087cf00a40b583e702a6333c3de86c70c3e45bc40490f31a090f9e0b58fb90052333c3d084ff0f8225644538029178a403c84a804b074a15ac0b5815312ae22c44af88e7030a34ac9f492150bf233cc52284d9046605bc7c885b11f1e0f9c6c1456b80524aac2b58455295a44ec9f4456ba55613fc01487a10f824fa468d8dd51a5d13fe0148c5e88a3027c04d833e86eb1c2404f809b2a7a0cf21a8c7ff0fed0aa68f2935523b60d4494c42419ac2090401c4029805240440b5422d8c46187c5874029805208b40b593ab02a6529c2b59254805313fc116816b0052274c47285f915e611443d087c112b2229c807813d05524ebca53895f12562f645f587b50fc6188c3108a0f06ea33023f1c7a10f822564453900f027a529c4cf8aff0c3e2c3c1bac5d3242a147427681cf24c500a63d087c112b2229c807813d045a425413e83a512ae22c43de94a713a6038c3858455292e52b427691f506ea49fc4049337060a1f8c01449d38d8e08b2393c2f714ed08b639393b1045a038a393c22d26ae19b607193aa845b05ac3368bc109fe05ac116866d0e4e4ec21f3d04f0a4505be22d816f07cd1c9e3d087c112b2229c807813d27b6347415490f31a4119b63d087c112b2229c9c4866d2756054c4e9422d8e4e1e843e0895924864ec49d5864b04591c9e27f816b01c6054c4ec868725561e843e089631196274c6908bc108ba51448c090090e4e42547088a391ae24eda4ecd2ab02a6274c69092931a31274e3d093572712148492a49b18e264b1231ac2910c6913fe27f93b48e6300dc1c98b350e12111c57c44ff82d613fc0a993df0e47529c2b5c1c90a3b174ca42894c89ff1e843df8959123605ac2fc8c2f18b650ec61e43759f461e545308305055a45d486242fb8e1e50b215bc15b0296480a120c1c51dee4122116c8a7074a513a115c7132836411c9bd90ef0ebd06461a48f2e831f02c4076416b82d61b2c833416b8322303c0b58191153505ae0b58191201607dc3df8959123608d426c92e5181505ae115819120ce144c80581f70f7e258c46589611042257c4958959114e08b41208b9315b627645438bff182e08c42a9814121da13fc24b81950796063c1a4804102d63642120c22d04560644833900b03ee2e4460682530f7e256448d92e509b24acc027827d125e479432587bd0856144c4b188cb114e0a0456c8497118614c42a0854712963c246d187311b3a0ea427e9252845f1c4496d856b0ebd08b60c88c0b01c60c4c0c8900b181a402c0fb87bf12b2246c97284d92566013c3258191125e229c1168281118644e41d491e513a62fbc26e856f102a4d548ed88910e4a0bea116c19120ce402c0fb87bf12be207c4ac892f171a1b3c8708b9484570644833900b03ee2f745ef8c190f7e256448d8bdb25ca257c40f892f17ba2f5487086cf17c1064683386cb0322402c0fb87bf12b2246c115822d045e090411a422f845608b41178c5a848313649728c5a845f4d5c5ce422d98be08ae0c880e3045e0644833900b03ee1154a56822b0a76090428987bf12c220844af892b12b224bc48d82b70ca20f3c27f923d17824acc97291e5009e495490a813d045a2a0a15bc7bf12ae0adc9ab8bc284831efc4ac891b048213649728cee84831efc9378651247a2ed2117c191045e038a11acc81216508be0c89067201607dc3df8959114e1154a56822b178a403c09e853b242a4fa2115c4551d4d064683386cb20ce402c0fb8241045608bc6248ae70f7e144c4ac892f12364acc97291e5009e13645728a910f7e257c49584ff079e25844108191027a4854a94422f84560904833900b03ee1efc4b0882108a208bc9218a6e845f07dc3df895f125613fc1e7851312c220844ac892f114e246c95992e523ca09f402784d90cda08bc3918a6c845f) (ReplayFast.packedGroup 6 0x255c7d5841f164e30d48538d1c883f1efc4ab900712b2246c31392c10cee48c43c184d909ae13c42f88cf08643258c465895f103e256444a83771f3e17b4190810103c215e4054862510790f3e0af83af046a11147ec900d079d0a9695782a4879f1edc9fc848120250e0e1d78db3238d0d762d38d54852b1c5c9fe42358816057e0cf80290f7a11140ac921f02be0a54007829d051a0ec471f8db3033e08d4828927e852b05740af406593820724032879682bf0ec40af844506ba115c21d92b51fb20a7413e8439061e0bdc14a93b1201a2394095813d076236cc0ac8ba526920e0c54d8c9119ae37dc65b415f91ca0ec4222835d08ae10ec21c830f05ee057c1d6c2e9001d057e14a841f076236cc0ac812b27620e0c0af8ba503ee1f044af8963103e232c1d68ac7162e2bfc7cf857500550eb611886230bda2d821c1ca8514f21e841bb87c112b2258c44a88cb064217b40f08a6c86bb0e0c14a900d06b90e0e20f829506bb0d744728a9b0f4249a49048231158d0d7654287a114f248245544295833e4ed2143cb4b18a105660ac91670529056614386c7052a038c14a819f04f211141d88db3050e1084380815905b6057411a827d051a0a7412084d90996132426387990dee1c3c9f087c312b2246c33b87c312ae3eac69093df22aa302a14ac29504f210849dd4295833e33f461087c312ae3eac14a870f276a4ebc8aa8a9a852b09e4210819f050e0ba414a8a6e862b395410f872e854b1ab45a342958e02003c2228db325ba057c5e686ad061e1bdc4e7855d133d087e0738311043d0a1e1e78287053e003c1d8844504f210840cf835d00520a546388d53184a107c55d8d4f03da363c6a591550ca225bc49782a526520e0a152d15512ea232c4b7892f08ba353c5c386dd0dae0bdc2488231087e0c5418b8b3303d638b214ac287052a0a941ae819f005209e42108b1a854b0a1c36583ad050e0a7c222819f06ba00a413c841f08420f3c6c782a509ce4b746728877089600a44ae933308f521de182838288f72ad460f92d916550a961ae819f005209e421083cf1b1e0eb4143829f083e0a9423d844b8896117453f8adc88f72ad45c288c91655112e3d18ff116a225cc40f93fd16b216c45b143cf8d7a0a1a1d6c287052a067c1ae8279084200a4622862315d50d760cf828718be0a7c00784450cb20ec45bf80612a4605348df428799fa067c45f802904f210846c7841f08960e0c17b82871a9e352c6a08c71184a354c3d19170850f067c13c8421083e33ec67e88bf08960e0c17b83130052363c28983c108f635446a68a691a8a299c6398c270ca2515452387ab126224bc48e88b51252250491883cf0d221a4c1ae8761009e12f42c1825d06f60a1c43b88d92522245c8cc83ad02dd11ee0cf82790842107c67e88bf08960e0c17b8313076211140148d8f08f627c44f99167151a11746094a8d8f4640c45588ab9200927ce60f8d490f4e45c24f8cd3d1a72306c3289405206653ca1c1c297001e0ec4222819f269610fc06b8383066e07ac88a447b805231bc6358c6517c627c44f9847b12de25cc48d892f103e48c4790835d0b93550c3b0447ba4763fc4853892f08ca118c4a0912706b9112e0148d31089600a423d8d511a9a2e24639919b1282426c673447b8052363c23d80e31596172453fca7f151a23245a24a7f88ba407c80289730462207c9fe8a7e95972ad460f954b165517265978add159650142e4919a919308c4464447b805211ec0718aea88f7188c6224159876211140e4847b02b12dfe505830f057e122a45fc3b1088a36cc67e827908420ba416e800f25ba057c3568a0b1f4622fa55cc231165d09ee331827a889700a42258ab91a822dfc60d8d4518ca4cd48aa448b8872122c10fc439043e10fa67ec6c319f52af690e91370ded2ae66328c1b08ba3512434c86903123562225c44b1a812ac655c8abd20622ac255ecab915761c4c55e4cfb84f2108420f85fc99cb36cc4e7916299bf4804a5e4cb380ae023a16bc66705ad09e6222827885af1ab416b809f179932c6599862319c909e68a48278995707242ec855d0c3532a60759204994f518c7364c5f853e005a61fc0d701b21d5a16bc1ed0d5a1bc437280dd05ad30663b69002974f157426b4279a01a09e24aec0291b1e35346359155183d1f1e7cc8c9c87a71e4495f8fa284f309e436783b107a6177c0a6819f04f217dc4048fd90faa36cc14e829f052e1b0c3dd919d0f2d09e66d994c304f2106636685fc84f310640cf83b11fb24ad44ae828d053e05344e780e701d609e45d392f90e1a1f543e38808974f190c9004a6f80524eea37fca6f1b3910667ec828d053a2b6c3328fa307621e5c3e485fc8743039c06a83a084f30744910419f88e61064896819f04f1112e6a287131a7909e687f841922ee057413c43d78dfe233c1f243d1974e12ba16bc665179a3f5c3ab427984f211bc6d9814d1fd60a7414b828d08322ffc1688c1884f30b5c13c43cda90e185a13cc4730bee4eec65384730bee1eec0a6844b1b663fac146841907ae0f4461f83cd052e0a7413c8b4709aa185460c862708ae317a13cd1f304f1329e3618472983312bc6ca8c1907d62e541f28310983330642574c8b99be188c5954c5f853e4cf44ac891b1bba317a559d27324622aca640d0831a51)) (q (ReplayFast.packedGroup 6 0x4e442409285260e12642d3863d0ba643ec5a39337088a196c27684788f3301941af87b72a46005c32c872389da139c932953086bf1b2c1af46d792b224bc4af881f09af336c117c22f11c90d7e1af86c70f8a257c49584d715e6239466d84e98e462faa26bc35f0d8e1f144af881f15e64ebc47289b119b511e690a81490bf9103e0e7852086bf4ebc00b819d0d8e13a426c832119fe1f044af881f11ce0d7c20788e5276a2fac7cb871709ad103e3e0895f103e103c23c8c7d169a0a5463d44798f82257c40f903d08f21c5c57a440f986e30a4619871708f10d7e67f87c112be207c1af8b4f190e321414a8c2a86bf33fc3e0895f103e103c1af8cbb16ba0a5465c435f86be188c9af8b0c881f3134625905d18710d7e561862316b90ade3c882b70bc506760ce838f06be1b5c071435f8d7a067436b8065081e1e6440084770f6e365c1af92ca8f331b5c207819d06da1ef463c447b876e110c237923304e211ea207c39d03390b2e1dc82ca833b103c3cc819c881f01940ce870b089a0d04237840d095e3a0405b9496833b019436b840f076e110c237923304e211ec0ce82f48e87518485183fc881f1034032419d881e12bc0ce91ca8daf1af43dd80650cb2005c273952309da499438186c7081a222c3a186d701d60b645ed844308de0c3c6e191ca911711dc3db8d97255a35e42008383044a36e236bc7bb1116113c0a387030d8e196400b874301d62f6ca9186d69117005c36387bb09d24ebc44588e50e2e4fba445ccff0f7e257c40f8825155e2e4c3af8f91094d1eee032801709ce13b43dd4877844a25323ddc44308de48cc1878f948d5f3a0425c40b588ee1edc445406580ca02d4014879900ca038c05a4065816a1b1c03242bf90023ed2032c01709da139c32c95230892281418586af061e0afc0328d788f331c2c7db953b0c4a139c276813b060a375a09dc30b1f4600e42f0813a8e930c3c93f406588920c2c032473590121bbe38191f48daf0c3c357c4ed09ce00e42f08635838a503215fc65914161af415f462586b20adca4b45f18e66285a1b4cac70c462d820fbc5b1174102d636388e503ee1f144af892b016a1af43658cdb15e61c8c66641f7816a1af40fb87bf12b2257c40f892f19b608be1178cd6857f1c0c32c8f9d06d20afc5ed41a5993e16c466a40b58d8e005c35e87bd016a1eec38186592a46139c276830b034916a638192ea8a2311d4221880128120bbc25a40b58e0602d440087d5088602d2275c3090ddd0df61a4848f06f90f4e75d805d0d5102d605a8029064319647ff8eba816b1af436380b50052005ca9184e709da0c2a0d2c797168e0f4c3a1830f01d62f6a00dc25d1aea006a05ac029002e178432c84e90b7e1c0c55e84ed09ce003c0d288e503ee1efc4af881f12b2229c01480b5133e17fc9d593b515364c0c807804b09ae1c3c50b82f706422d8226bd3fd16c102d657985b11f02188c05a41a58f7a17f432c952305ba0694505803920d6267a23cd2c516a64ff456f444b816202cc8da83ce84df13241374445a40642f2210c2310911102e3a08a16875b548c0d9438381aa16a218ac59b0b321fe214fc92525650a7670681d084df09bc8d8428d8ed2242a0d9c7490e8e03b20acd54102ba48d427584e50c6a00e20a6c80108f2531a05acbeb09f62c22007c0b5088a0ec4007840b0f720b24996901d02520a32007c0b50d820a740ae80b502b21ed414e800f076236cc05a81b3029a49b2007c00f258d0a761d692b4851b066ca4540b58842452405a427981a2023a0cfc5b1199502d605a800f033e1b349dd419f833e10847ec84450762489c26b829f0e1a1f543e58808816b135c2108fd9053a36cc1468315215a4ad4222814d15b6112c18a84211fb20a746d9828d215a111456d855d0c36403495a814d0762135c13c838308f60ab42108fd9051a0a7495a851109ae003c14f827d19622c9458d80b51915135e2108fd9053a0a7c14683b1244e4ad426b84450a2250e218ac421256a3f64146829d0762489c222831509ae14461d88db3029a3e8c356879727421ebc0ac441f883e00e2210c42102ba0eb2210c42109af003c9dd429789d6485211ac6f90df619942af40e1a9361fda007c19f01c214440148297046a0ec4007920b03d61aa20e1c639038508d6070819f0a2200a414b823505c33aec02c86a8846b4614070415f95ce2a52070c15f046a0a7c070404180820b8211ac15f053e067c014865918be548c1d88fd9001e0b7450584e7139d057e11a815f0f7a132e36785fc88f72f8421d444b8e020f3c1f2855d0d5e1cd432144398c7e1be220fd0ad174d0f5e01c855d12250f3e5e6809f0d5a4cbc01c4235846a40321c1c43507ad087e81690bb0169057e883815f046a3da40cf83cf088a3f6495a827d043e377c17b8cff0f7e256444a8b132a523e6c2b5421f846a4ad47ec814d04fa40341e7815f1ed20ebc0cf8383043e115c20f879d0f3631b45968553156d107e22287bf12b2257c4ab892f103e3eac20f844b0872319a10fc3af088a3f64146821f25360b146be444b986a30c491d8b22887334ec6a18b81233634fa20fc7bf12c6232c4ac891b24e62acc9188d4717062ca463b8c68870708d495a8db31fb20a344e7829d1f46053413e83cf02be3da4356838307ca15743cc86270f7e) (q (ReplayFast.packedGroup 6 0x24bc48d880103260afc169838f0e0a2f1432592b304fa0b845d884751e260cdc17b86dd14ee1c3ca168bae85c308cc3e289591236064c15f82d30e0a2f1497292b304fa192c1c7892f1e260cdc17b856f0dc10b4e0c98233057e0af4335870d089e11d42454233846610845e581930f8a2564453891b14ae305416987a10aa634ba169c70505c20c2429b827d28ba45a418a8670855b07242e985211d5108ce15e901912ae3eac4af881f12b2246c2108313091a064c169862104662834504822b092e333a119c2bd08420b4c310901912ae3eac4ac891b032613fc24b8c0f074a08cc4b5862723de34143148cf2846719ac27f81932032256448d89571f56125c5208a45181e401c458879b0626123422b846508c6148c11985f9154e33cc3d2816d1a0a0fa40e491ef13aa262415690e71eb2189c93c8a210f1e1ad47fc8d228a4740644af881f11ce1e6c26f85b1258a0394291871d2161125e1c7844f2a7e125a310d01912ae3eac4ac88a712361e6c0c98a4d092e188469544978e0a0b8418484970a6d188660885538c964bf49c44537871e113c170830920de47a49158299051610f41df8ec503d64302169c2bd032640644ab8fab12be207c4ac891b0f3610841c78313089e12344e28bc7137e270c1158bc50e0a0b4c184906f04fa0a6414592710ce213643bf90c108ae4f4a27fd01912be207c4ac892f0f364a9224bc27d08ae1dfc338442189fe125c22b819312d6189c8f7842089ff25745e544978326113c07183610841122e1b09254884349548138cd9132d0d860e4921902b6447490a42bd8326201c6fe82bd03250c56323908e84f709f425442318612122a046cb7516862d9c0468b6a845b1c3c4f34193801e064a0f2c03503a10656918880d1231064e986802082c7178c02f914102c105268a39088804300841af93b08043003c116831500420edc9d59027032a05240c993af276a336c2408b61218a563417b88e514ee33348fb82c909121084a2c814102c614da0c9c3b7160e2c0c47887b70902111c86282f72b1a239453b8ccd23ee0b2432d4149876e1e6c80c895912ae25844b193b52a8a336c48d886b114e24bc27f8fab1042232c3259389088e136491d88c3199a252c13d83a915fe18842e98361250205240c98a98832b08b49d59027053a2d820c9d01b05020a1481382310282154c0c98497032a115c07d9323036e07940498935106e20ac408864d010123c64928ad08e731edc86e44a9a3d240840a3433988ae4e5a116c00f062a08b424087b7076e188c19c93ab19b6409c5638447218a563417b88e514ee2c5c16483978ec6196a19cc29d2756409c563422d862a0edc311861f2756409c116802b067212a41cb93890f364eba254d3e70b4a4e221cbcb31165240643dc89591be22d1a19cc3b7053a2b1456487b90cbe2d1a116d01b050a409c31184d909ba15bc563829d275e08b466d89990f36406490a8959027a24bc81282a987520aa218ac3150042003c01493ab15361e843e08959053a13fa18ac021001e00a49d58623204e0a74563422fa2a2051a046c6492a6500861af93b10e720e3c3528f510fae00843438731011a2bfc5f784a902d6109449e408d8d4a1ce43988f510c462a6c11687a11d064aa409e8b19278a4852010c739089a1a947a8880106be1ef43988315004208bc54c8aff09522fba010c38f089a1094369808d12ca008419c422f8f8a25644af892f103e08bc8d38cda862b1a9439c8397062a3a6a39cc7310f8a256448a83688d4b0d7c35293b086730e3c21282f5089a1ce47ce904d06721f3c47849b192b2257c497881f0db525768138b7c8d4b4ebc398848d203225644ae908d09fe0e3c18988e52032255c7d5895f103e12345048a0d0456051c66d44ff99a6246c5b08cc10d4a13fc9b94997a04e2d824aec731091a423475f901912b2246c35f8b6128823332492d02715811cc600793aa8cc71c5c756427b851609ea017c02f0e610b2e33182ca923b1e547d749138b4e3f2a464c06920ed22ee0a588ba824f01a409348bf801e44f2065c04b01952166080885888471cf4211488b877e2e7a40bc5fb1d510f9696183e48fc7036481f435b92a60d6a3a7c1ff0c790f4e18490011b690c56400847506023b6c93591d70e7a0c543a742e18e0a051c3548fe7013602cc1c29169211e1e4c35681c524150a761848ebb07a60b8400f8023242a1eec3c9829d24151eee0de908f0abd1e6621a94f48e6b528c3214385861248ac87386030b420e12391c705061247ac70691b517b51b5e22b870f0c050b4e0a3836d061240644af881f0f362f1c6f782d30e2e2f0a32ec80725a9189695d937288f30d2c40b435f8d7a005a09dd2af0ba64af2032c44927e9005e032819d06be197400b8455295a45bc31284ed09ce11549fa83050275005e00b80e306bd005e32e80170cb20194a9184788cbb0d7c0ce80650dae197407146d786be06743de86c70e69197638583b7004a47ec31284ed09ce04ec32e83052961196e1db8997087513a607b907e89af053c5aa44798f6e1c8a1afc4d706be11e43e2879900ca13a436b87e289d312041db87b7168e3d649c094b305ba101a26bc4790f8a257c40f892b12b224bc3cc84d719b6239427485f915e511e63de86c50bfa1e64032835f0f7a1b143ff87b7076e) (ReplayFast.packedGroup 6 0x9e600e827890d31f0480c879d19591fce153829300711f2e590807e8f131f6c9d74779831654323b6c06d0132162483a4769868e421237fcdff0bc5125e0468028885b372c6e786091b2509a63638269085a10d437f426981c61c04134876d23e909a636382690dca017c02d91fe84d31b1c372805b00c6038c380826b001e1b1c35f84970ed2487413486f68ed31b1c372801f04d6003c24b82e905aa0bac17280e30e021de43be87d10ffe3c743b482150f1203141fe47898bc6533454f863b17261e223bcc77925a91e265c694028dff1da4372c26b001e0aaa15ec447100211d415e83d28d67482c3c981bc8c0b1c447704259891618142a740b980b602e40858e7704b21712159c5771f860aca33cc0f51b4919a685e93088ccb16542e0448b8b0215a44b4442f8a2a24e220dc10321f240aa00ac85311b217ac2c7801510991066021807f2a1a03e477d44038432086c8c54401a8c630fc8d7875687eb2ab4542845d15210fc6a3190b487d34d4499142c5a5f2157a160c50f0a1a03644aa40bd90ee1432052c0a5017a0fa20ccc46b02c2499420140a58bfa1b0405e85fd0f121ecc0528199058a4c642fe85e31f92273c0fe81f501aa10bc3d24199814a17f43d980bd05820664029846b25cd0b062fe87890f66178c1db945b291502960cb80bd0bfa1ecc16080a5058b052c1db948a814b1e2416284551d920292162c6cd124a0bd41d087a514a646b4084956c8583065c05e85fd0f120b1436687b304a60fc416085e108d60fd42008b351fde100a200c63b05ea16fc5058a9f1726106c4cd8fbf01d2460a1fac7b3070a1b3424b82f50742460c99c43f18db6029605293a08583065c05e85fd0f120b04162ce0127410b0636682c4817b106405e4171a47e49ec3f940bd817a122c0cb82df02e21004160815b1f460d6c1608197059217f416f82d902e210040a5815b007211540e985bf06261ecc50586650bc21f2c8d389d5153e1bfc35991a907ea0fc48868d888ccb0b040a5815b007216fc16494630a1e0edc39184c9153e2752200c4551d921004231c5d306b510062df863b14160ffc99d8b93155e129c0d2417185aa0b6416f85bf059205c4235850d144105c61298171265648fc28683f524024d34505417184a60b1436d817115e50b1612985bf0c76282c1628b931b9e3a341fbc18d1e190b1631d8f65058a2ee457e94bc858b29846e740bd8592065c16f82d905aa1b4c05e838915b216fc54f945b0bc20b140b8846304a505c62df8f6507b226149a6815f1b9a3d7c7948ed1023a080c0b842c587ee25f205ec2c90da61ecc16f82c50582065c05e87910f2a17542e98fa30802056c50580e308923be44ae8ec9086a4d34a31875724cd10062e9899e817b0b2436987b305aa0b6416f82c1032e0edc9d0872b017a038c224835b0cca257431d8a0b24fe115c1fb815b0f8e178c21a805d26762e4c9a682290b7e3d9443493df27de4f5c8028b78817b0b2436987b3076e1cac9d082d505b20b7c160819704a6100413881ed0cd2226c5048023269a02f433c4401832e094c2df82c90da64e843d983b70e560b5416c82df0cca267c36d8401242611fc3e583cd086a10bc3ea86e50cf24d34510d3b3182d282e31d85bf02be52f47c44a09876e4e049f649f18b361d5a33cc5bf02be19e47af88631c911dfe3db84770e864ab220dcf451e563e347c1841b1ef5065e2068bff05b2065a1cac78d0efd065e23789f1081a12bc1ca946d032e0ff21cac9f1081a12bc50483951b02282c0f392f494171b4416a80212775282620684af042e05f409a8197832e3602501c033003e0aaa4f9cf3f0b1e3d124f8c38d0bf9275631d81ed13b22e4c7c649cf811e01ec58f42cb860a0b2a253caaf0b62129a4ccd1d70681265e3c88fff1f4526263d18a3c92c3325427d8d188cf329d453940b5889e02d215bc679056d25761db9257087524963d983850f120aac84493a491e352745ea44658f721192245c523091521ee22680b490ef11ac7484439876e0e4c384906f23d2482c18480b108fe21ac21c4723876e47a4291920b08fa21ac3918391237521ae33281c50d5a2cd405986a8871b0edc23784430719208697c8564901b0d74900428b87720a2a3e3c15b223a178a3d2d4651af90a5e0ad82968f131ecc3bfc7910f2a541a36dd38110ee1482310c78927f9154e1db91e887d31edc1f445378f8e34c2291c3b7090247a2017c02f00710a2e1458d168a43174c1e644ff8c6e03b224bc05f0555122e3db84811405119699681292915118e3db83b70892120492c44218f36313a17dc30705f50fa62408d9e870b00cc1dc82c129150d861c9906e810b42e4042435d86ba1bda18ad09d1e050236007808c85f736fc1f242e1900e37f2169cfa323e50af61c2906e846751748b4408d85a608cc15e87c512b2229c48d8801032602341c782e1057e1c1423a8f1305f64d3c66742fb925e246c5fb8bf5256609f419b82f728aa29dc387942d17e50b86046838f05a608cc15e87c512be207c4ac892f114e246c0c9866b057e1c1423a8f1305c2406c807827d027a0cdc8ff82f727d24b842b791da85c320046088c0f0c964b9443d86db05f63032046c2bd0cd608cc3e2895905a624544ab88010326113c15f870d08ea0d846ec808c85a70af411987c512b2)))) (q (q (ReplayFast.packedGroup 6 0x20648180ab1e86427caad8f46801702ac7a18f450b0a240c07780d90126002c75a80690422245c546400b81563d0c7a28585120603bc06c80d701a2002c77a810d21fa36ac799803d01023c44418857712023cf484f84e982723d1a045cdab007a02ac7a18585120653f2005c09301563d0c7a285851206035c54d88cd0032019c000800b1b56043c799808b1e8215b4274855106260c6c18b86d51e36479c798408b80ce36ac0458fd49537240c0558f4301de0364546c8f914ff16dc2bb8a8c9207240c2898173120603647a38a7f151b475479e4a7f81563d0c2c380ef0a3636ac08781051e6638bc3ae85771dfa29a2481c51301563d0c0778bdd1e7e043c082810d00da160c28a8f331c5e3bd479e8093120620d42b38f47069629ce4208a678402080c2c8cee31c723ad22b3c10f1e6601b40558f430b06043477a81051c5e024c481883325423cec466888900ae29cc2c88f450ace3d047e985ff1acd159e0878f33021a3bd40828e2f01264a8479d84c714ea3cc42b38a668b77068c75a4591821e3ccc0828e2f00ae02ac7a1810d1dea240c419888914e620f4480858301de081c2dd875b0b2129d637984311f621a549854567808e222404980ab1e8603641a292451ece006436a8ee31e8a184c2b34a7381563d0c06c856d1e8229be263868d0ac213bc79886d50d02491478d490380ae29a42b68f41098e240c5004a699cea299e1758f1a8b2302ac7a1858300da16445338f40920713bc48186811e35299e0828e2f0126043477a810f1e660bac78d831b14ce20cc7308a0094cf131c0778917068a28f63468f308b2304147178093021a3bd40878f3301563d0c2c1806d01de036406b856d09820bac78d80471cea0c6c4199079119a4a841a285511e763cc436a8753086213de2ee8694815702ac7a3876f11c104ae0e981d71dc604ac27b458d8cd60e22085c4351dc502ae0888dab021638bc01e81151dea03bc51e8a691e8a163496780ab00fe045e0c2896d031a43a473c40ab8b1a3cfc2c88a691e8a045c799834b022236ac033810b1c5e024c08a8ef501de209c055891704023b8a2c6ca691e8a28f479e81171e660d2c0888dab00ce042c717803d022a3bd42968a671faa3d042c685711ece3b8c055917a94d328f408b8f33069604446d58067021638bc01e8093022a3bd407780d50b26081c75e882b0a82298496790a914cf044408a80d901aa06148a1896c94c336ac77a8a539e46291e0c2896d1487063452340ab905220d44138a3d1e7a045c799834b022236ac033810b1c5e00f404981151dea03bc52992a1122e3cec1018eb5015615c47a08a4303a638ac52b40ab81560c5c52bc4351e61294e2c8858d1e7e4bdc7a04a3d8a4a3cfc2c881171e660d2c0888dab00ce042c717803d0126045477a80ef01aa28f475e882b215201f4526c18512da291e8c18e78947b045477a8207040a08041018f451e763b8c75a924109022d6a500c5e11cf1217e77a8dab12da063419d8e788f170724184878a888b11540e483b7140a10fc7558f59060a1114153911d06b10bee38284550682449405982fa908b0ddc9c643ad8eae0eb43a9478ba22637023c4c15d24691bb6180833c8b93113438283090c0648ac8008f550b4230fc7df8c8e8847488c4b9881f20624dbc2e48b0a87af073c1eb43d58b9a506203cc079084508c611891e906d60f52352c0f9208515660078bc489af076c08f809500da16441a580cf10ce464a256c4bf0ae2208c5bb80a8894f1c248af435d973a2f1c1bb8b3c861b003c92a42e5812e45e2168c97b113d0aae4309172849b1c942a8417b8bfe18ea0bcc0e3017705e4a8d8443076e54e46fc8be901761034394846f049a12cc25787cf06da0aac67f87c112be207c16c817b0dee1c3c3b08aaf104a34ca155c38d076e110c23792332a720c345f487291bf2103405d81792a36093425987cf0556196471386cb06ba27c429b86d91f110aae246838d076e110c237953917d21ca46fc840d02f2546c12684af03a6065c36c81850c763dc478686d305ca0bc410285131e56217c6e7424d82f209240cb417988860edca9c8df917d202ec2068729001e48cc186830f2a2a4bd4237824d080a12bc16886a5094e389c37b82ab296605e400f9110894f1a9420684af108a085438789f1187e1d5c6dc82510afe061467f87c112ae3eac3c484a71ede3d7c724821306920bac6bd8dcc894f4ebc90085f9094e2e4a168c38d277509361c693bb05ca00820bcc7910f16185450040bb81760b6405d84ad081a0edca9c92f508de05e205dc4ad05a24bd422183b72a7237e41ef840d24660c34a8a846f071a12bc0cb824d1fbe156c05d86a50db23cac7b08e4b06362dea256c46f147a4bd40e081c508860edca9c86ed24661034187846f095a44a42ac803905b22ffca3684d7029e178a168c2e505a229062378a3da02a065a168d2f5081a48cc186846f05a212bc0cb824d1fbe156c4cf42d1881a0edca9c92f508de0b440bccbff07fa05e4868855b22511bb691986ed25d528860ad8fa2941732943cb4a0988ae3fb2190ca05064102d620880b493ab1ff48b741958e4206524c2c925212925f601493f714ed25a614d835e92bb2454907495588ae154a49cc2f7076e4312492c27d06bd226e9fa8481207521de5c58283167d) (ReplayFast.packedGroup 6 0x4a844198a6883c301240558f430aee12f448185ff03c23b8c3098f410a9e23bc46a8b5b0b1a138a0f0c0ab1e8615dc0868ef5120603bc0eb8936819f001c0868ef5021e3ccc08b8e2f012602ac7a180811e7e160c036800301de03640f0856d1e82131ca6b83ef0bfe3b8c2f082011cf2292426b88671e8e033c12688aa83c3001c29e810f1e66045c71780ab1e86020479f890303c23c6c73a883d12023a842b38f4683c3001c29e800312062d6c3408388800f045c71780811e7e36ac00380ab1e86160c48180ef1e0620c448085b6800f045c6d58e2f120614ac001811701a2036406b80811e7e04e477a925b1e6623f408b8e2f01563d0c2bb8f3d000615b47a084a50c1e020479f8583120603bc06b85bd213e1d6c7a392f3049a1a5437387970fd6001a09cce2f1b5602ac7a18583120603bc114806f011621c447e81391e7a16dc734856d1dc635b47a0413983c2394a08bc003120604140838dab1dea022c85780ab1e86020479f8583120603bc4138831120216f40018081020a041c04580c91e7a3bd40848f3301563d0c79f858300da240c3ad875d1e8e14ec0858f3b09ee233a085c457091e4a8425789dc8193041c77a81091e6604146d580ab1e863cfc2c1806d120603bc06c80d70086470c03f8687104e20c441588cd120203243ad875d1e8e233c3a98f3b0daa0814ad28fc11e621bcc7a040c981563d0c0838ef502123ccc2c1806d120603bc8a28f4107da3b8c04a82012542034c6d28f3b1e8e29d4798408b9dea045c6d54081800603642988bb7247d010648183151269000e7a280811e7e000c71780c91dea0434020808b1e8101060868dab007a01040558f430b0a240c78881131e6604346d5809300da02ac7a18585120603bc06c80d50aee093479e8f31098e0d142b086d50216223483e88911056210497d8f23041a3ad40c28ee3026205f2085c317068a01b417e924504b63c6c762852b0cf208341088ee302623ad2064c041012601b40558f430b0a240c07780d9040e032400c9075108223e4037907d0b6e36ac2b68577021e3d0479e8f3300ae14fc53740c9808202ac7a18585019236ac0878f3306920d1479d8f31027223ec4768835049e3d04260856d1046042a127c0ab1e8603bc06b86f3049a39d478d91e7062610d427480ac849b15dc34684c71e7904e648180ab1e8603bc2db85bd0ada1d6c09c8f40819302ac7a18585120603bc03788fd0af216da037c0770452240c06a82b2808301b40558f430b0a240c0778f4700823ccc089810f1dea36ac0378f41098215b42db906111fa23ec06488ed049901be7a380411e66043c6d581131dea01b448180ab1e860354037824f12ce23f4159c82b14a5093e0208f3302263bd4103810f1b5602ac7a18585120603bc06c871b0e3e0acc79e80c9121e18cc2ff93088193240c06a9073105614147918eb5030a290a037cef5012602ac7a1890301aa00644138a608083024c03680ab1e86161448180ef06961d7484f885911fa23e477a882b122e418c08682111dc636ac75a8f23002306149c0400381023cfc0368f45120602ac7a18109020e3ccc77a80031e8202640088f4706961d7442c40119e8204146d580ab1e863d14481804100223cf2020c58500864faa008cf410132041c77a820702123ccc0828dab00da02ac7a1890301b2035c0088f31068a206c42c86870eb630fc3a9915b0a760e22008c05d1e82041c77a81091e6604146d580ab1e86004402083290d021b92020cdab00823c6a008c4c10132081c03680ab1e86161448180ef01b2035406b8827105a20c446c806f254221cc48090c30a023cec2de86870bd61d6c1b98c3f0ea63ad411f87ed0de206141da4003820e3bd410381091e6601b40558f430b0a240c07780030b7a427c3ad8f4702723cc41a28da5002241cc06441398d1a35cc34d92f880230424799806d01de036400884bd10823cf483e805d0a7629ba064c90301563d0c0848f33213e3d1c2c280ef25e616f43ad81071dea081c0828dab01b20354280893b0bd61a1c75a8d73187e3cc43eb8fe9122218cc2ff948d0abe1e5c01a87b70305000e0838ef5020a36ac03680ab1e86161448180ef11fa23e4839800302123ccc0828dab01563d0c06c834906960d1479d8f471e621bcc2b08dbd09764be4196893b0fda1a1c39d40819e8a122c09c8f41099a02047178109019102067a2848b02723d0426680811b56043c064cf3306960d1451e8f46810304e47a080c9120603bc0408f3302263bd41278e79031a07748ab8f228103240c04088fd0a5720ac781424f81563d0c2c2890301de03641278831120229fa274c1d71dc5093e03b890301aa093c791413981563d0c2c2890301aa13a447e88fb105623b441a81391e660424089810f1c5e3bd46d5856d1ad22934791424f830a460c4b64139920602ac7a1834906960d1479d8f31027238bc2958f3d1e06093c6d5452b8a9e1824085424f81b213142958508827304146d58f4701563d0c09c824f1e7913a648180ab1e8603bc2db856d0ad238bc79e81091e660d2c274448b81563d0c7a28903001638bc0828109020e36ac7998a9b213e02047a38f410272122c79e4a9b9b56019c77a80ab1e86161448180ef11f2000e0019063030a25b4546d3811dc5000e03388fd11f220ac00c800300fd)) (q (ReplayFast.packedGroup 6 0x1e542ff861701563d0c0048f450b0a000c06a84331e7610dc1db82131e62002c71781050212041c6d58f331dea3fa42478873161e061442f400b800610cc79d84371e6200247a2821301563d0c2c280ef00163ccc089810f1dea36ac033806f2b49002e001805f03a610dc798809708663cec1a780091e8a084c07780871b56043477a800b091e077411f8e79030a014c8f1408781563d0c0048f450b0a240c01e95c880bf02ac7a180091e8a000c48180ef008238bc049805f1dea04340898dab1e66019c01e808701123ad408594d91dc60bf406480a71e7618ac419410b8a562192064c4330005022609980c4810f00247a28003041a08441098ee31d6a3cec1f9924080bf010471780ab1e8600247a285850006240c077820700be3cec2148eb501023cf40438631121e215c4a38a00810f00247a280d90bd6475479f40818aee35ac738405f80123d1410380ab1e8608a40208e2f000603bc06a800b0472388c0c2848f1e66043c4b6813302f9002e0048f45040e02ac7a180930b0a240c077886d10ea2434480863312ce16dc3eb87d90eb615b47a387551e821bcc1a7800b122e01b479f404181563d0c0048f45000603bc0828109020e36ac7998ef500ce01042148f3b095e123c1a48e2310da27a40b44041820e3bd408280ef1d6a25b4450887110560aca004c003120602ac7a180411dea04ac0048f3d011236ac02f84190086209c4148861106a04dc77180811ce20f6c0858e2e81030e0c0408e2f00823bd409b8ee303aa39e402c8003025a002479e808900be032448180ab1b56106441388cd010e3d0c06885ff0a9e3d0426683b300ea058209bc0091e7a240c05580410112017c6d58419104e233404380031e86035409b81d11c9e0c52040c0091e7a240c05580410112017c6d58419104e23340438ef500063d0c06a81d701023b8c7a0813703a2045e2ff854e8113021c0208ef500060414717808903ba39e402981ab23c502260048f3d01563d0c0828e2f0aee043c799800300823bd409589031ce220cc41e886112023a847a38089085210cc3538eb523223b8a044c0ab1e86041471780091e7a39c441c8873021e3ccc043800300823bd409587930f1e240c07780d51e7612bc127848f01122b8c11b83b50e863ad40b68ad6810f002479e80411dea240c0558f4303a6021c7718117021e04147998e2f009215dc738883d12023a847a382d11e7612bc247834913be30a47b385830a663cfa08bc0871dc6074c0048f3d0006010477a812b120602ac7a18dab00be10640218e53104e0f6c717886102170424799848f07063cec2ff84290376049475a408783a6002479e800300823bd409587930f1e1e5448180ab1e8603bc0438dab00be019c20c8e53105638bc08480c91e66443c97b8f311e8216046d2408783a6002479e800300823bd4095890301563d0c077810f020a3ccc71785771ce220e441e887312023a847a382d11e76123c11e40098006010477a812b120602ac7a180ef001236ac08781051e6638bc0498db70a7a3cfc03685830306021c2f08e7903ea011417e80a71066042c48b8f3b0696227c7a3408780823bd40048dab020a38bc0c1853d021e000c481824f08523ad408b808714d5093e7998ef51e7612bc869418383ba280209cc4c71e8104ae10282031e7610a475a408183ba0202030c89d1dc500260208ef500c23ad4101807700be019c00180ab1e8603bc6db8f3f0b0604e40848f33049e20ac6d28f3104ee04ac04c80951e823b8c09b80088257000c03b80411dea36dc79f813902123ccc03380611d6a080c0558f430b0603bc02f824f10563694798812b08623cea095c07700823bd46db8f3f0272042479980ab1e86160c02f80672542209c159406180ee017c03380411dea000c48180ab1e8603bc06a84290266060c79d83b900c239e401f8db700fe3cfc4138583027204240048f331e8202649504061800604cc0cd90a280bf010400187930f1e03540c283b512d9010600187930f1e03540868dab00823cf402f8185076a04ac75a405f80823cf406880d901ae496c79980d523ae38bc0868dab00061e3c3ca890301563d0c79188271112017c2b68f41098e0fbc9c38ee30daa0cb44a781db1cf204b403080391cf609dc78d92451e610cb600180d106363c6c031830a80bf240c7918829106a000c3c7879501a24a7473a83131e36018c45f84e70615010606880d901ae496c79980d523ae38bc0868dab00061e3c3ca890301563d0c0778577065a3b8c0208e53253a076c189831b1cf23c6c096805f1cf622fc25d866b26d1010606a80d701b2475c717810d1b56034492d8f3300061e4c3c78795030a0ed475a81891cf20e0c096804106260c6c78d8e7b1fde32ac071404181563d0c2bb8040865b035406b80d923ae38bc0558f430aee034492d8f33021a36ac17e8935106623341c183ed062b17fc18a42fd80061e4c3c78795062e0bf218ac54f1e810bf68878f30856736ac127c903215d09362188f30822f078408681171de907866d5812b8312280208bc1871401033e05585791e8502060958e78800f1cbc77140038006020479f81171c5e001c0678f3d0a8e02ac7a18577021e3ccc48181e11e8e3a8447d883514d1078603680ab1e86160c2bb824d1e7607846b3424d821a3bd40878f330126) (q (ReplayFast.packedGroup 6 0x4e0475a40cf9d6a047442640cd801639e40018001019a0df47178313235503262f585ba815b002c73c8003044a086c1108eb51dea3b8c0ea88a08157074c88540a79e6238ac799408b9e8e0d2c79940899e4603c48c440839b56000c04140878b4e03b2042c10100060212040c5a307da08847a081170c79016600080d306923d1c8b28f3a808736ac00190d6807b06aca65401989821db4a688fd30aa20d0c38d85ff0daa3d1c6b394e48017178479e800b1e86000c00c85130a623cfc25e80590a8e36ac021803d2a1901662f085751e7900662f08f3d00163d0c001800100323cfc0388fd51b563d0402ac51b008654342b484bf007900662f08f3d00163d0c0008515097a00640a9819b035206ac88a8eb51dea36ac71780430ef215dc01ed347105100660018001152617f40af85771c5e016488a8df320a5002e00085e1001215048a785c11e6a3cfc2cd8f4524021ac49678c83172617ac98d8eb5033617f2004c0010b2a15042e04007800618eca5e8f448007002c71780551b56001c7a180031dea0614000801904a23eec10b8f451d6a00f4289852d0a6a3cfc4f98f3d0bd6002201ec0031dea00040c280071e860064a1982508033074c0018ef5000e3d0c04081e703e23b8c2f08f3d229615040058e2f00aa36ac01e80f1000e3d0c0008fc70b8e3d142ca80188103000c77a80071e8601546d58e7903123ad4285844f00aa36ac73c81891d6a002c0c281fb17fe525202ac0071e860614008c5430bfa1b342df400b80063bd400581f3000e3d0c0088047a29616fa008c0070a823d0a005c0031dea06140008251221636ac0018ef5042e004475a4007808e002c79f806d000e000c77a81850002094412981ff042a086c10c848d1dc63d1479d809500aa41548be831303223cca02ac0031dea00040c2804704a2085c75a80071b5600460c48010808f001c0018ef5030a00040f78e79008e36ac0c48eb5042e095c10b8185032e0602023c185000e01062a393188017001c0c2800b0a664c62005c00700063bd40058011816e39e2005cdab00163cf40018ef5030a062475a82170a624e047718fd522863d042d18f450c120962005c00700063bd40c280b71cf2062475a82170112149c0c083951fb64f62003c001030a001c79e800b1d6a01ec0f0400b8016000c77a8185008217f410b801103010106003853b1e79004674787a48017001c79e80031dea3f240038f3d05ea1a040318dab001638bc0018ef5030a000429d85e11cf2062475a8217002215b409c84ee802300f4aca8829106a03dc00880a8801716ac0018ef5030a0004289807b1b562f7426285dd0bc239e40c48eb50112011a003ce2f01ee06140008577000e144c28a851b1e7e36ac175808f05e23c6c0118f33063639d427a883b1e8e228c1a5837e800f38bc2bb804900160154003804101423d0425f84e0808336ac2bb804900063bd40208f10800f002c6d58e2f11ae001a02ac00b1b563ccc717852b0aee20dc47788fd126a39d47508313062e3c6c7a38f3104d638241b283111e821b54add40479fb61432005ce2f0016008c02a80471e35017e0628eb4808f15dc024854705e23ccc73a8837107a23544808ea11e8e13d43c38f3e8017061400540418b0e16147a3928d1e8900460e982508007000c75a8185030e010473c40038022000c6d581850002011c02f406f8002017e02f801f011e14cc79f85431e86160c080851300f63cf47718e7903aa08a40408e2f20be442a02fc5471cf2000477181d524ea4c6478d8e2f05e23ccc83294891e75011e0c28041800636ac029800b8002151c04740038452061403b818d12da39e4094808b1e8a000c005817f02fa4e0423280e91dc644fc995850f1e7a3d04296860907f63d0a005c00300ee08a40458f45031a39e44b6812901f2061479f800b1dc6010402385e1129a3cf49678043097a003c0b0846b00b238bc0eb84ad126e15dc7a0882f1e85011e1118980808301dc1148a46803312b47a0400b80ee08a4008896c801312f48758500800f20c4781400380ee08a40c68e7912da06141db91de8003034406a80030f1e017c77a80011c5e04146d5800703a600240c2818d10be39e41d78059033100260008e2f020a36ac0848f3300123d1402f8ef501563d0c48180ef0032002c798401980ce081c2c28da5105642ba005c0011c5e04146d5806702123ccc0048f4500be3bd410380ab1e86161400187930f1e1e54077910f08623b8c79d8095091e4102003c001008238ba000c0091e8a017c77a80ab1e86161448180ef0126033c2db88fb11f223fc41a8873000e388c0548001008e00f400c8f1b1b560b8c799836f0159001e0378e7900be3bd400580d503a6075c003406f81563d0c0048f4500be3bd42c2890301de01140ee80811e7a01bc6b580a880df002c0558f4301b215b4043405f80123d1406c80d501ae475c0898e2f1e66017c73c806f10ca029c17e8ee3041a076c08f81b8814f01bc41b80d501ae03648eb8e2f021a36ac00580ab1e8646dc86d8f3d010f4c247a0406f80be39e406a80d701b2475c717810d1b56000c481882b1e4606240448eb480bf002c0048f450e5a3b8c106800301aa035c06c91d71c5e024c0868dab007a044c79980ab1e8600247a2858512062f7c1a48345049a3cea005c0090006) (ReplayFast.packedGroup 6 0x3e40058e79007e144c0048f410026162c103809900060004854834301da166c7a385bf06961dec799405f9b56002c73c80091e821dac00940198032017c03395891b55019e0098207001639e4001803f01f2455c03f405f8026002c73c80031d6a017c6d5803f01f201fc413801500b1017e29a810f190501662928f3e8033002c73c81d303ba474c71740139e8a00247a08099001639e400180131e7e01b42c484c10032016402f8f4301062f7408085151c5e299c79e931905e20bac0d18f331e363ad4025811d019a3cec4bd8f4706961d7482b83e3208a1eb427d85e90756098c3ef91c080bf02047a240599e8a00640008f350006002c73c8f45010a36ac01f80f900fe209c430882b00ce004c79f80831c5e01740568eb50406017c02c40ad9e8a019c0418e2f00ba026c00c8c8300263cfc0048f410b121304001800b1cf202146d5803f01f201fc41388d90a061ea4415806d013200041128059040204ac1028ee31e7604c4920916507f23d1c26486890072096c40581210246241c2f94059813600247a0858900da02640008917068601640768f330b4e3d1c17280a7a50e3cc2042c067000202040418e2f025a02040418e2f1e86019c53380091e82004c79f858900da08a404c80851dc6088405385a71e8e044c1a5875d0835029e04d810100123d042c4806d0132000c00080ed0686410a042c00100ae002c0db91d10a9a414a041c00b1cf20774044408180020202033c00100ce02062cc80190b81019e0048f4100263cfc2c484c100323cf403388fb10520204281806d045202640018f43083204042b491451b5629cc3ad8687001639e402680091e820d0c38d8f470b4e1d4c3ab86d5071219ac9894081803200247a080131e7e130446d8067801639e402680091e8200040338f351e85019e46988ed0ad2153c27185ff0cd60e2431d40198a76006202fc22100cd00662a08f3d0a2600247a080131e7e13042c480031e8604042b485471b5654348e18827106220ac34388d9119a24042a78551085e17fc3ad87110c763d1c3f587e50b4e1d3c00c4013801639e40018db71e7a004c7a1805f0a6636aca86882710c223340408067a2363b8a02fc5a30a12133c0058db70bc5004e2d1852d2bc100260058e7900be3bd40098e2f03ba0024044401380be3bd40098f3d001639e4001800100123d0c080806701d215fc2ce859f0b423cfc7a280831e8e1454103823903a60754885904d1dc636ac00f950d238602140e8882712ce17fc48687170c65019e05380091e86017c77a800b1cf2019c0568f3f1f7a3f5497b85ff0a663b8c44e8daa815b02b46d590f72216029c02f800b07da1532056c00300123d0c0098f3d2a1a20b4439858300da029c02f8ef5020202840058e79000202b4076834302363b8c30983ef0c8a158c01184d5036647ac829411b812a08040ea86a4814f017c77a80091e8604040058e7900063d1410382af0107004c79e800310e220aca868dab0106076479f408390da019c00180131e7a21c4415950d1b5641cc7a2805f1dea002c796810501920054037c06f1d69019e0098f3d0a2614547ea8f3e80bf017c2ca85412169017e7a1805f1e7e14c47ea405f8006004c79e80a71b56543441580fd00ce020c717800100be3ad406281a100f6085c0c0801f1dc6025408d820d04163d1479d859f083a121c736411b8b0602840009075068603b42d08f4705ca0d2c79892871e65017e2c1805f0006004c79e80a71b5654344138853105603f40338001109a3d141f6841d1dc60d0c04a820920e9017e0058e790236047402f40a7835e020c0208e2e8107002c0098e7901063b8c0ed8089002202840534011835e0042041c093001639e4001807b1d6a047424d8f450422020c75283432bb63cfc4f985eb11ba03c407a8dab02270bc4799408380f63ad424d8f450422002c73c811d00d2024c0098f3d009a000c0008f4301ee044c2c28f3f0b3a3f547ef85130a660d0c4a28082822714542c180c3909a17ac42e88e322c1004e0058e790006004c71781131e7e030c7a1808901ee07740ed8ef51dc63f246d58bdd0f96209c03d8eb5002a126c7a2407b82620312009c00b1cf2000c000805d209a074c03d8dab007e004c28985351e8603f403f8829207217e40a2811d023e2a3475a40138002004c3328f42802700048d5805d209a131c705866b001639e403d8dab007e074c0898f3f06260284001851901fa01fc414903910f2051408d80130fe60a2478d407b800246ac29e807b1c1617ec35e86c70536002400b85371e8504b60e991d080c3002c73c8217043a018477a4117aa2e01fa044cf4301ee002c73c8045000604b46d580891e82433c9304089825a36ac08b8f43001639e4022800302262f74044412d822e3d0c07b800b1cf200047e4807b1dea068c75a804510dd045e7a1800b1cf201140018f3d1ca639c46d58837109e05140058e79023a047c2c840898af20222089c5271fa901d626285fd0bba01d43cb40a7801639e477181db1b56047c00180011e7a394c7a18e05259e3c8c413882910c220d40dc800b1cf2076c000820d04163d1479d859f24be39bc053410f9d6a149479f8a3704c1042e000914f1e6a099a084c00b1cf2251c42a88350ae635a2061c5950002030a03ec00b00fa39e2082c5eb0192))))) (q (q (q (ReplayFast.packedGroup 6 0x4c64717808903a6076c77182151f4e273a008c01300223bd2003c0131dea005410b80c5034201ec09a818100263bd400082570efe0f3400340159e7e004c77a80011d6a006400a85eb1e8a06bc7dd81d30082004c77a8e2f0022022200ac019002a002c73c8eb5023a00247a08f3f0982162403680131dea02640218a4f007e215447688351fa615442ff86d5009a3d143048ee300a2074c0f48e2f008a02a407a80af101e3ccc189825b05f2504c798405180263bd410a8513249a0742026cf3f00123d0426085891d6a00540218507007e215447685510ca21b547e985ff10b612dc41a868700263bd4000821b009a36e4798805900a2017c79d80611dc6074400f803508863cda030c48d0e1e00247a0860b22421eac1ee90de80bf169c3f8875880b3074c02f80591dc5017e0e980131dea002c73c809d03d24a347178f33008a03d405440598006398a026cf3f00123d0426085891d6a00540218507007e215447685511fa6216c25b80191e8e4b34392872105d63c6c02686071dc501460098ef50436000412a404d80da00247a08099001639e408e84c10096203c0098ef50436000421a8f3b041e013412a800b1cf2012c81c883500263bd400181d303d2050c717827f015d01362468468807f00247a08f3f1d6a005426085890032002c73c811d00da0264001884d1cca543c7a28ee31e760bac78d804b007e1544477881104be295a01fc001013a4594004803e8087002c73c811d00123d0426085890006000446d88df11da3f742a8884d1cca543c7a28ee31e7602748b2803f886a4b3200cceb51e7e00247a0800b1cf2000c6d5803f0032010c0268a4e808700640058e791b5600fc00a8eb5023a00247a08f3f0982162403680131dea0264001851317ba05d47a380431e8a0844426881310aa217412d88ed11c6154428386d5259a1c9446e80fb01e23ccc71783272825010e0008f34803336ac00a8eb500123d0479f858900263bd42f58f45043600642898bdd09f6447c7e694a10eb617fc3eb817500b23f4c7a382ed11e500660098ef50436002c73c803f00123d0479f84c10b12000c00c8f4301fa01fc413883111b2233448094d11fa615442dc87110bfe50c47a340198002150479a4015801639e475a811d00123d0479f858900263bd40018001002a3d0c00c8f3d0ae238bc04d8043259e030c7a2821b0b3247342e294a101720e2a026c8df11c63f7441891592921010e0098fd11de9006675a80151e863cfc0098ef5008638bc00c80f1001639e408e80091e82162404c8003000214d42df8f3502163d14108805911b9010e75a80151e86004c77a91d303e614d4023401580123d040098ef50ada15a47178f3d00ba3a0473e81d31dc6005407e80199f9236aa00ac5ab001639e40098ef500063f246d58bdd007e01fc15588268027002c73c80030002004c10380151e86020c0808e2f00863cf48e881d3047221c442b80191e7e01340674019802a020c71780431e7a017400c84c509de1af49ec404d803200540418e2f1e7e01345ee81a3263101360048f41098220ac83980151e8604040058e790006466402f947d1b55010e00c8015010638bc0098f43020200247a0858b040e0264001856900aa36ac98c80430a2a3cfc0d182f11d6a3ccc034847902e63d1a021c1010b6e23fc43980ab0471006600a8f4300123d0400180431e7e006479e80550a6636aa021c5130086006479e404380123d042608013002a3d0c080858b000615a402a85b71b5623f402f9073233100662898015010638bc0098f430202081c00180010a7a010c438812d04710056009820700123d040058e790006006479e804d002a014428985430a5a36ac79f80f900fe20ac3b64051801639e400c8f3d009a004c0048f4100060184771811f03aa1824028814480c316fca19801900c2002c7d385e280c3006400982290012002c03092150bc61e44ab692d50cba25e43e787ff0ee6200c6bf86f700521b62030c015001639e400c8f3d009a00247a080130b16081c04c80031b5603e485440518bce292200ac0151b5601442a1800100be3cfc8a98023011e068c0858eb480bf004c00581050bd6032403740158a8201dc00c8001002a4b3c2cb8059212d005600c800b1e7a004c00a8f3f2aba454a00ac003001639e402680c100fe209c1a180091e82162c00091c3002a1a1c75a805f1e660184033859b0eea27c41d6838880cf3d1c38d8059193501860048f41043a3adc03040518182002c73c80191e7a01340048f410006014475a80671b5601f40408f3f259e045a040c3430002165c8a9850f0062463c79d869d06ae3d1a03ec00b1cf2006479e804d00123d04009858b0006144c03f882711b245842968f3e80cf014475a811300bf00041a4834506963cec7988f47013e4242028c0c700123d0400c8f3d097e002c73c804d0026081c04c8003023a251c409805f1b56042471780511e660164033405180a20b8c78d825f014d019e000834b1e8e166c8d2405f9fba20b403e40598ef61dbc045401980be3ad4009805900ce006428980091e8200040848e2f283a16fc2e083930b36022a033c01300be3ad402c800b1cf2047400c851300123d042c582070132000c46e83e301e63ccc717941d072616fa02cc5eb00b1017e00c95891b56017c771821d013a) (ReplayFast.packedGroup 6 0x3e445c870f00f20edc80b8bc104f64d22021c6510e421b7402188b881fb00ac5e586cd178e2e7407e8b91203e041489740fd8d9a2f1c0158bcb0bee2e8407e810592e6207c82e8bac81fb17dc5d086cd178e00ac5e587a300f23fc407c8447076e2f1491d893112524cfc5da40f992aa01e2015c0f9005603ee3668bc681f32f243ce802b178e01e495586c717821924a828020805700ac5e080f917921ff403c916f275500ae0158ba100f219245d68d99133a247c38893ab12be2f1422a91a70ffa40a45e440f992d201e2015c5f7179201e407c802b20524d244ac895f04fa207c5d684d9004215d484d92550ebe2f1490a82970e1e1c1483d814b079d03e63658bc081e31eac38b80f080f301e45e4912f01fa144c03c8bc901f21b2407d40f98a2601e45e489c501f2105436480a481f301e45e487fd0a2603e43d7817117862ed427d8a831722438c0b687cd1d9d03ee5d080f917862f0432480fb178e2f2c38b899d175903f603c85fb179103ee03c8bc90cda1c0440191f5275503e603c86c1179103c622e8620817f1ebc4a44079a75601e40788bc101862e7405f8b3d25be2f0c5e0902912be207c0158bc71f3e15d45d640f1817e01e45e1879d167a038c381835f057e09f45ce80f1178e03d63e0895912be225440f80f39f360b9c9fe40f18d8a09a42f840bf80f22f0c5e580bf178e4eac7fc80b906ba030c5e08627138a0d7c150828f1f4647b492a40bfa75602fc40380c317821c1c7da40c380be023205fc0bf08c6495205fcb9d17962e4422e896b0c4e47bc92a4079967a1af45e08079172202343d08b9d017e2f2c22e92090d7e2f1a05fc7d70d7e1af45e08079011a2e745d684970daa2e443d08b3d0d0e26fc4e18bc706ba48240728def08b2116c2d685b3299101e605f86bf00f102fe59e86bd17821ef435f8bc7017e2e740788bcb0f36482422b92f10d86030a078c2c90d8644ac2408fd5248d01e65e386bd178203845e2405f8f7a01e402f4085889e20047fe84b504361d2a03ccbad179227140788bc501e611dc6cb870f00f2008413e8085053d01e603c82be81e72eb40788bc50c962f245e58f6304fa00846e9819681e3201c38086231f6a2b4a02fcbc9176a1e7c5d6805f01e22f1202fcbc700be1c3c3898d97179503c60418bc8817f2f245e3866b091a0f6492a80f117861ee4a818bcb2032256448d8745175a0084311840d05920004079866f0c9e0ae44418873032e06142fc8249017e16fc0fb8f0a81e7174c26c8007032d03c65e08bc9178e2714078934904fa2eb401085750e2a4c845e540f180562f22070cbad01c21c445e186c10e222f0c3258bad17921b0c5d0897f25c503860708bc900be1e7c5da405f8c961b543e089b100bd038632580cf933a44ba066c447070e1bb2064c38f028e0e3497a872917d211bc7a8840d080a12bc657810703d2085412881ed0bf200842df85371b1e3e2a033c0670641031ea4f9214818b1f3474540c3882617f2060d3751236250448c8fab0e2e3fc41c090a7203e42fa05cc717280d02be63a835e815b20041c789cc815706cc92840a78bee4f82004c5f90bee2aac2fc8a9d00122aa405586c51546029c7d48959122a29e4aa7901a815717e40048aa901561b1455140ab8bf2002455480ab0d7e2a92055c5f9154e2a743cf87bf12b2246c9728497125e4e0c97f935523b62ab438782f70f6e226a004c5f900122a9c055816b1b1a15242fc8a990a96188c550943d14d902ae2fc8009154e2a747d489571f562564497943726f61c4c5508627240215246c69355154a1aec55140098bf22a747d489631196255c7d5895f103e144c3658aa301562a940b580af015a0024244865f153a1e7c4c688b90fb6189ca3585d3240215749d492bd011a0fd2056ca9d1f52256448d86710f0a19dc26c89571f56229c3cf80ad0fb651ac90a8021027a05741e48a82815f17e43658aa3015605ac55286d5153a3ea44ab8fab12be207c4ac88950f3e262c4c3851304fa02b445c87db0ebe1d84313946b0c5e18b41b68349020605a44238021106622440e9823b05f642649228a831b4229e2056ca9d1f52258c465895f103e002638f871d0e1e262c4c3808313ce2a4453c85ed1f3e35c400440ab953a3ea44ab88b112be207c4ac879f1316261c9a4827d01562ab40078a83122a29e40a3852301060a741b68a8515322a440e98761103a42843b383a50b6605bc22c8719208502ae9a4827d153a3ea44ac891b26ea13647fc91010c4e51ac22b9201242a1574010815b1d8d029e0078a82811720044e6408991821d7a042c2f72465020e05d808c8103111c650407f801e224a03ec21308cd01ee389842280eb4714070406fa3be50bc0df406da36a279a033c659037a0a4c15395250aba00e2030c443060211c421e405fa7122f1202cc0bb178901561db8b4680a31c3c14f404d8e2639aa021c457127101063c8867b0bc500fe3ce89d30d25006627e86530d210056059833c80270864a7d4011a92a526ca178616801714a49ec40098202212482189010c4616da003c5f9102d000e22985ee8003000429880068003001c0008509099e004400585e28003004479e80011b56001c0048f410006165c02a8f428023001c9ec86a10d2e1b0403a40018022001c0098ef5001639e40008533035e)) (q (ReplayFast.packedGroup 6 0x24483783090c063bcc2d081bc81b3038404980710372115404c80971c76387421a81c11ea652e407080930132387404b8e3b086a39440e083090372115490d80d880e306e407080990126025c0d48e3b1c3a10d418481c11ca237cc0388f5301b3024c04c80971c763c543208e5f1cba1f6452a407181c238746f98099012606e404b8e3b086a07140e083050612024406c944500e2056c6b040718126026404b8e3b0122008c038885109a228fc0f68e591c663e7420a8e4680e302640498e1d0e5a3894048817d0c76384c72e94bd0316359403888ba835306e40708455037606fc89881d503f237cc0d441d581220c24847886b1de506fe048856320de0c2477981bd838245420ddc0950126025c39694631c2e0c242b141b981c2115404880950126025c6f981c923fe1e2c70e81f91c2e0c141808eab24f2386c0dd946328564dfc70f8e19037214542fb89d5071106ee121814f0aae3f5a0dcc455035707e44a6821b0a41038604880e103561ff40dc80b10166115474b91f523420cbc31b843d090603b20dcc09108aa02cc05881b70ffa025404c8097239e3b9419787d4836f482c18483bf087a121405541ab9be606ac02141af801e26ea0d5c0e10166026404b89e9149629548d9878b23423d64522860f0e261b7c9d0892d13ae25cc8aa40e18392010a01bc0b101661e2c0e081c50612051c036803701c223c20d4c099012e27a45228a4b14aa1b7c4968973280a275c0e487b3076e20820d1c5e3242a17542b241a18c3e26b2089d08f016b1c14184823280230044021ca230c3e2832008c01114a2010c2fd898a808706141c68443100a275c36d87d5143205b46f180950126025c0e4943d1d3a379c703401194a2378c3d7800f00862004048844f016a1f544eb85fb0bee2864008898b13fa05b408989b301c61c0c3b28a390e8a292c2df8a0d050616c475841138bee27f404c870522de37cc2df8a0d1472292c2d884df1dbe105c2638112833b19ac00487bd011a125c0d0819d032506860d08171011a064c5a187a10f822564453800f00ee187c8078b6b027a03f20d0c17116c2064c0048497011a19ac3de819d822e0564754945b228e06447058ec50d510646184870524561acc3f386fa82b31e442e985d50f75002624b8193011a0644a01808d0326125c0c88171268200240c981c502b201dc0c981c1011a1124a56849710d64254847827d045d00260468193092e06440ce81a10012187c67441a182e23362004c309001209d49fd419d8326112424b817116c232dc2fc830924162a6421e83a30ca90026224843d087e115c1d192b10011064622494ad0321066e17d8303016218e427f4199876208c20c8c297013f32ac0e4809f061610fa0c1c4490ba632ac0e4826502eb1f1c18540fd81fa48520b9c40d01f505c6007902700ed05be0c286cd099505ae17a827312c905867e483fe82873cdc0f2843c806f00dc3828667060e050a0aec0390616248a0a2d25b03f1050e37c8c050df904ee8119254810f086c0434139a2d210ea06bc0d7214904de3129304826301aca69412d86821e6419b412b8d9233ba091c40320d10486201936480c7018c45f411f88ea0b0c04587f501ae244c128411baa821e2208bc455234d044e8988560821f003c215410b8f424772084c415001e17dc052410584fa032207ec4490ba650f48f681c9098e4e1c889940c80cf548c03340198f52006200ac455002903ee05d847a813f027c3a440f98e0a13aa070c65f05ad033e3d6816e80f32f9464a86c900f2030c1db80cf08923d3c0708c7f01c6187c64981c90a3a1e3422240e1876e033c2248f4f07820d7c4b4828f1fe6071494740cf95f60d7c150828f15e2103c27392af0071030e64a8be500f21b2406180cf05360d7c57d40cf8d8e1af40f689d915f60d7c434827d05d24c5c4ac8f7d1c9a229c2bd83cb03c62bba061c0e3076e11247a786b9192901e605d86c90e061b1c404954880ef010c02fcbc9005601e44b480c31781010e07d802b00f2017c5e48043011a2f0414d819c8087010c5e2802b2a2a01e202fc043178a01e439b802a8087271401580790086017c5e4841110f62f2c38980771782192c0678bac80bf01dc5e0804300be00aa03bc6bd178600ac03c8dd70d920bdc53b8bc8808700ac03c8043178201dc5e486bd1bae1c9c5e1407780861b245e0404397221d6c015864b011a2f244028bb5175a010c5e587af0bf62a0c03a816d0da22e840fb85bf09be23a476c80770f9a17841ff4043975a192c38980ce805700ac5e180fd178a010c5e380e101f103f69d5802b178603e403c8043178e2eb407e8ba103ee137c0828109288e09f4354410980f20db48374105975a03f45d084df00862f1c0fb80790e0a3edc0158bc3014604145e4880919da1f142a4895911ee15f2082c07901fa1c147db802b178627143d887fd020a4954059865f0e0a174c5a3813b1d260eec2ae9469089504165e58043178e2eb40fb807900562f0c5ce8b910f4e11741168b5081fb17dc03c87051f6e010c0158bc323b2202207cc6bd1781010e8cf802b8d0e2e740158bcb01fa2f245e789571f56010c5c891551c6a1c3c313807900521c14184860323d632a43c8819323da08d2021c0790d0e03f40158bc9179e258c4658959125e2f2c5ce8043178a) (q (ReplayFast.packedGroup 6 0x416006905881f3003484340eba69a06d455540e59952071a070c62917f903663eb85fb1542342c0c280650a261f3451280d921c61b0456c8ce9180e4f0468140d9830a019433585130183003c0524099a4d6022a04bcd01012b003c04a8171167502568138b6a80cf2efc5b890271a21019604a806512d2342c04a80651a020e2400480670b4a1f04223852327ea256480d8d0505ee24bc142864b27121b842b783e6807311d401c91d90b910256049806580ca3422049c06716d6322436590271a01024600687a106ee409c5139095103a3a0c3e08def01ca09fc1ab845b027a25644b18587112a232c2f682290202211c44882ff23e2028c0ee956d162101c61bb85a51bdd01b62d280f480cf003c03b40658bee322202cc5bf1da1015671b886306323c7a00fc1d1003e050a021c30907ae482a01cc475089e200415e83091b6a180c058843d044206ca013c00d01810046184865f00da044ca2f400d802200344ac87c4801b003401c80270022010c29190190f821e7c50e4043807200443e180110f421e7c4e8400d801e01640218039112a004402a800d0f821e7c4d4400d801a024c04b91f1138e0a0c52e4055912a015202cc89500220d7c13e800f00ab042c01c88a700223e844d140438072004481486bf147d00e600789c3114e225404980970086015401c827d079604f490a832300b100e602a804300222254049809706be008401c812f1b4201660d089a6807311240138091242a0724655815b02960c2c891803880ab010c00888950126025c02a835f147236844d9405589b2225413e80590d02015202cc8a7078a1e1448d867280ab042c4db4043804e229c00680110086111c38289571f56123404880550f161f54010827d27520f143c283a30f02482c8f481cf08ae0a9492887e10e1e1f747d98a5e80ab00344b188cb114e009c02a827d09521e541d18793078e03e49de4055804e229c021812f20360042021c32104fa0f141d180670ea1009e5228027002201548f240278086296c01386c714c5009e008804314b60d7c006802714ca40644ac88950126025c8f8829b1371010e008804300ab42dc4984043804e016451f805500861af452f405580220034246802900b228fc3dc8099012e019435b8a110dc2191c30f805514510196008800d091a00a402c8a3f0122026404b8a5d14260d7c13e86e10f0a187c51883b724921bd486589c680b3026404b8064804f01640138a3f01c225644978011012e01c453b8a4480e31b1c04c809714c6019632886e080b3009c51f80e112b224bc008800d091a00a404c809714b629dc328848114ba30b4371402781c2256449789090022003424680290f6e025404c809700b2019452d83b7090247f438786e100e21fec3c1802714510196008800d091a00a406c83b7249203ac0828065076e1edc9fc834d0d561f442038033214620fa082c011001a123401483b7249201942e580910d6e242444a80950132024c04b81050c4e18443068a3123e226b41828996820b0044006848d005224bc89a870f23fa2912032c3b727ea019422087d11c2a20fa075c6570f6e03ac3a682cd22321aec42540d980220034246848100510166008800d091a00a4240805880e303844ac892f0022003424680290f6e026404b85d3168e492432386e114b50166008800d091a00a43b18011001a12341db8028804f189c306400d80221f140138959125e00340388105001e3afc02c84430eca284431180e31341016649788950022024c04b808d23ca03646d08058825f28a430f8a10820b004452e8083263901c60078959125e229c0388d5b0022271c09789da80e302ec5f489c714c601c413e8099012e48bc1e2400d804e0034008808d020a28e2097c9252605041600889690209042e0498097064504164d98959112a025c049832304fa0044046835f147101c61af8010801b00444ac892f004e01c48f2800d204e003c02c400d804e256448d8071125e479406c800d002202ec5e281052035003604880950132024c3008409075e3dcc006829104fa48c43388a3f0c8e1ee43cb810b1dd6391c0f5891c82171ee409790ab007103660088083137101c64ac807101b202ec52240c98536032206cc011012e29dc35e8a3e80e324bc05d8a5b008647f4a848a5e804f06bc01389a50022024c04b902713d603844ac88950345009e01380708087004404c80971eae4062013c0d9008627bc0088099012e03844ac8957125e3eac08589f50dbe27b42a9845711723fc4013410b81c22564497845501b2010c4f7801101220edc291806513da25f418291e5147e27ac4cb924881b306bc4e480110126025c0ba89a501b227ac0858897034724941914175802200a40c989e10f16187c4f14043802205d436389eb033a05c44d28043132a024421c417593da03844ac892f23ca1b1c4f540e18f8a004206cc093012e2262008c0111bc501c64ca80438c462782013c22d147d004652880110086072401380e31956112404880710f5e1ff43ea86eb0ba605d45a34071804e038c0488182804f17ec0dc80e101b2009c3d79131239e0b1418481a908663bca013c0d900e206e407081a3004e06ec7798433037a158c162906f0f66481a0dec0e108aa52e20ddc435061207d4a318562834703840dc80d900e206a49b881a28353) (ReplayFast.packedGroup 6 0x1b2464a407b83360704239848d01461b045f38ba30f4e0e94a26807b14122d5a0e0c66b0eb61b5424680a30382115c7f6870c83831e8c03d41b78d9a326a0cdc38d0145055e05880b30aa60edc57b920b211e071435640a382ae32540cd80a322b9055e64e80a30f8a255c7d58959125e229c48d866b0712003c64c8af317424b9426c88c302ae326c35f8c97227211241d1923b055a4f5a0abcc9d0f8a256448d92e509b22bcc4ad866b071205c45a9845519063aa43cf87950ba64f5c09dc7130299028e64e80a30712325409d800f02e22e8480d827d02ae2024010811716a5055e0418c948277028c64e813b014632740ab81b7193a003c64a8acf203609f45fd8b52836f32740518157192a0e240418b53004a10e20d9c45506ea10e20abc1711929028e64e800f02ae06dc05186c71935028e3e2895f103e256444a80a306be09f407981b2836f055c1ec86592a4619ac0db8079193a1f144ac88a70f6e0d7c13e83c50746282a0dbcc9d001e25a459b41b381762e5a0d6d01f025d066e4b48c9c82af32740078be502ae2564453835f04fa4c0c5d04157993a3e945f2414d926225c48364131868e04c209dc19d1929047e10885eb01f1044e150835e81570ef4891405580aa029e18484490e0a02ac19f906f07220a6405386b3014206da053c30908921c14055833f053241bc1c8809d014d02ae224809b016202cc0db80a7838a070405540979996187c04b409988aa44940cd8072810f0cc40894055802e00a201cc017017e00e412493ba807302fc00b803900aa11d4400941712261fd201cc0bf007101564e080a70bf900e600b93ba803f38dc02a90c71c79005e00f8969002e200423a9217282e1fd401c80e3237a144412580868073007c00b880108ea1fd4a0b8443007233742d48e98802f007c01c800f002e0d7c09e827d0275005e3da878d003e00e440080170bc61a0c7da899e803f007c046803927b5007e00f844f1ea201f46fc401f807220042218475023e02643da814d21161fd43a08e990442007a04cc11f02ae3a6423a8801035a039c074809904420e7445241ad823e003c01c81571d320744501802082af020c0d6411f9002110c23a83d30072047c3da908b1bf60264110843d064a008208fc801088611d41e9811f0072008436781570f1e283c7c941579002055c16141ad8072272a08fc11f00420ba4964411f823e1ef4369839d1279047e1748020810b02349d840399002110c23a8039023e038c0428db50ff20d948f38020810b00e408f81ad08ea551c22187bd100218dc04287d50bfa1b3c386411f88ea551c2218df9011a06b4400811f0fea27049d8411f823e00e423a9547035a20040078747225206cc7fe81cd0fd61d1401041cd88ea110c33f839a823f18e40e69288810b10940f6926b281100e623a8801088600e43fa878f138243145078020807311d4aa380850e6600e2042c47510020e3c96980850132200475f839b0fd6047a042c1ad08ea551c2218df9011a0e3c8458085276107b62129129127906b61af81ad26ba2004007844308ea4bac3418703242a038ca7741ad86be2004221847525d61a0c0d6921483d7378476e818b1e31079606d80df0c85078e36881a9882a0292097d1551c6a164c22e83a5119622bc13a849109264c0c7fa80ff040e06a2081c1030b0a04ba05ccff9042602e49ff834906f21614049846683471e8c38b8649123e24ac91887690d2500fe38b864907b21f1401f8ff901724d2445c895f0ed224ac40f88811dde4ffc2c1810303450786164876327025162061c795074653fa054c79b06ee03d4a0d8bc4814701141af4093896e04ba03ec9b502e228ea022c045012609ac3db86592a460a8403e8c7524ca1e5c09a904a80fb1edca918035076e0b4a022c27d03b2225c4a180f306260a3c15080bb008a0bdc18e832301461d742bc807d188e209461c86270c520f9461d407d817609f421087c112b2229c1e5813d03c601f2051c0bb05420a3c381827d03b2250c3af870f0d7a028c1e793de8147028c0ec894308421f044ac88a7079604f40f180c327fe02a457640c395d202a6224922880fb02ec2bc8ae108920714146404584fa076444b894301e602ec81383d9142e456c38787610ebe0dc41bc85ab018610843e08959114e0f141e583a700fa0c8c2bc81e3008a02a441b8881056a1a040f0407d84fa076444b894301e6409c8ad8a170e1e1d7c2d580c30ec20dc403e41e18d9601e427a82eb05aa2da2061c3d9099a131c36582e905d62a7c061407d81760a8414786592a461b5413e81d912e20f6421087c112b2257c453892b078a1e141d382ff111a223c44088bd205e1a4c0f087dd00fa20920f0cb0118d9024e13e81d91286285c387875f0b564ff48ad831308161edc2d086592a460a3c15080bb03c21b2c90e82e905aa0bac7608a9f083e4c3c04941e19d8a0eec33441d9873e49da00fc1d122da007a098c1a109550036006813083af003446841d5801a08aa0e3c00d208506fe00688c8837b00349db41bb801a37a2069c00d01a5032e00680ca82d300340b441b9801a19d2093c00d024d06d60068884835f003449041a9801a4df20b2c00d02c9068e0068e9e834300344074175801a21020adc00d122d050e0069074825f00344234113801a2052085c00d1021)))) (q (q (ReplayFast.packedGroup 6 0x4f84033849d0fae019422a819b006e00a43e2895f1256256448d943b196a2f646628481012101b69f080370fae01943e2895912363454688943b199100fe033831327c200dc3e28959125e229c48d89571a161e6c01f8a2f1a2a344480d864b25ca0a1426c8cc9118613742b782a9103100fe9f08d0b0f36066c24e806708aa00dc01487c512b223dc48d895b03a601b40388d0f145a406c01f8d13198e33ac0488457117225ac38e862f0d8601e432684df103a0dcc1bd875d02b605d441988ed213215542be409185921ee41db839680e3066c01b93e100521f144ad849d00ce1154685879b00da255c7d58959125e506c911837b08ae01c41db923b264a0784686407180ce4f84685941b0f361f144ab8fab2446257c40f924f26f6084c2c2831312b224bc80d8281254a210c503898280db314c62b8713076e0532033c111006f4f84007806d006e019c01b8a33093a1c8c9f0803700da0674688403783364f840d480710122040481380931692041401b88b922021c3c4f38c54806f066c4f287d727c2115c01b4105893a066c9f080710202409c0498b4913ca1c8a049d3e100e2040481380912032255c7d58963093a068c1428281035a04145a089ab007e2dbc1db80931172115c0cc40938cbe1ee41db87970b960b2480c895912361e6c0e9870f0e3a1c7c35a86c309e201e4326809308ae25ac40e837b028d06660f08980828f40644ab90070f361f648fc82070372071c0dd85f4820b06a424e84550e0a114439193e10122127422a81a90e0a11443cd87d70336051c19c803682034f84048901912ae3eac007819b173604040828b8f28a2407c38781a0820b0244080800f137a1c8c24e41018336003c5cd93e12032258c465895f103e1e6c24e8b3b06ee0a549049009177a115c5c7809385920edc3dc844921ca196a048c0910336003c0154091a7c201c4813849d1a16029c5b5407180da01c4685800f1776066c62986d527c212740538b6d0122024c604407180da28ac9f0849d2032255c4b18fab00e21c8c0cc4071a7c240644b188cb12be207c3eb819b18a612745b68377283e17b403882951f3e402422b845f08c21f64387871d1a1a040460492f10cbe041422487b905920edc1778f390d6a528c7d641a984fa4f84036819b061a068c80d8c5283474f84036849d212a406c5158c090f8a07644ac8897118e229c1e283a308921c8c5b68f9b2472507a036c00f03364f844b4806d18b22e6c5a481b104fa011484a8bd680db4f841af93e100da1f144ac88a7093a25a40078bbf0226548c13e83cb027a03d6224828f294e430431a8c7480db068c9f086590226548c4b481a9036209f414780f51f4601b45a087c50f6e256472b879680db01b49f040f5836209f49f081a91a161e6c07a93e112d21f144ac88a7078a1e1435e8b6516de198c365807883630d7c9f041a992d2003c59d87c512b2257c44a881f124a03ca0d1d3e112d2003c3d0835f04fa068c07a90951675068e9f08985177d06864f38bbc8333127422a8c090336314c9f080551a16066480f812f1775066e9f0849d03360e3c0d08a410119066e0cd93e10222020c68041a1a7b6066e18693e1033602ec4c2940283374f8424e816992d2038a088c0e30939040e2248245229903c62d88078812701943e289631196257c40f83d91f3e4ff42f6941f0b0e16d41ab820508da287c04940a3801e1ffc0c9873909020d4498387b709321cf4010863d27c61d12044c3d9032500de01483090e0a111c21e86a9006e0082043c1110b36442203dc1b1021d000e151800280f3028c3608c97038a066c0788b5300f20e941ec80f10f4601ec0519301011247ec2238c9b15e6320c081896f12e225cc45388b526060f1c94b827d027a012c0b48087193105a650286a90322056470585e2810f24bc328894b0c0a3c842e885cf04be021a081d01f185d01e6078807b01464c040448c9b00f230ba044c0a310064f8c5a940798fae1c5c03c816900d6068c230845f01124d4c91883a71232246c15a8fab128240d4853875f02061d82044c08908be118403586490e2e1e8c142828112ee21fc443888111c6050c1bd87611282250c49f891b12523eac9ba8eef214e12f48b081a10bca0ea449940898c921c5c3d181a91ac61a442c280888353160c2c78ff68347192438b9283200a14bc6f5896f12e225cc07f81a3123624a444393751dde24042ba951082d3192438b87a313121a4c22f8927125624a448d897312864dd4853875f0ec215d42c2837b0b6e23e44fc816881e31f5c07881cd19361c5c0cd81a900f6028c980819b039a326c0788bd3076e028c3d987d700f21054141821e8353257403c419b801e2e82078c0f103823254007807b014650440cd40f1814603c40db419ba6022e5a03dc00f17422bcc03d82bb192901ee3358389193e028c0db807b0336028c3608b53192e1c5c4ae419b8e0a32643358389193e01ec33589ff0fa6028c90d8c9b0782320c2fd8a95033606a45f2419b82da066a03dc07b185d066ea029467242101ee03d819b0e0a32620cdc4731742028c3608c9703a232541c487d30336073464d80a3084e11cc3e781ed17da21dc58e41ed83a232541d28dbb16a5074603d8703193101ee03d8c9b039b1b34051407b80f607168e481c18d92028a03dc0a300f6) (q (ReplayFast.packedGroup 6 0x649ed80170f7a01b402a81591d52516c0048455295a001c14581170e0a00940e18073240218dc3f29151079e0a6404c40739c16156c762915100e5015600c8025002e001c4a98096804b01b40048025010601542eb85d5015e020202ac06d00120094041801700321ef475493db002e001c0368009004a01f4007835f00ce0152041c0170126001a036c06d0ba6005c1ad800680db05a404040298012003c5e38b99167202a45d940178d9600649ed8009002e1154a56806f0ba60d6c01440178012006436580e32a8a4f6c14b8449013d0026004801712d205e401540178012110c0078017000e369c20680c9017611bc91992f501f609c41af83fd051e0c940bb90d1251e0f4490a40178bf200244b481730012003c986835e80130064004865d27610026041838f00da290400b80191a42020c0368007071e110c00b87bd011254fc0378009104a1b5c4b54089802e020c00c81550f86255c7d5895f103e123404680891a39023600c8d1a81130c4c00c8a3503a901b60c9801900d9020e00c93b1002e038c040916b0305020600c93da80fb10e4391404f80fa2ba44c9804e80fb40644af881f052a0ddca0d8b2880cf0c3ca5a404f8f8a257c40f83d90172440200cc019009e174c033404f833a013c01080190c3e0d6c01b404f84fa003c3e28959123619dc26c85e3027a4e6403b401980fa0064046804f071e2902027c02104fa406c3984043a42a00da00cc08100521f144ac891b01064acc13e802108c601f40218081088e00a41db87c512b6020c056895912364acc13e92e509b2022401082db12be24ac4ab8037003225f49f74019809e192c0218cbf142a2ecc9d68ce10b9a0a0440c8bd90e220ea400c81d6811300840148d5d076e1ee405180891879028e37f879681130b2c0108d5d0f8a258c465844714423e8c05981fd045202242494083999e0206021807d0e0a111c3ad87bd033a148c88b4043808630f403e80430102008413e87c512b2246c9598ebf1886020c671408199a201f4040804305c206741db807f27bd010e021808199a201f433592ab0145010e0218cd480ff174c13240438086334424680292032255c7d58959125e1f5c03e807f019e25ac66786270102480435f8c80819f01f424680292032255c7d58959125e246c22b9325199e4acc040827d00421afc0e493ee80ff01f43eb80cf08ae4c941ef807e819f40644ac891b00fa25ac3138893199e4b9495984d904fa046c010404380fa06742a9845712d622e4387907b19a2010c849803680870edc6ae809300864ea401040ad8f3604ea04ac615006d02464a6803680fb05c41b4866b033a05c4048807d2682024e4a981828123038c3e28959123600849258cda8113115c0484085843239bc4cc4039807202b2037c1c906121e2c8738fcf0fc645a2036d3db0ba60d6c9d840678c3e00da026c6990d461e5a01fcf7b1eee1824773402b8d96001a004c6d900122ea2003c03f000e09f400791b8800f00fc015804d2a46419c0a994a700ce328c0034067805600fc026906709da548c0a9829b01e901562769523251e052c07a404d82d200aa01fc35f0057067401f8c5b18160134015808900aa2dca026c08900564b7c0079067030a01e404481d30f421f0c4af881f12ae22c44b188cb19de01dc51a8d1d074a507c7cf85ed019e11642d785b5038d012e9d388be80573484605803f001e117401583a500de460474192a312ae258c0c38fab11623a0c84a804b074a1e8494b88cb2302514422e896b253e04bc8048ff50b260d2c103868b056203fc0a181270e7d00fe04693db007e0134741808d181501362398067009a04f490a806d089e3002037d019183901b62e980210292058a033c04d12a200fc010827d212a02345f8404d810a005c0468d2105c2023468e8079011a067c665804d2032257c40f905d258a1c3c68d89e71a3100fe2398076806f00dc01f4059a5aa16fa01bc49d089e01b4049818500ce01bc6608079180e33a40b680370b6205bc6834037812600dc033842702de0162049c0370bf62a82038ca9f00f101b601b838d007f00fc628406582ae41ba01fc00f24aa00fc2fd8036807f01b4032828300e200fc6838845180e00dc512866b0211019603280710fae2a8424680371a0233a450f8093180e0a1c1d2816d256217dc75c8eb3116622dc13a88b500f20a04142862d0c5e229c4738975118e403c8aa8493092204fc0699037031a06bc08584f30a3d024e01b848d093a2dac22a8d9b00ca0422038c071006e024c68587fd093a45bc5b5407180e2024e01b8d0b01b23402038c313093a038c01b8d0b0ffa1bbc24e406d80ca4f6a033c5f7006d01963648036807f1b3401bc0370d8e4f6c01f806527c201b43ce800f0f82256448d8d99175601b401f806527c21e743e089591236366424e80371a164aac8138b5e807f00dc3638d0127c2067403383b727c21f144ab8fab12b224bc24e8455007e48ec036d3ef0d7e00da01fc03f00cf019c04a93e080cf4f7401b403f807e341400780370366127201fc96927c100de9f0806712d200fc01b800f177500de9f0806d1a161e6c01f87c512be207c4ac892f006e003c5df92a5175500de01f80370ab101b601f93e1006e1f144ac891b0fae003c0328bc5177650ec5d5403f806e341401f806d27b6) (ReplayFast.packedGroup 6 0x1fc0428144805311243c780110875006600187f700321fea012c01506020bdc88280090006003c02f806d000e1124012802b00fe10ec3ca83a30f1e015405187f5010a021c2a487cf01da476c0588931068207ec1cf83c2804b005417b806d000e0024325800f00be1c3c36e8931004a01fc30f804f07aa0112012c0190012005418091050daa000c224843b0f1e1fdc032802b010e1f543a5832f065653d4123810d021e1a7a00cc00308921f94008843b0f2a00ac02a4015889210f4008c02b00fd002600180a70031000e00a809700da001c00a80190c9600ac03f8029004a4bd4601801108ae010401b80a30c4e07942e5879500fa01ec3ef8fe502ba0bdc001903100be0e940044041802200ac03f80251f9e02848b4859f012100460128015003200ac03f80290892441421d87950146015400885490c4e4e140404025805601fc224880923f6009421e843b065e1e540fc80a300aa167c7364025802a00ac03f80290892115c0308305065e10c40fc81fb0082086401280370146190c03e807b0105009600c8549274602043dc92f9270e15840128083a8c6053c7eb406188ae006403f8449087e1e543c78793076e028c02a854924f2020c71893a306ce1ad40404015805601fc22483090d66045c21e80a10132005405a8808802301847e784490022028c02a927921924e1c20e859f0cc207e48b4873521ce1e3c19386b505ba12ba041c449087e10f4113923680db022c363809301161124015807f01064d640f2806d0b3e028c3ca807d00f610ec3f9815d09461284059812c80db020c03f80611f9e079422480ed00da45a473681030f2a1e4c1df83bd087a1dc419480a324fa0d62045c02b011503ae0758f868117003c02f8a050032112403f93590106021404387e9220a10f421d82f706021e541d1879301da028c0588549094a07ec35e8359027a020413e83c90ca24b42041c07f089200dc012805501421e44269870b02ba1fcc88e8684806f01fc01b4057801e1784659810d00ae4c64175913304f2136403b8ed7050604dcab680f5091a022c18f81410106042454240f585e63c7c7148ef103ba0ddc57240f39da2061c78540eb9f12182477640e5a81e32a42e340d9843623aa069c0170129033e25280a2819b144c280407989e601e2064c4f900f1031e28a8078817716bc03c40b98a2e01e205bc51900f102be28d8078815b136c03c40a989f601e201bc619006d028e30d8036813f187401b40998ab600da044c55d006d021e31c8036810b18dc01b407f839200da03ec5d9006d01ee2ed803680df163c08f406d888604e2033c12b00d9019601192ca80b7151404340518b2e468a020c44707d100d62a389ce80474b7c011402f89be01e2011c6cd00e500863e68f08802b563403380210e12008c6ae847f002a41bc1cc90d50c7e1bec2ad807c802b00848bf8023076e111c21f8d5d02ae0a7401a805b16b6005490081cf0aba00ba00ac021004635740ab829d22160edc223843f08fe005408c90d105d20222011c02122fe111c75f87091952503c1b0809b006a4b5403781910046157a01ad2ed0539008e01a802318322f32015c5ff00f900860398309012d00561c98021002a120404c80150902008422392a702ae010200acebf00f60052010c447254e086475f87091f8a095464681150041005603f82191d7e1c2422392a7002a3f1412a8c8d0043041c042833d20de09f417b80190e121b1c00380670ffe01443be4015888e4a9c11484571d7e1c24032848306d60d8c23e94ab019a129c00a86c702a202dc0f4827d04da001c120843f0d7e00d41d18081179a00640ca8021115200aa032c447254e01fc10c8ebf0e12019412b9463020e021419e906f04fa0bdc00c80990ffe1b1c3be8051000d0266837804080cb111c9538ebf04864aac6548065012f4aac020407f84323afc08a825508aa452a033c07300830104156807c8083019c03f845505c200a4020845d00fa3aac0e491ef01fa17e40d580e5230e07bc041810f0a8e3622033c2e100cd01fe1db807f00f9024e404916e811b47bc01b4007800e347a044c00701d5020e0038aaa8103001c693407d800e4f82039c007277501b60038cf680cf001c630404f800e2fe2022c007197901060038c128057001c6394029800e34d2010c00717a100660038d2c8013001c6118c250e26309a003c01900e61b1c03e802b076e001c010828f054200249c884810f6e3e8c3cb86592406222c0204009800e239403e802b076e00243e2806d00ce187c01b85d3249200a4003802112be207c022804f165a2cc48cd8c62808b09f4033807d00561f144af881f12b222540038009001e01140798acc80db00a4003802104fa019c03e87c512be207c4ac889500122b845838b0501e60ddca0d8b02805300a43e28067000e008413e8959114e188c1e589631196002461e81df19a100a6003802104fa01f403686230051019e03e806d0d960204015865900ce548c38181131f4643c43db86bd06be1ef47208037101a157463a90fb0bf9020603e806d000e003c010827d051e15ac9578081018e103c9474081800e1cc203ec01900e7001c9d8406d800e0064010829b2761015630b8036804b36fc01b40178ba600da003c017000e01b401287b700aa0d7ca91865902260a3c7d190f080ab))) (q (ReplayFast.packedGroup 6 0x48400140638016100202fc00b074101760058ca880af2b6400140558016503a029c00b28c5012e3fe8002808f1ecc00140418016312201fc00b04ad00ee0058252806b1f34001402f8016329a013c00b21e9002600185f7000617ec03680271f02002401780a9154900be0048a9c804f000c7ea8009247e2b6466f8f888013009c00f803507fe00bc7ea85e1001100be005802f1e1600d401383ff030a094ca3185df00ba079c06c80a2806b002c001802f1e16085c0c2817d1ff600b409a83bb0f661e5c12982b7021100be00f80271b9a06140c68abf1d161784094807121463f549c080eb0121009e00185f700060614013802f01e63a2c02991331ebe4c6472494cb01de3b442f08f7900921b0416f82eb058200047948f8104ba2be41a38d75097a03240b282b4805f000c0c285f704f24d143648108804f002c086818504a6518ca5593651dfe074c7ef821b1da23bb47c4802726323f242998f791f0212f42f5858f019a530446d4027830a0434724802700760124047853d1ef1009e01382df0001009e0058eff1da206149b282191ede0f841a99463021a52ac7ef8eed024a086c7c48fc91ef2009c79482e324ea4364299806f1f01009e1f081b5097612f48cb8f80800f000c3668006802f17ec001400780164ebc0138cd50c3e005c003807f019e0232013c0031a66005469085bf034a33540178fe28043000c56c80a90041007e3688002802b1b24001401380be0fdc6e740118c522c22005c003084e0044005801325ae000c009801100162014226922506661aba009c0030bee004403693d90bc2002c2fd88050026113439b8ebf11c24d64a2d922d23c23f847e480bf07d608646f280d329aa00e2009c003002617dc03285be8027004c00a80030bf6007c3668a7c803f05bc5bc40158006004c36080150d92000c2fd8a79000600442f0800b0bee11cc2fd880516e6007c3d7807500ee2d9c5a1803f158d007e26c89af16ea2df40138b428027000c1c68012802b0e34001401380061b24001801302de17dc239801109b2005403b8c11026e347200ac00300261f242fb847300221b049ec85e10bba002c2fd8805002a01d4025801f009e01dc01a806718162c5401fc16d092900d602b82831b51007e00180c502c203ca00ac003002617dc23980110d824f642f084d90016123418f807702823a2476b896100cd004e00185fb0bee002c36080110bc217740098b951f9201940af8a6d0f921b240319147059e0bd482d80148027000c2fd85f70016004436093d90bc21b340af8a6d00262a940548a9680273a5472d81dd1e2d004622180030bf6004417887cd0016201425c80130961004600185f70d9a16fc00186c10f9a002c2fb84730bf602f4038400b800620143e68fb50d82002c22785f70bf61b346fa803f04f24c6401a82f105d60b7c04782c1032e1754a178017080a21f44fb84350b7e000c19b817b0d821f342fb848d003e00040208011008a0d5402a868f008e00a47bd40559d9e3e047ae81bf1f05011e0bd80c70d1e00a47c440459efa3e2c0638f84808322b45b0403f80061b342fb85bf008100ae015803e8083000c2fb800b0f9a1b043e486cd100a37d4022808d089e01c4286872b1d220104259922d08664632020c0030bee01c47ea81e700820172022cfc7247e01c2005c003089e489400186cd000619f4360800b0f921f3422785e1256e177426c85f708e617ec4028df5032e32cc6618d8b008a2a0c0238081071e0b64374849f118a01540398aa3050629f453d8027150101ce5388283150d0156001880511ea2a3c5438a8b163a2a22023c003089e178433e86c10f921f342ee880500960cd439b91e1010607ea022c0030bf6113c3e688050bc2065c66185f71bea32cc03d867d0d82002c3e485dd00e64d3402383ff008a01f46af8d6f1b9203dc2c1807900aa012c39b91e1010710cc1374079800604743e487cd04fa020424f82d920e20004065820f06a60f8403c80f88103000c402816a80fb000c2f085dd100a3ed42fb81fb0986011403dc7770b7d01ce00185f71b0a01cc76680b9015e3b3c76886c100a101ce6c28047800617842fb86c10016013c02383fe805710b405c802a80db1b0400140658d9a000a030c0a90c5207aa02fce8d2306266a02ec5df03ce03ac04a40559b523abc0c48e72809f02dc56a8e88808b382c02e81e9017e028c277817b098a00e2020c03f015e10b201cc0eb006f10b405b802b9f063ba43048f7e805333c43148d28804b3dac05c8f6c8033371400c80af016e03a47b5913f1ed900667828dc51b12063419d8e84802b392477681db1d1500267bc8dcd01723e02001c0730006038c0159545001100462d091948013112403f80170f8e112403f800901562414485400980fa02240514007889252b403f8017014602ac3e3808924fd000e0018007089200449fc400780060054242848308ea112400c87e9295a3edc0038011266207e43b8854d065e00940a585fd087e167c2d1815d09ca4a2a003c01900060054242800911d601fc003400980560212003c449000611d4a5684830fde121400486d5001e017c036800711d6009492d8017014612949c392f908620cdc13e92b32576030a012c09b031d0066015808c802b000c01c9105002a0c0401283270052006400184490056) (q (ReplayFast.packedGroup 5 0x3c1c2800b014a004404e801d005a00c40508279262200da003c001001e09e40524005802a007c002898f01820002002c007000a0004023800f070a002c00880a5003a00b401880d101b6037406f827914364c44977803f00c10046000800f01220274052400b8002003c0f280a4800b00040078a59003e0292000c065002e0004a17818102fe039c0198133000a0134167400580020604074817f238a0354002800b000205fc8e2818101d203540e5800f002a280c17a400d8072027a005c1cb00bd0016000801f2199000600a8059002e007c01087d700da000402980270a1e001400585e1034e01c2005c009003e005c029850f0076074c3eb802f009e0194031800b26323f2403d800d2949002e99d8c5d0fb23742002c017003e01ca000c017003e00843eb801300021ac429c804302f60014786862901c2010422e806500163c12002c017003e004c00086b100421f5c29c804302f64c640028e0f1cce3b4c0ee956d0021001601087d7002e004c00085390d62010c0bd806d003e0b040c38e8d00ca0b7c02d80050052002c03c4001801201b400b801f00260b0498c80210fae019416f82f105d6000486c8019004a011401e8f011e0e38847788cb3003630fc7874045802e007c98c8ecd1c1e3b0c7578cb3003630fc76a403d8012160c00b801f05824c640c380491eb6390c7438f25003600f461f80448093080c00b801f058217846598e7f1ce6001461f8055132206f2012cecf1eea3c242f081871d11006603580c71d9e3c247228f5d1e4e080c2bb8049068e0c6c67c80bb20f1004e00b801f00421f5c036934d0bc24e3c009800900e202bc91f850f24f6373c6e8805d0fb20062009c06500da014400b801f269a178401087d70b86035c00589f1294200946c387d90025008600f807500460084040807f004633d2010c021010601d2010c01f00ea01b402b804b0152003c767806902ce05b40338021030e062c7448077181637242f089fb05be0bc47ba8285050200047ae80ad0261019e0c2806700de372400480710bc2013a03ac01f000d0166032807c8097007c0258083009601b400b8ab68097001c0368c0d19e2015c0258023030a05b476780851d4601d4692808700b20022043c0f1199902160c2806700de361405b80088107008c03e40818b7e002203fc0f1196d01f600b801f0b7e057c0044005a632001417582f105be39cc73f82c7000100360638ecf1c8a3e0c10780f71ce2161416f8833001a000203dcf6b018e3db2012c0251b89009e02a802680f32644000400b80160392001c1e3000501d60058c4080e7002c1f8406f8016048c00140678016) (ReplayFast.packedGroup 2 0x6a007c00a80050002003c00b8002800b00240028023013a00c405080d101be171c00a85dd002e4e6c00385090019002600b8009013a00c405080df273609e4069850900550026000800f002a0292002c06d002e007c03285bf001200143358001008e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38021 : (runProg 6 (evenMask 217) (s38021,get4 s38021 0) p38021).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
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
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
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
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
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
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h48 h64 h84 h93 h102 h106 h107 h108 h112 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u42 := (R u106 Z2136 106)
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
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s38021 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u126 Z3294 126),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u7 Z707 7),Z4501,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1390,(R Z5476 u107 107),Z1390,Z1390⟩,⟨(R u46 Z2296 46),Z6896,(R u46 Z2296 46),(R u46 Z2296 46)⟩⟩,⟨⟨(R Z164 u20 20),Z3501,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z873,Z4783,Z873,Z873⟩,⟨(R u93 Z1592 93),(R Z5662 u102 102),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u116 Z2602 116),Z7121,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u7 Z343 7),Z3696,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u93 Z1051 93),(R Z5006 u102 102),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1787,(R (R Z5817 u48 48) u112 112),Z1787,Z1787⟩,⟨(R u126 Z2800 126),(R Z7434 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R Z544 u107 107),(R (R Z3947 u48 48) u112 112),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R Z1207 u20 20),Z5302,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u7 Z1981 7),Z6751,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2941 57),(R Z7749 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3337,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z746 71),(R (R Z4622 u48 48) u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u84 Z1435 84),Z5502,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z6936 u28 28),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3548,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z906 84),(R (R Z4876 u48 48) u112 112),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1641,Z5693,Z1641,Z1641⟩,⟨(R u116 Z2647 116),Z7189,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u1 Z395 1),Z3782,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5042,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z1842 u44 44) u52 52),(R (R Z5842 u48 48) u112 112),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2836,Z7519,Z2836,Z2836⟩⟩,⟨⟨(R u108 Z579 108),Z4099,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1232,(R (R Z5356 u48 48) u112 112),Z1232,Z1232⟩,⟨(R u71 Z2019 71),Z6786,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3022 57)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3384,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z784 u48 48),(R (R Z4657 u48 48) u112 112),(R Z784 u48 48),(R Z784 u48 48)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5603 u102 102),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2451 u112 112),Z6991,(R Z2451 u112 112),(R Z2451 u112 112)⟩⟩,⟨⟨(R u7 Z305 7),Z3613,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z945 84),(R Z4926 u102 102),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u1 Z1672 1),(R (R (R Z5725 u48 48) u102 102) u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z7227,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨Z452,Z3827,Z452,Z452⟩,⟨Z1128,Z5214,Z1128,Z1128⟩,⟨(R u116 (R u108 Z1861 108) 116),Z5860,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨Z2862,(R Z7591 u28 28),Z2862,Z2862⟩⟩,⟨⟨(R u93 Z628 93),(R (R Z4286 u48 48) u112 112),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1288,(R (R Z5397 u48 48) u112 112),Z1288,Z1288⟩,⟨(R (R Z2078 u102 102) u112 112),Z6834,(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3441,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u1 Z819 1),Z4696,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1563,(R (R Z5636 u48 48) u112 112),Z1563,Z1563⟩,⟨(R u121 Z2547 121),Z7028,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z327 71),Z3649,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1007 84),(R Z4980 u102 102),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1734 u42 42),(R Z5746 u102 102),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7300,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z487,Z3863,Z487,Z487⟩,⟨(R u71 Z1167 71),(R (R (R Z5261 u48 48) u102 102) u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z1920 u102 102),Z6723,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7694 u28 28),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u46 Z667 46),(R Z4427 u102 102),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1358,Z5440,Z1358,Z1358⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6866,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,Z3242⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z3315 u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z716 7),(R (R (R Z4525 u48 48) u102 102) u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1421,Z5482,Z1421,Z1421⟩,⟨Z2310,Z6903,Z2310,Z2310⟩⟩,⟨⟨Z185,Z3517,Z185,Z185⟩,⟨(R Z887 u20 20),Z4808,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1598,(R (R Z5680 u48 48) u112 112),Z1598,Z1598⟩,⟨Z2625,(R Z7130 u28 28),Z2625,Z2625⟩⟩,⟨⟨(R u71 Z363 71),Z3735,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u93 Z1058 93),(R (R (R Z5022 u48 48) u107 107) u112 112),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R Z1813 u107 107),(R (R Z5821 u48 48) u112 112),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u126 Z2813 126),(R Z7446 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z548,(R (R Z4022 u48 48) u112 112),Z548,Z548⟩,⟨(R u84 Z1213 84),Z5312,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u7 Z1990 7),Z6756,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7760 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3352,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z758,Z4627,Z758,Z758⟩,⟨(R u84 Z1440 84),(R Z5587 u102 102),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2413,(R Z6949 u28 28),Z2413,Z2413⟩⟩,⟨⟨Z269,Z3566,Z269,Z269⟩,⟨Z910,(R (R Z4886 u48 48) u112 112),Z910,Z910⟩,⟨Z1649,Z5698,Z1649,Z1649⟩,⟨Z2652,Z7201,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z415 65),Z3787,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1108,Z5047,Z1108,Z1108⟩,⟨(R u116 Z1847 116),(R (R Z5846 u48 48) u112 112),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2847,(R Z7526 u28 28),Z2847,Z2847⟩⟩,⟨⟨(R u108 Z585 108),(R Z4219 u107 107),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R u57 Z1245 57),Z5362,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2024,(R Z6796 u28 28),Z2024,Z2024⟩,(R u57 Z3032 57)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3390,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z796,(R (R Z4662 u48 48) u112 112),Z796,Z796⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R (R Z5618 u48 48) u107 107) u112 112),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u57 Z2509 57),(R Z6996 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z314 7),Z3617,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z952 84),Z4932,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u65 Z1694 65),(R Z5729 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z7243,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u106 Z470 106),Z3833,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u7 Z1137 7),Z5239,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1871,Z5864,Z1871,Z1871⟩,⟨Z2866,Z7605,Z2866,Z2866⟩⟩,⟨⟨(R u93 Z635 93),Z4319,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5401 u48 48) u112 112),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2082 u102 102) u112 112),(R Z6841 u28 28),(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3449,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u1 Z827 1),Z4731,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1577 u29 29),Z5643,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2556,Z7046,Z2556,Z2556⟩⟩,⟨⟨(R u71 Z331 71),Z3658,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z4986,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u106 Z1752 106),(R (R (R Z5789 u48 48) u107 107) u112 112),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2749,(R Z7355 u28 28),Z2749,Z2749⟩⟩,⟨⟨Z499,Z3875,Z499,Z499⟩,⟨(R u71 Z1174 71),(R Z5280 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1925,Z6731,Z1925,Z1925⟩,⟨(R u116 Z2905 116),Z7713,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z680,(R (R Z4443 u48 48) u112 112),Z680,Z680⟩,⟨(R Z1365 u28 28),Z5450,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2204,Z6884,Z2204,Z2204⟩,Z3247⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3321,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z723 7),(R Z4531 u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1427,(R (R Z5491 u48 48) u112 112),Z1427,Z1427⟩,⟨Z2334,Z6910,Z2334,Z2334⟩⟩,⟨⟨Z194,Z3524,Z194,Z194⟩,⟨Z895,(R (R Z4831 u48 48) u112 112),Z895,Z895⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5684,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2634 u52 52),Z7145,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z367 71),Z3754,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1072,Z5030,Z1072,Z1072⟩,⟨(R Z1817 u107 107),Z5825,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2826,Z7454,Z2826,Z2826⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4030,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u84 Z1220 84),(R (R Z5320 u48 48) u112 112),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u7 Z1996 7),Z6763,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2961 121),Z7777,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3359,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z770,Z4639,Z770,Z770⟩,⟨(R u93 Z1484 93),Z5592,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2423 u48 48),Z6964,(R Z2423 u48 48),(R Z2423 u48 48)⟩⟩,⟨⟨Z287,Z3572,Z287,Z287⟩,⟨Z932,Z4892,Z932,Z932⟩,⟨Z1654,Z5704,Z1654,Z1654⟩,⟨Z2658,Z7210,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z424 65),Z3805,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1114,Z5053,Z1114,Z1114⟩,⟨(R u116 (R u108 Z1852 108) 116),(R (R Z5850 u48 48) u112 112),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨Z2852,(R Z7568 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R u108 Z591 108),(R (R Z4226 u48 48) u112 112),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z5370 u102 102),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2042,Z6813,Z2042,Z2042⟩,(R u121 Z3046 121)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3418,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z806 u112 112),(R (R Z4667 u48 48) u112 112),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨(R u126 Z1544 126),(R (R Z5625 u48 48) u112 112),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u57 Z2518 57),Z7003,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z318 71),Z3632,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z997 84),(R Z4941 u102 102),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u65 Z1701 65),(R (R (R Z5735 u48 48) u102 102) u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z7252 u28 28),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨Z478,Z3840,Z478,Z478⟩,⟨(R u7 Z1145 7),Z5250,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1894,Z5871,Z1894,Z1894⟩,⟨Z2873,Z7636,Z2873,Z2873⟩⟩,⟨⟨Z647,(R Z4335 u107 107),Z647,Z647⟩,⟨(R Z1336 u122 122),Z5417,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u57 Z2099 57),(R Z6847 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u126 Z3203 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3471,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z849 65),Z4769,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u93 Z1581 93),Z5650,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7077,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z335 7),Z3666,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z4994,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1765,(R (R (R Z5797 u48 48) u107 107) u112 112),Z1765,Z1765⟩,⟨Z2758,(R Z7401 u28 28),Z2758,Z2758⟩⟩,⟨⟨Z514,Z3883,Z514,Z514⟩,⟨Z1186,Z5289,Z1186,Z1186⟩,⟨Z1931,Z6739,Z1931,Z1931⟩,⟨(R u116 Z2911 116),(R Z7738 u28 28),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z690,Z4461,Z690,Z690⟩,⟨Z1378,(R Z5458 u102 102),Z1378,Z1378⟩,⟨(R Z2210 u44 44),Z6888,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3257⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3327,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z739 71),(R (R (R Z4595 u48 48) u107 107) u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u84 Z1431 84),Z5495,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6924,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3531,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z902 84),(R (R (R Z4852 u48 48) u102 102) u112 112),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1633,(R (R Z5689 u48 48) u112 112),Z1633,Z1633⟩,⟨(R u116 Z2643 116),Z7164,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z386,Z3775,Z386,Z386⟩,⟨Z1082,(R (R Z5038 u48 48) u112 112),Z1082,Z1082⟩,⟨Z1825,(R (R Z5838 u48 48) u112 112),Z1825,Z1825⟩,⟨Z2831,Z7471,Z2831,Z2831⟩⟩,⟨⟨Z574,(R (R Z4093 u48 48) u112 112),Z574,Z574⟩,⟨Z1224,(R Z5341 u102 102),Z1224,Z1224⟩,⟨(R u71 Z2012 71),Z6774,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3018⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3376,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z780 u48 48),(R (R Z4651 u48 48) u112 112),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R (R u93 Z1495 93) u125 125),(R (R Z5599 u102 102) u107 107),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2443,Z6975,Z2443,Z2443⟩⟩,⟨⟨(R Z296 u102 102),Z3579,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z941 u20 20),Z4899,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1658,(R (R Z5720 u102 102) u107 107),Z1658,Z1658⟩,⟨(R u116 Z2694 116),Z7219,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u65 Z431 65),Z3823,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1124,(R Z5197 u102 102),Z1124,Z1124⟩,⟨Z1857,Z5855,Z1857,Z1857⟩,⟨Z2856,Z7585,Z2856,Z2856⟩⟩,⟨⟨(R Z620 u29 29),Z4239,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u121 Z1276 121),(R (R Z5390 u48 48) u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2053,Z6824,Z2053,Z2053⟩,(R u121 Z3059 121)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3427,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z810 u112 112),Z4676,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z1558,Z5629,Z1558,Z1558⟩,⟨(R u121 Z2538 121),Z7016,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z322 71),Z3642,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z4959 u48 48) u112 112),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1712,(R Z5739 u102 102),Z1712,Z1712⟩,⟨Z2735,Z7267,Z2735,Z2735⟩⟩,⟨⟨Z483,Z3859,Z483,Z483⟩,⟨(R u71 Z1158 71),Z5256,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1909,Z6717,Z1909,Z1909⟩,⟨Z2877,(R Z7688 u28 28),Z2877,Z2877⟩⟩,⟨⟨(R u46 Z656 46),Z4347,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1341,(R (R Z5436 u48 48) u112 112),Z1341,Z1341⟩,⟨(R u121 Z2126 121),Z6856,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3231⟩⟩,⟨⟨⟨Z156,Z3489,Z156,Z156⟩,⟨(R u65 Z856 65),(R (R Z4777 u48 48) u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1588,(R Z5657 u102 102),Z1588,Z1588⟩,⟨(R u116 Z2589 116),(R Z7097 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u7 Z339 7),Z3689,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1030,Z4999,Z1030,Z1030⟩,⟨Z1771,(R (R (R Z5801 u48 48) u107 107) u112 112),Z1771,Z1771⟩,⟨(R Z2767 u125 125),Z7417,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z525,Z3915,Z525,Z525⟩,⟨Z1198,(R (R Z5295 u48 48) u112 112),Z1198,Z1198⟩,⟨(R u46 Z1939 46),Z6745,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u116 Z2921 116),(R Z7743 u28 28),(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R Z702 u110 110),(R (R Z4485 u48 48) u112 112),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1386,(R Z5462 u102 102),Z1386,Z1386⟩,⟨(R u108 (R u106 Z2283 106) 108),Z6892,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,(R Z3261 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u126 Z3301 126),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z710 7),Z4503,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1391,(R Z5479 u107 107),Z1391,Z1391⟩,⟨(R u46 Z2297 46),Z6898,(R u46 Z2297 46),(R u46 Z2297 46)⟩⟩,⟨⟨(R Z165 u20 20),Z3503,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z882,(R (R Z4792 u48 48) u112 112),Z882,Z882⟩,⟨(R u93 Z1594 93),(R (R (R Z5673 u48 48) u107 107) u112 112),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2605,Z7123,Z2605,Z2605⟩⟩,⟨⟨(R u7 Z344 7),Z3716,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1053,(R Z5008 u102 102),Z1053,Z1053⟩,⟨Z1788,(R (R Z5818 u48 48) u112 112),Z1788,Z1788⟩,⟨(R u126 Z2803 126),Z7437,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R Z545 u107 107),Z4002,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u84 Z1209 84),Z5303,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u7 Z1984 7),Z6753,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2945 57),(R Z7751 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3339,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z748 71),(R (R Z4623 u48 48) u112 112),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1436,Z5504,Z1436,Z1436⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6939,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩⟩,⟨⟨Z247,Z3550,Z247,Z247⟩,⟨Z907,(R (R Z4883 u48 48) u112 112),Z907,Z907⟩,⟨Z1642,Z5694,Z1642,Z1642⟩,⟨(R u116 Z2648 116),(R Z7192 u28 28),(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u1 Z396 1),Z3783,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5043,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R Z5843 u48 48) u112 112),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2837,(R Z7522 u28 28),Z2837,Z2837⟩⟩,⟨⟨(R u108 Z581 108),Z4191,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1235,Z5358,Z1235,Z1235⟩,⟨(R u71 Z2021 71),Z6788,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z3029 57)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3385,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z785,(R (R Z4658 u48 48) u112 112),Z785,Z785⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5605 u102 102),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R (R Z2452 u107 107) u112 112),(R Z6993 u28 28),(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩⟩,⟨⟨(R u7 Z306 7),Z3614,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z947 84),(R Z4928 u107 107),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1680,(R Z5726 u102 102),Z1680,Z1680⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z7238 u28 28),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨Z461,Z3828,Z461,Z461⟩,⟨Z1129,(R (R Z5215 u48 48) u112 112),Z1129,Z1129⟩,⟨(R u108 Z1862 108),Z5861,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2863,(R Z7592 u28 28),Z2863,Z2863⟩⟩,⟨⟨Z629,(R (R Z4287 u48 48) u112 112),Z629,Z629⟩,⟨(R (R Z1309 u28 28) u30 30),(R (R Z5398 u48 48) u112 112),(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨(R Z2079 u102 102),Z6836,(R Z2079 u102 102),(R Z2079 u102 102)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3443,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u1 Z821 1),Z4711,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1571,(R (R Z5637 u48 48) u112 112),Z1571,Z1571⟩,⟨(R u121 Z2548 121),Z7030,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z328 71),Z3651,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1008 84),(R Z4982 u107 107),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1735,(R Z5747 u102 102),Z1735,Z1735⟩,⟨(R Z2745 u61 61),(R Z7322 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z493,Z3864,Z493,Z493⟩,⟨(R u71 Z1169 71),(R Z5266 u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z1921 u102 102),Z6724,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7698,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u46 Z670 46),Z4439,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1361,Z5441,Z1361,Z1361⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6869,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3244⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3317,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u7 Z719 7),(R (R (R Z4526 u48 48) u102 102) u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u84 Z1422 84),(R (R Z5488 u48 48) u112 112),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2313,Z6905,Z2313,Z2313⟩⟩,⟨⟨(R u84 Z186 84),Z3519,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z891 84),Z4810,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1604,Z5681,Z1604,Z1604⟩,⟨Z2626,(R Z7132 u28 28),Z2626,Z2626⟩⟩,⟨⟨(R u71 Z364 71),Z3749,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u93 Z1060 93),(R Z5024 u107 107),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1814,(R (R Z5822 u48 48) u112 112),Z1814,Z1814⟩,⟨(R u126 Z2816 126),(R Z7448 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z551,(R (R Z4023 u48 48) u112 112),Z551,Z551⟩,⟨(R u84 Z1215 84),Z5315,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u7 Z1992 7),Z6757,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2955 121),(R Z7762 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3353,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z759,Z4628,Z759,Z759⟩,⟨Z1443,(R Z5589 u107 107),Z1443,Z1443⟩,⟨Z2417,Z6954,Z2417,Z2417⟩⟩,⟨⟨Z270,Z3568,Z270,Z270⟩,⟨Z915,(R (R Z4887 u48 48) u112 112),Z915,Z915⟩,⟨Z1651,Z5699,Z1651,Z1651⟩,⟨Z2655,Z7203,Z2655,Z2655⟩⟩,⟨⟨(R u65 Z418 65),Z3789,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1109,Z5049,Z1109,Z1109⟩,⟨Z1848,(R (R Z5847 u48 48) u112 112),Z1848,Z1848⟩,⟨Z2848,(R Z7528 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u108 Z587 108),Z4221,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u57 Z1250 57),(R Z5365 u102 102),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2030,(R Z6808 u28 28),Z2030,Z2030⟩,(R u57 Z3033 57)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3412,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z798,(R (R Z4663 u48 48) u112 112),Z798,Z798⟩,⟨(R u126 Z1539 126),(R Z5620 u107 107),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u57 Z2512 57),(R Z6998 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z315 7),Z3619,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z958,Z4935,Z958,Z958⟩,⟨(R u65 Z1695 65),(R (R (R Z5732 u48 48) u102 102) u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z7248 u28 28),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u106 Z473 106),Z3835,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u7 Z1139 7),(R (R Z5240 u48 48) u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1879,Z5866,Z1879,Z1879⟩,⟨Z2868,Z7607,Z2868,Z2868⟩⟩,⟨⟨(R u93 Z637 93),Z4321,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5402 u48 48) u112 112),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2083,(R Z6842 u28 28),Z2083,Z2083⟩,(R u116 (R u108 Z3114 108) 116)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3452,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z843 65),Z4739,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1578,Z5645,Z1578,Z1578⟩,⟨Z2560,Z7048,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z332 71),Z3661,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z4989,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u106 Z1753 106),(R Z5792 u107 107),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2751,(R Z7356 u28 28),Z2751,Z2751⟩⟩,⟨⟨Z500,Z3880,Z500,Z500⟩,⟨(R u71 Z1175 71),(R (R Z5285 u48 48) u112 112),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u46 Z1926 46),Z6733,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2908,(R Z7733 u28 28),Z2908,Z2908⟩⟩,⟨⟨Z683,Z4447,Z683,Z683⟩,⟨Z1372,Z5451,Z1372,Z1372⟩,⟨Z2207,Z6885,Z2207,Z2207⟩,Z3254⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3323,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z725 7),(R Z4543 u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u84 Z1428 84),(R (R Z5492 u48 48) u112 112),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2336,Z6911,Z2336,Z2336⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3527,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z897,(R Z4838 u102 102),Z897,Z897⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5685,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2635 u52 52),Z7147,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z368 71),Z3756,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1076,Z5033,Z1076,Z1076⟩,⟨Z1818,Z5828,Z1818,Z1818⟩,⟨Z2827,Z7461,Z2827,Z2827⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4069,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u84 Z1221 84),Z5321,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u7 Z1997 7),(R Z6769 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2962 121),Z7826,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3372,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z772,Z4640,Z772,Z772⟩,⟨(R u93 Z1485 93),Z5593,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2425 u48 48),Z6965,(R Z2425 u48 48),(R Z2425 u48 48)⟩⟩,⟨⟨Z290,Z3574,Z290,Z290⟩,⟨Z935,Z4894,Z935,Z935⟩,⟨Z1655,Z5706,Z1655,Z1655⟩,⟨Z2659,Z7216,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z427 65),Z3806,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1118,Z5054,Z1118,Z1118⟩,⟨(R u108 Z1853 108),(R (R Z5851 u48 48) u112 112),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2853,(R Z7578 u28 28),Z2853,Z2853⟩⟩,⟨⟨(R u108 Z592 108),(R (R Z4227 u48 48) u112 112),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R u121 Z1270 121),(R Z5372 u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2046,Z6818,Z2046,Z2046⟩,(R u121 Z3048 121)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3422,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z807 u112 112),(R (R Z4670 u48 48) u112 112),(R Z807 u112 112),(R Z807 u112 112)⟩,⟨(R u126 Z1545 126),Z5626,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u57 Z2521 57),Z7004,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 Z319 71),Z3633,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z998 84),(R (R Z4945 u48 48) u112 112),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u65 Z1703 65),(R (R (R Z5736 u48 48) u102 102) u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2713 116),(R Z7254 u28 28),(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u106 Z479 106),Z3841,(R u106 Z479 106),(R u106 Z479 106)⟩,⟨(R u7 Z1146 7),(R (R Z5251 u48 48) u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1895,Z5872,Z1895,Z1895⟩,⟨Z2874,(R Z7644 u28 28),Z2874,Z2874⟩⟩,⟨⟨Z652,(R (R Z4341 u48 48) u112 112),Z652,Z652⟩,⟨(R Z1337 u122 122),Z5431,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6848,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,(R u126 Z3208 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3472,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z851 65),Z4772,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u93 Z1582 93),Z5652,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z7085 u28 28),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u7 Z336 7),Z3668,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z4995 u48 48) u112 112),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1767,(R (R (R Z5798 u48 48) u107 107) u112 112),Z1767,Z1767⟩,⟨Z2761,Z7406,Z2761,Z2761⟩⟩,⟨⟨Z515,Z3884,Z515,Z515⟩,⟨Z1191,(R (R Z5292 u48 48) u112 112),Z1191,Z1191⟩,⟨(R u46 Z1933 46),Z6740,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z2912,(R Z7740 u28 28),Z2912,Z2912⟩⟩,⟨⟨Z692,Z4463,Z692,Z692⟩,⟨Z1379,(R Z5459 u102 102),Z1379,Z1379⟩,⟨(R Z2212 u44 44),Z6889,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R Z3258 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3328,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z740 71),(R Z4600 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1432,Z5497,Z1432,Z1432⟩,⟨(R (R Z2346 u110 110) u125 125),Z6925,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3545,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z903 84),(R Z4853 u102 102),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1637,(R (R Z5690 u48 48) u112 112),Z1637,Z1637⟩,⟨(R u116 Z2644 116),Z7166,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z387,Z3776,Z387,Z387⟩,⟨Z1088,(R (R Z5039 u48 48) u112 112),Z1088,Z1088⟩,⟨Z1831,(R (R Z5839 u48 48) u112 112),Z1831,Z1831⟩,⟨Z2832,(R Z7491 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R u108 Z576 108),(R (R Z4094 u48 48) u112 112),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u84 Z1225 84),Z5344,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u71 Z2013 71),Z6780,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z3019 57)⟩⟩,⟨⟨⟨Z35,Z3378,Z35,Z35⟩,⟨(R Z781 u48 48),(R (R Z4652 u48 48) u112 112),(R Z781 u48 48),(R Z781 u48 48)⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5600 u102 102),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R (R Z2448 u107 107) u112 112),Z6976,(R (R Z2448 u107 107) u112 112),(R (R Z2448 u107 107) u112 112)⟩⟩,⟨⟨(R Z297 u102 102),Z3609,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z942 u20 20),Z4901,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1659,(R (R Z5722 u102 102) u107 107),Z1659,Z1659⟩,⟨(R u116 Z2695 116),Z7220,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z436,Z3824,Z436,Z436⟩,⟨Z1125,Z5200,Z1125,Z1125⟩,⟨(R u116 (R u108 Z1858 108) 116),Z5856,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2858,(R Z7588 u28 28),Z2858,Z2858⟩⟩,⟨⟨Z621,Z4263,Z621,Z621⟩,⟨(R u121 Z1277 121),Z5391,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2054 u48 48),(R Z6829 u28 28),(R Z2054 u48 48),(R Z2054 u48 48)⟩,(R Z3069 u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3428,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z811,Z4679,Z811,Z811⟩,⟨Z1559,(R (R Z5632 u48 48) u112 112),Z1559,Z1559⟩,⟨(R u121 Z2541 121),Z7017,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z324 71),Z3644,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1004 84),Z4960,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1715,(R Z5741 u102 102),Z1715,Z1715⟩,⟨(R (R Z2740 u54 54) u61 61),Z7273,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u106 Z484 106),Z3860,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u71 Z1161 71),Z5257,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1911,Z6719,Z1911,Z1911⟩,⟨Z2878,(R Z7689 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z657,Z4359,Z657,Z657⟩,⟨Z1352,Z5437,Z1352,Z1352⟩,⟨(R u121 Z2128 121),Z6858,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨⟨Z159,Z3495,Z159,Z159⟩,⟨Z859,Z4779,Z859,Z859⟩,⟨Z1589,(R Z5658 u102 102),Z1589,Z1589⟩,⟨Z2596,Z7100,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z340 7),Z3690,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1044 u29 29),Z5000,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1773,(R Z5802 u107 107),Z1773,Z1773⟩,⟨(R Z2769 u125 125),Z7418,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z540,Z3923,Z540,Z540⟩,⟨Z1202,(R (R Z5296 u48 48) u112 112),Z1202,Z1202⟩,⟨(R u46 Z1942 46),Z6748,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u116 Z2923 116),(R Z7745 u28 28),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z4486 u48 48) u112 112),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1387,(R Z5473 u107 107),Z1387,Z1387⟩,⟨(R u108 (R u106 Z2284 106) 108),Z6893,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,(R Z3263 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u126 Z3303 126),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z713 7),Z4510,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1392,(R Z5480 u107 107),Z1392,Z1392⟩,⟨(R u46 Z2300 46),Z6900,(R u46 Z2300 46),(R u46 Z2300 46)⟩⟩,⟨⟨(R Z166 u20 20),Z3505,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z884,(R (R Z4806 u48 48) u112 112),Z884,Z884⟩,⟨(R u93 Z1595 93),(R Z5675 u107 107),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2611 u122 122),(R Z7128 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u71 Z361 71),Z3719,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u93 Z1054 93),(R Z5009 u102 102),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1790,(R (R Z5819 u48 48) u112 112),Z1790,Z1790⟩,⟨(R u126 Z2807 126),(R Z7444 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z546,(R Z4014 u107 107),Z546,Z546⟩,⟨Z1210,Z5305,Z1210,Z1210⟩,⟨(R u7 Z1986 7),(R Z6754 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2946 57),(R Z7753 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3341,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u71 Z749 71),(R (R Z4624 u48 48) u112 112),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u84 Z1437 84),Z5506,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R u46 (R Z2370 u42 42) 46) u48 48),Z6940,(R (R u46 (R Z2370 u42 42) 46) u48 48),(R (R u46 (R Z2370 u42 42) 46) u48 48)⟩⟩,⟨⟨Z258,Z3563,Z258,Z258⟩,⟨Z908,(R (R Z4884 u48 48) u112 112),Z908,Z908⟩,⟨Z1644,Z5695,Z1644,Z1644⟩,⟨(R u116 Z2649 116),Z7195,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u1 Z398 1),Z3784,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1103,Z5045,Z1103,Z1103⟩,⟨Z1845,(R (R Z5844 u48 48) u112 112),Z1845,Z1845⟩,⟨Z2838,(R Z7523 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u108 Z582 108),Z4203,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u57 Z1239 57),Z5360,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2022 71),Z6794,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z3030 57)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3386,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z787,(R (R Z4659 u48 48) u112 112),Z787,Z787⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5606 u102 102),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R Z2453 u107 107),(R Z6994 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩⟩,⟨⟨(R u7 Z309 7),Z3615,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z948 84),Z4929,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u65 Z1689 65),(R Z5727 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2704 116),Z7241,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R Z462 u42 42),Z3829,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u7 Z1132 7),Z5220,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u116 Z1863 116),Z5862,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2864,(R Z7594 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R u93 Z631 93),(R (R Z4288 u48 48) u112 112),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5399 u48 48) u112 112),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2080 u102 102) u112 112),(R Z6839 u28 28),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨Z88,Z3445,Z88,Z88⟩,⟨(R u1 Z823 1),Z4719,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1572,Z5641,Z1572,Z1572⟩,⟨(R u121 Z2550 121),Z7040,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z329 71),Z3653,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z4984 u48 48) u112 112),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u106 Z1740 106),(R Z5750 u102 102),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2746,Z7337,Z2746,Z2746⟩⟩,⟨⟨Z496,Z3866,Z496,Z496⟩,⟨(R u71 Z1171 71),(R Z5277 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z1922 u102 102),Z6725,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2903 u52 52) u64 64),Z7705,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R Z673 u30 30),Z4440,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R Z1363 u28 28),(R (R Z5447 u48 48) u112 112),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2200,Z6875,Z2200,Z2200⟩,Z3245⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3318,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z720 7),(R (R (R Z4527 u48 48) u102 102) u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u84 Z1425 84),(R (R Z5489 u48 48) u112 112),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2321 u61 61),Z6906,(R Z2321 u61 61),(R Z2321 u61 61)⟩⟩,⟨⟨(R u84 Z187 84),Z3521,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z892 84),Z4811,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1606,Z5682,Z1606,Z1606⟩,⟨Z2629,(R Z7134 u28 28),Z2629,Z2629⟩⟩,⟨⟨(R u71 Z365 71),Z3750,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u93 Z1064 93),(R Z5026 u107 107),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R Z1815 u107 107),Z5823,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2821 u102 102),(R Z7450 u28 28),(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨Z557,(R (R Z4024 u48 48) u112 112),Z557,Z557⟩,⟨Z1217,(R Z5316 u102 102),Z1217,Z1217⟩,⟨(R u7 Z1993 7),Z6759,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2956 121),(R Z7767 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3355,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z764,Z4633,Z764,Z764⟩,⟨(R u93 Z1475 93),Z5590,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2418,Z6958,Z2418,Z2418⟩⟩,⟨⟨Z271,Z3569,Z271,Z271⟩,⟨Z917,(R (R Z4888 u48 48) u112 112),Z917,Z917⟩,⟨Z1652,Z5701,Z1652,Z1652⟩,⟨Z2656,Z7204,Z2656,Z2656⟩⟩,⟨⟨(R u65 Z421 65),Z3801,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1110,Z5050,Z1110,Z1110⟩,⟨(R u108 Z1849 108),(R (R Z5848 u48 48) u112 112),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2850,Z7541,Z2850,Z2850⟩⟩,⟨⟨(R u108 Z588 108),Z4223,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u57 Z1251 57),(R (R (R Z5366 u48 48) u102 102) u112 112),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2033,Z6810,Z2033,Z2033⟩,(R u57 Z3034 57)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3413,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z801,(R (R Z4664 u48 48) u112 112),Z801,Z801⟩,⟨(R u126 Z1541 126),(R Z5622 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2515 57),(R Z7000 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u7 Z316 7),Z3620,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z961,Z4939,Z961,Z961⟩,⟨(R u65 Z1698 65),(R (R (R Z5733 u48 48) u102 102) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z7249 u28 28),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u106 Z476 106),Z3837,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u7 Z1141 7),(R Z5247 u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1883,Z5868,Z1883,Z1883⟩,⟨Z2869,Z7613,Z2869,Z2869⟩⟩,⟨⟨(R u93 Z641 93),Z4322,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1322,Z5403,Z1322,Z1322⟩,⟨(R u57 Z2095 57),(R Z6843 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3469,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z845 65),(R (R Z4744 u48 48) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1579 u29 29),Z5646,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2570,(R Z7072 u28 28),Z2570,Z2570⟩⟩,⟨⟨(R u71 Z333 71),Z3663,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u84 Z1013 84),Z4990,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u106 Z1758 106),(R Z5795 u107 107),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2755,(R Z7357 u28 28),Z2755,Z2755⟩⟩,⟨⟨Z503,Z3881,Z503,Z503⟩,⟨Z1182,Z5286,Z1182,Z1182⟩,⟨Z1928,Z6735,Z1928,Z1928⟩,⟨(R u116 Z2909 116),(R Z7734 u28 28),(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨Z686,Z4455,Z686,Z686⟩,⟨Z1373,Z5453,Z1373,Z1373⟩,⟨Z2208,Z6886,Z2208,Z2208⟩,Z3255⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3325,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z733 71),(R Z4549 u102 102),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u84 Z1429 84),(R (R Z5493 u48 48) u112 112),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6912,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3528,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z899,(R (R Z4842 u48 48) u112 112),Z899,Z899⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5687 u48 48) u112 112),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u116 Z2640 116),Z7153,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u71 Z369 71),Z3757,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1077,(R (R Z5036 u48 48) u112 112),Z1077,Z1077⟩,⟨Z1819,Z5832,Z1819,Z1819⟩,⟨Z2828,Z7463,Z2828,Z2828⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4071,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1222,Z5324,Z1222,Z1222⟩,⟨(R u71 Z2007 71),Z6771,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2963 121),Z7831,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3373,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z775,(R (R Z4649 u48 48) u112 112),Z775,Z775⟩,⟨(R u93 Z1487 93),Z5594,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2427,Z6966,Z2427,Z2427⟩⟩,⟨⟨Z294,Z3575,Z294,Z294⟩,⟨(R Z938 u20 20),Z4896,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1656,(R (R Z5717 u102 102) u107 107),Z1656,Z1656⟩,⟨Z2665,(R Z7217 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z428 65),Z3818,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1121,Z5056,Z1121,Z1121⟩,⟨(R u108 Z1855 108),(R (R Z5852 u48 48) u112 112),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2854,Z7581,Z2854,Z2854⟩⟩,⟨⟨Z593,(R (R Z4228 u48 48) u112 112),Z593,Z593⟩,⟨(R u121 Z1271 121),(R (R (R Z5383 u48 48) u107 107) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2049,Z6821,Z2049,Z2049⟩,(R u121 Z3055 121)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3424,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z808 u112 112),(R (R Z4671 u48 48) u112 112),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R u126 Z1546 126),Z5627,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2524 57),Z7011,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u71 Z320 71),Z3635,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z4947,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u65 Z1704 65),(R (R (R Z5737 u48 48) u102 102) u112 112),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2719,(R Z7256 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R u106 Z481 106),Z3854,(R u106 Z481 106),(R u106 Z481 106)⟩,⟨(R u7 Z1148 7),Z5252,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1897,Z6713,Z1897,Z1897⟩,⟨Z2875,(R Z7645 u28 28),Z2875,Z2875⟩⟩,⟨⟨Z653,(R (R Z4342 u48 48) u112 112),Z653,Z653⟩,⟨(R Z1339 u122 122),(R Z5432 u102 102),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6849,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3475,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z853 65),(R Z4773 u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u93 Z1583 93),(R Z5655 u102 102),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7088,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z337 7),Z3670,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1017 84),Z4997,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1768,(R (R (R Z5799 u48 48) u107 107) u112 112),Z1768,Z1768⟩,⟨Z2764,(R Z7413 u28 28),Z2764,Z2764⟩⟩,⟨⟨Z519,Z3886,Z519,Z519⟩,⟨Z1196,(R (R Z5293 u48 48) u112 112),Z1196,Z1196⟩,⟨(R u46 Z1935 46),Z6741,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2914,(R Z7741 u28 28),Z2914,Z2914⟩⟩,⟨⟨(R Z700 u110 110),Z4467,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1381,(R Z5460 u102 102),Z1381,Z1381⟩,⟨(R Z2213 u44 44),Z6890,(R Z2213 u44 44),(R Z2213 u44 44)⟩,(R Z3259 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3333,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z742 71),(R Z4619 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1433,Z5498,Z1433,Z1433⟩,⟨(R Z2347 u125 125),Z6926,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3546,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z904 84),(R (R (R Z4869 u48 48) u107 107) u112 112),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1638,(R (R Z5691 u48 48) u112 112),Z1638,Z1638⟩,⟨(R u116 Z2645 116),Z7176,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u1 Z389 1),Z3778,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5040 u48 48) u112 112),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z1839 u44 44) u52 52),(R (R Z5840 u48 48) u112 112),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2833,(R Z7502 u28 28),Z2833,Z2833⟩⟩,⟨⟨Z577,(R (R Z4095 u48 48) u112 112),Z577,Z577⟩,⟨(R u84 Z1226 84),(R (R Z5345 u48 48) u112 112),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u71 Z2016 71),(R Z6783 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z3020 57)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3380,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z782 u48 48),(R (R Z4654 u48 48) u112 112),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R (R u93 Z1497 93) u125 125),(R (R (R Z5601 u48 48) u102 102) u112 112),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z6982 u28 28),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩⟩,⟨⟨(R Z298 u102 102),Z3610,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z943,Z4903,Z943,Z943⟩,⟨(R u1 Z1663 1),(R (R Z5723 u102 102) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z7222,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨Z440,Z3825,Z440,Z440⟩,⟨Z1126,(R (R Z5201 u48 48) u112 112),Z1126,Z1126⟩,⟨(R u108 Z1859 108),Z5858,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2859,(R Z7589 u28 28),Z2859,Z2859⟩⟩,⟨⟨(R Z625 u29 29),Z4284,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5392,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R Z2055 u48 48),Z6831,(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z3071⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3430,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u1 Z814 1),Z4683,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1560,(R (R Z5633 u48 48) u112 112),Z1560,Z1560⟩,⟨(R u121 Z2542 121),Z7024,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z325 71),Z3645,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z4964,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1718,(R Z5742 u102 102),Z1718,Z1718⟩,⟨(R (R Z2741 u54 54) u61 61),Z7275,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u106 Z485 106),Z3861,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R u71 Z1163 71),(R (R Z5259 u102 102) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1914,Z6720,Z1914,Z1914⟩,⟨Z2888,(R Z7690 u28 28),Z2888,Z2888⟩⟩,⟨⟨Z663,Z4423,Z663,Z663⟩,⟨Z1353,Z5438,Z1353,Z1353⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6863,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3498,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z864,Z4781,Z864,Z864⟩,⟨(R u93 Z1590 93),(R Z5660 u102 102),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u116 Z2598 116),Z7102,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u7 Z341 7),Z3691,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1046,Z5001,Z1046,Z1046⟩,⟨Z1779,(R Z5807 u107 107),Z1779,Z1779⟩,⟨(R Z2770 u125 125),Z7420,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R Z541 u107 107),Z3927,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R Z1203 u20 20),(R (R Z5297 u48 48) u112 112),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z1947 u54 54),Z6749,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨Z2928,(R Z7747 u28 28),Z2928,Z2928⟩⟩,⟨⟨(R Z704 u110 110),(R (R Z4487 u48 48) u112 112),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1388,(R (R (R Z5474 u48 48) u107 107) u112 112),Z1388,Z1388⟩,⟨(R (R u108 (R Z2293 u107 107) 108) u112 112),Z6894,(R (R u108 (R Z2293 u107 107) 108) u112 112),(R (R u108 (R Z2293 u107 107) 108) u112 112)⟩,(R u126 Z3291 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u126 Z3305 126),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z714 7),(R Z4521 u102 102),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1393,(R (R Z5481 u48 48) u112 112),Z1393,Z1393⟩,⟨(R u46 Z2304 46),Z6901,(R u46 Z2304 46),(R u46 Z2304 46)⟩⟩,⟨⟨(R u84 Z184 84),Z3506,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z885 u20 20),Z4807,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1597,(R Z5677 u107 107),Z1597,Z1597⟩,⟨Z2613,(R Z7129 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z362 71),Z3722,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1056,(R Z5011 u102 102),Z1056,Z1056⟩,⟨Z1791,(R (R Z5820 u48 48) u112 112),Z1791,Z1791⟩,⟨(R u126 Z2809 126),(R Z7445 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z547,(R (R Z4021 u48 48) u112 112),Z547,Z547⟩,⟨Z1212,Z5310,Z1212,Z1212⟩,⟨(R u7 Z1987 7),Z6755,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2947 57),(R Z7754 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3351,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z751 71),Z4625,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u84 Z1438 84),Z5508,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2401,Z6941,Z2401,Z2401⟩⟩,⟨⟨Z268,Z3564,Z268,Z268⟩,⟨Z909,(R (R Z4885 u48 48) u112 112),Z909,Z909⟩,⟨Z1646,Z5697,Z1646,Z1646⟩,⟨Z2651,Z7197,Z2651,Z2651⟩⟩,⟨⟨(R u1 Z402 1),Z3786,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1105,Z5046,Z1105,Z1105⟩,⟨(R u108 Z1846 108),(R (R Z5845 u48 48) u112 112),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2839,(R Z7524 u28 28),Z2839,Z2839⟩⟩,⟨⟨Z583,(R Z4211 u102 102),Z583,Z583⟩,⟨(R u57 Z1244 57),Z5361,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u71 Z2023 71),Z6795,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z3031 57)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3388,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z795,(R (R Z4660 u48 48) u112 112),Z795,Z795⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5607 u102 102),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2507,(R Z6995 u28 28),Z2507,Z2507⟩⟩,⟨⟨(R u7 Z312 7),Z3616,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u84 Z950 84),(R (R Z4930 u48 48) u112 112),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u65 Z1692 65),(R Z5728 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z7242,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R Z464 u42 42),Z3830,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u7 Z1135 7),Z5235,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z5863,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨Z2865,(R Z7596 u28 28),Z2865,Z2865⟩⟩,⟨⟨Z632,Z4303,Z632,Z632⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5400 u48 48) u112 112),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2081 u112 112),(R Z6840 u28 28),(R Z2081 u112 112),(R Z2081 u112 112)⟩,(R u108 Z3103 108)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3446,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u1 Z825 1),Z4729,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1574 u29 29),Z5642,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u121 Z2551 121),(R Z7043 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z330 71),Z3656,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1010 84),Z4985,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u106 Z1746 106),(R Z5752 u102 102),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2748,(R Z7354 u28 28),Z2748,Z2748⟩⟩,⟨⟨Z497,Z3868,Z497,Z497⟩,⟨(R u71 Z1172 71),(R (R (R Z5278 u48 48) u107 107) u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1923,Z6726,Z1923,Z1923⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7707,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z679,(R (R Z4442 u48 48) u112 112),Z679,Z679⟩,⟨(R Z1364 u28 28),Z5449,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2202,Z6877,Z2202,Z2202⟩,Z3246⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3319,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z722 7),(R (R (R Z4528 u48 48) u102 102) u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1426,(R (R Z5490 u48 48) u112 112),Z1426,Z1426⟩,⟨Z2332,(R Z6907 u28 28),Z2332,Z2332⟩⟩,⟨⟨Z189,Z3522,Z189,Z189⟩,⟨(R u84 Z894 84),Z4812,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1614,Z5683,Z1614,Z1614⟩,⟨Z2632,Z7140,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z366 71),Z3753,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u93 Z1067 93),(R (R Z5029 u48 48) u112 112),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R Z1816 u107 107),Z5824,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2825,(R Z7452 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4028,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u84 Z1219 84),Z5319,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u7 Z1995 7),Z6761,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2957 121),Z7769,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3357,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z769,Z4637,Z769,Z769⟩,⟨(R u93 Z1476 93),(R (R Z5591 u48 48) u112 112),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2420,(R Z6961 u28 28),Z2420,Z2420⟩⟩,⟨⟨Z272,Z3570,Z272,Z272⟩,⟨Z928,Z4889,Z928,Z928⟩,⟨Z1653,Z5702,Z1653,Z1653⟩,⟨Z2657,(R Z7205 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u65 Z422 65),Z3803,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1112,Z5052,Z1112,Z1112⟩,⟨(R u116 Z1850 116),(R (R Z5849 u48 48) u112 112),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2851,Z7547,Z2851,Z2851⟩⟩,⟨⟨(R u108 Z590 108),(R (R Z4225 u48 48) u112 112),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u121 Z1265 121),(R Z5368 u102 102),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2036,Z6811,Z2036,Z2036⟩,(R u121 Z3045 121)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3415,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z805,(R (R Z4666 u48 48) u112 112),Z805,Z805⟩,⟨(R u126 Z1542 126),(R Z5624 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2516 57),Z7002,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u7 Z317 7),Z3627,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z969,Z4940,Z969,Z969⟩,⟨(R u65 Z1700 65),(R (R (R Z5734 u48 48) u102 102) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z7250 u28 28),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨Z477,Z3839,Z477,Z477⟩,⟨(R u7 Z1143 7),(R Z5249 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1893,Z5869,Z1893,Z1893⟩,⟨Z2872,(R Z7633 u28 28),Z2872,Z2872⟩⟩,⟨⟨(R u93 Z644 93),Z4323,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1328,Z5411,Z1328,Z1328⟩,⟨(R u57 Z2097 57),(R Z6845 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u126 Z3201 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3470,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z847 65),Z4745,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u93 Z1580 93),Z5648,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7075,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z334,Z3665,Z334,Z334⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z4991 u102 102),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R Z1761 u102 102),(R (R (R Z5796 u48 48) u107 107) u112 112),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2757,Z7378,Z2757,Z2757⟩⟩,⟨⟨Z512,Z3882,Z512,Z512⟩,⟨Z1184,Z5287,Z1184,Z1184⟩,⟨(R u46 Z1929 46),(R Z6738 u28 28),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u116 Z2910 116),(R Z7736 u28 28),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z689,Z4459,Z689,Z689⟩,⟨Z1375,(R (R (R Z5457 u48 48) u102 102) u112 112),Z1375,Z1375⟩,⟨Z2209,Z6887,Z2209,Z2209⟩,Z3256⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3326,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z736 71),(R (R (R Z4594 u48 48) u107 107) u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1430,Z5494,Z1430,Z1430⟩,⟨(R (R Z2344 u110 110) u125 125),Z6920,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3530,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z901 84),(R (R Z4850 u102 102) u107 107),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5688 u48 48) u112 112),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2642 116),Z7158,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 Z370 71),Z3763,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1079,(R (R Z5037 u48 48) u112 112),Z1079,Z1079⟩,⟨Z1822,Z5837,Z1822,Z1822⟩,⟨Z2830,Z7469,Z2830,Z2830⟩⟩,⟨⟨Z573,Z4075,Z573,Z573⟩,⟨Z1223,Z5340,Z1223,Z1223⟩,⟨(R u71 Z2010 71),Z6772,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3375,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z779,(R (R Z4650 u48 48) u112 112),Z779,Z779⟩,⟨(R u93 Z1490 93),Z5595,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2441,(R Z6972 u28 28),Z2441,Z2441⟩⟩,⟨⟨(R Z295 u102 102),Z3577,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z940 u20 20),Z4897,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1657,(R (R (R (R Z5718 u48 48) u102 102) u107 107) u112 112),Z1657,Z1657⟩,⟨(R u116 Z2693 116),Z7218,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u65 Z430 65),Z3822,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1123,Z5196,Z1123,Z1123⟩,⟨(R u116 Z1856 116),Z5853,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2855,Z7582,Z2855,Z2855⟩⟩,⟨⟨Z599,Z4231,Z599,Z599⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5385 u107 107),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R Z2052 u48 48),Z6822,(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u121 Z3057 121)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3425,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z809 u112 112),(R (R Z4672 u48 48) u112 112),(R Z809 u112 112),(R Z809 u112 112)⟩,⟨Z1553,Z5628,Z1553,Z1553⟩,⟨(R u121 Z2535 121),Z7015,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z321 71),Z3641,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1001 84),Z4953,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1706,(R Z5738 u102 102),Z1706,Z1706⟩,⟨Z2731,Z7265,Z2731,Z2731⟩⟩,⟨⟨(R u106 Z482 106),Z3858,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u7 Z1149 7),Z5253,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1908,Z6714,Z1908,Z1908⟩,⟨Z2876,Z7668,Z2876,Z2876⟩⟩,⟨⟨Z654,(R (R Z4343 u48 48) u112 112),Z654,Z654⟩,⟨(R Z1340 u122 122),Z5435,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6851,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3211⟩⟩,⟨⟨⟨Z141,Z3488,Z141,Z141⟩,⟨(R u65 Z854 65),(R Z4775 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1586,(R (R (R Z5656 u48 48) u102 102) u112 112),Z1586,Z1586⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7090,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z338 7),Z3672,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1023,Z4998,Z1023,Z1023⟩,⟨Z1770,(R (R (R Z5800 u48 48) u107 107) u112 112),Z1770,Z1770⟩,⟨(R Z2766 u125 125),Z7416,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z522,Z3895,Z522,Z522⟩,⟨Z1197,(R (R Z5294 u48 48) u112 112),Z1197,Z1197⟩,⟨Z1937,Z6743,Z1937,Z1937⟩,⟨(R u116 Z2916 116),(R Z7742 u28 28),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R Z701 u110 110),(R Z4478 u107 107),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1384,(R Z5461 u102 102),Z1384,Z1384⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z6891 u28 28),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,(R Z3260 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3335,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z745 71),(R (R Z4621 u48 48) u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u84 Z1434 84),Z5501,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6927,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3547,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z905 84),(R Z4871 u107 107),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1640,(R (R Z5692 u48 48) u112 112),Z1640,Z1640⟩,⟨(R u116 Z2646 116),Z7183,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u1 Z392 1),Z3780,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1099 u54 54),(R (R Z5041 u48 48) u112 112),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R Z1840 u44 44),(R (R Z5841 u48 48) u112 112),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2834,(R Z7512 u28 28),Z2834,Z2834⟩⟩,⟨⟨Z578,(R (R Z4096 u48 48) u112 112),Z578,Z578⟩,⟨Z1228,(R Z5352 u102 102),Z1228,Z1228⟩,⟨(R u71 Z2018 71),Z6785,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3021 57)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3382,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z783 u48 48),(R (R Z4655 u48 48) u112 112),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z5602 u102 102),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R (R Z2450 u107 107) u112 112),Z6985,(R (R Z2450 u107 107) u112 112),(R (R Z2450 u107 107) u112 112)⟩⟩,⟨⟨(R u7 Z304 7),Z3611,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z944 84),Z4925,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u1 Z1666 1),(R (R Z5724 u102 102) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z7224,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨Z443,Z3826,Z443,Z443⟩,⟨Z1127,Z5210,Z1127,Z1127⟩,⟨(R u116 Z1860 116),Z5859,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2860,(R Z7590 u28 28),Z2860,Z2860⟩⟩,⟨⟨Z626,(R (R Z4285 u48 48) u112 112),Z626,Z626⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5394,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R (R Z2077 u102 102) u112 112),Z6832,(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3437,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u1 Z817 1),Z4691,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1562,(R (R Z5634 u48 48) u112 112),Z1562,Z1562⟩,⟨(R u121 Z2544 121),Z7026,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z326 71),Z3647,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z4979,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1724,(R Z5745 u102 102),Z1724,Z1724⟩,⟨(R (R Z2743 u54 54) u61 61),Z7278,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u106 Z486 106),Z3862,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u71 Z1165 71),(R Z5260 u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z1919 u102 102),(R Z6721 u28 28),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7692 u28 28),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u46 Z665 46),(R Z4425 u102 102),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1355,Z5439,Z1355,Z1355⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6864,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨⟨Z163,Z3500,Z163,Z163⟩,⟨Z869,Z4782,Z869,Z869⟩,⟨(R u93 Z1591 93),(R Z5661 u102 102),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u116 Z2599 116),(R Z7118 u28 28),(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨(R u7 Z342 7),Z3692,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1049 u29 29),(R (R (R Z5005 u48 48) u102 102) u112 112),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1782,(R Z5810 u107 107),Z1782,Z1782⟩,⟨(R Z2771 u125 125),Z7427,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R Z543 u107 107),(R Z3939 u107 107),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R Z1205 u20 20),Z5301,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z1977,Z6750,Z1977,Z1977⟩,⟨(R u57 Z2939 57),(R Z7748 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z705,(R (R Z4488 u48 48) u112 112),Z705,Z705⟩,⟨Z1389,(R Z5475 u107 107),Z1389,Z1389⟩,⟨Z2295,Z6895,Z2295,Z2295⟩,(R u126 Z3292 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38021 ok38021)
