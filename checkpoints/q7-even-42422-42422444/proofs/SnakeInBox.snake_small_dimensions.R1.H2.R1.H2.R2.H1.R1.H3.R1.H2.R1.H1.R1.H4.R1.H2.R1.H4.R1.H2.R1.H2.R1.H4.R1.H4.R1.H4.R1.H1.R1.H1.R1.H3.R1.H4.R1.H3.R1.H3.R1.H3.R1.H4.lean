import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1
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
private def s36182 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3539301) (lf 6272631657866327261206) (lf 155653)) (node (lf 15100813465) (lf 1035953267949748324) (lf 15100813465) (lf 15100813465)) (node (lf 5033730115) (lf 8855446060660679245876) (lf 5033730115) (lf 5033730115)) (node (lf 131407143526567) (lf 1130512368053829652) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 9740205143287027277830) (lf 819740903416971292) (lf 828759099599880230) (lf 9740205143287027277830)) (node (lf 1400875) (lf 1035911484024504344) (lf 1400875) (lf 1400875)) (node (lf 13490512009) (lf 1053942376819408950) (lf 13490512009) (lf 13490512009)) (node (lf 1080995317645164718) (lf 138001058758704) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1812127763) (lf 1035926879402246196) (lf 1812127763) (lf 1812127763)) (node (lf 8781505959783715651750) (lf 8486403079600620503068) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5839151171) (lf 9150593976835685220424) (lf 5839151171) (lf 5839151171)) (node (lf 1720444884026638398) (lf 7453205256490795139080) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 12416393365) (lf 1026930675263766600) (lf 12416393365) (lf 12416393365)) (node (lf 9076653869361651925158) (lf 8855401020266358947884) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956382669815962) (lf 9150639026026098540640) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260711) (lf 7010501415318493364236) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1138823) (lf 3375481) (lf 8191210135125922136086) (lf 1138823)) (node (lf 8338730055520019054755) (lf 1117019160754192486) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 11953940559313576148996) (lf 1116991672091082804) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7584129097) (lf 1130534358420930582) (lf 7584129097) (lf 7584129097))) (node (node (lf 24740152582149) (lf 1053928084040663068) (lf 882806693443436586) (lf 24740152582149)) (node (lf 1053937981793255562) (lf 8412697165899917639704) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 15772246211) (lf 1035945568885194810) (lf 15772246211) (lf 15772246211)) (node (lf 2056439) (lf 1130534361105285182) (lf 2056439) (lf 2056439))) (node (node (lf 10268876947) (lf 900819985864507403) (lf 10268876947) (lf 10268876947)) (node (lf 16174686381) (lf 8634085118581622439964) (lf 16174686381) (lf 16174686381)) (node (lf 47834326425623) (lf 1117002667207360584) (lf 47834326425623) (lf 47834326425623)) (node (lf 3318163) (lf 7453250292487068925960) (lf 3318163) (lf 3318163))) (node (node (lf 119857237680266) (lf 1035945571099918422) (lf 119857237680266) (lf 119857237680266)) (node (lf 16711622837) (lf 9150620983040286703660) (lf 16711622837) (lf 16711622837)) (node (lf 123710025195727) (lf 9150639029324633423974) (lf 123710025195727) (lf 123710025195727)) (node (lf 3309873) (lf 1071957875780075532) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1409392645) (lf 3539327) (lf 828755800259641370) (lf 1409392645)) (node (lf 125905692565637) (lf 131949851967499) (lf 125905692565637) (lf 125905692565637)) (node (lf 1630279) (lf 8633977046484216512566) (lf 1630279) (lf 1630279)) (node (lf 9224444023324234301610) (lf 1130500274231050272) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 647215) (lf 900814488306286603) (lf 999906881764573252) (lf 647215)) (node (lf 103915460059277) (lf 9150638986443679940632) (lf 103915460059277) (lf 103915460059277)) (node (lf 6375989323) (lf 1080989262411497530) (lf 6375989323) (lf 6375989323)) (node (lf 8523800679) (lf 5534689829625983565832) (lf 8523800679) (lf 8523800679))) (node (node (lf 47832447000599) (lf 1116992772475125814) (lf 47832447000599) (lf 47832447000599)) (node (lf 12148170899) (lf 1116978477951549468) (lf 12148170899) (lf 12148170899)) (node (lf 1843415) (lf 1035945570495938646) (lf 1843415) (lf 1843415)) (node (lf 3260685) (lf 8191237149027105013768) (lf 3260685) (lf 3260685))) (node (node (lf 88521223348365) (lf 1026940571136852058) (lf 88521223348365) (lf 88521223348365)) (node (lf 12684992669) (lf 8855256909476329340980) (lf 12684992669) (lf 12684992669)) (node (lf 1859683) (lf 1130500272620437512) (lf 1859683) (lf 1859683)) (node (lf 3506491) (lf 7305604288900155785236) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7231862348606289805445) (lf 1026904286984699928) (lf 7305793446681575456800) (lf 7231862348606289805445)) (node (lf 11879637157) (lf 7896017195049270280216) (lf 11879637157) (lf 11879637157)) (node (lf 7896134315035445444742) (lf 981884782781349942) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 69826572574823) (lf 1130500274633703462) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 2214731785) (lf 1116987274916986924) (lf 2214731785) (lf 2214731785)) (node (lf 3154468903) (lf 8043600157037493141532) (lf 3154468903) (lf 3154468903)) (node (lf 1843407) (lf 8486466154184659615816) (lf 1843407) (lf 1843407)) (node (lf 17249018041) (lf 7305586267904576503816) (lf 17249018041) (lf 17249018041))) (node (node (lf 18143619768329) (lf 128649974464519) (lf 18143619768329) (lf 18143619768329)) (node (lf 846777897163456660) (lf 900814488306401324) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 16711950489) (lf 9150621008329054142554) (lf 16711950489) (lf 16711950489)) (node (lf 3293463) (lf 6272568601973985820684) (lf 3293463) (lf 3293463))) (node (node (lf 4228112407) (lf 1026943867054456843) (lf 4228112407) (lf 4228112407)) (node (lf 17248542881) (lf 9150485879449511854132) (lf 17248542881) (lf 17248542881)) (node (lf 1876069) (lf 138001058463756) (lf 1876069) (lf 1876069)) (node (lf 3162443) (lf 891813891221798932) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 548871) (lf 3441003) (lf 8191102048734865047574) (lf 548871)) (node (lf 2617548835) (lf 1080989264223535204) (lf 2617548835) (lf 2617548835)) (node (lf 13624713411) (lf 8634103146174271488052) (lf 13624713411) (lf 13624713411)) (node (lf 1108016365720846502) (lf 1130488178931875862) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 13490135177) (lf 900805696709787676) (lf 909828290939273254) (lf 13490135177)) (node (lf 58827831877675) (lf 83571339903000) (lf 58827831877675) (lf 58827831877675)) (node (lf 1646729) (lf 963880277192015930) (lf 1646729) (lf 1646729)) (node (lf 16175194349) (lf 1130514568956166192) (lf 16175194349) (lf 16175194349))) (node (node (lf 14161191059) (lf 1053941278180196404) (lf 14161191059) (lf 14161191059)) (node (lf 11216124826914795126800) (lf 8043744272225569259548) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1728659) (lf 8855464086054305038408) (lf 1728659) (lf 1728659)) (node (lf 2105593) (lf 7305649318299359805448) (lf 2105593) (lf 2105593))) (node (node (lf 6789122479188201341064) (lf 1035937874786959432) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9076653868811560468630) (lf 8486484153190006341676) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 1117015861346893920) (lf 1826911) (lf 1826911)) (node (lf 3244331) (lf 7453232280287582666764) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1204363) (lf 3473785) (lf 6051252716781923729434) (lf 1204363)) (node (lf 11611185315) (lf 1080992560946429959) (lf 11611185315) (lf 11611185315)) (node (lf 1614019) (lf 1008906378532044854) (lf 1614019) (lf 1614019)) (node (lf 1925227) (lf 1130496975293464602) (lf 1925227) (lf 1925227))) (node (node (lf 9887652997285959254020) (lf 1116978478555529244) (lf 1071957877793341482) (lf 9887652997285959254020)) (node (lf 24741897609229) (lf 981868290106933272) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663173) (lf 1035947767908483130) (lf 1663173) (lf 1663173)) (node (lf 2056419) (lf 1130514570432561222) (lf 2056419) (lf 2056419))) (node (node (lf 86321931657349) (lf 1008906381418037302) (lf 86321931657349) (lf 86321931657349)) (node (lf 16174686353) (lf 8634103132980131954716) (lf 16174686353) (lf 16174686353)) (node (lf 12618104422856248672278) (lf 9150566962934502342742) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3514795) (lf 7231916385199915925512) (lf 3514795) (lf 3514795))) (node (node (lf 18143888236565) (lf 1080981565829988363) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638576115755) (lf 1053936879261270060) (lf 34638576115755) (lf 34638576115755)) (node (lf 123160269373646) (lf 1117019159881777254) (lf 123160269373646) (lf 123160269373646)) (node (lf 3473717) (lf 5682272796012252938260) (lf 3473717) (lf 3473717)))) (node (node (node (lf 4630683653) (lf 774702708119928856) (lf 891813891624452122) (lf 4630683653)) (node (lf 30239724199971) (lf 6641530511643681980440) (lf 30239724199971) (lf 30239724199971)) (node (lf 56630687948871) (lf 8265105215404137693238) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906726117) (lf 1130514567882424352) (lf 15906726117) (lf 15906726117))) (node (node (lf 1433745) (lf 981879286095626284) (lf 1071978769453793374) (lf 1433745)) (node (lf 103915460010125) (lf 1116976278928293912) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449862223) (lf 1080990361923141690) (lf 7449862223) (lf 7449862223)) (node (lf 7986798647) (lf 7231790284410349322248) (lf 7986798647) (lf 7986798647))) (node (node (lf 84023517546408279781031942) (lf 109960491499578) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1482805) (lf 8264952087519248678956) (lf 1482805) (lf 1482805)) (node (lf 16711950551) (lf 1117010363788755030) (lf 16711950551) (lf 16711950551)) (node (lf 3211535) (lf 8781541966586139164680) (lf 3211535) (lf 3211535))) (node (node (lf 720662262378037388) (lf 1053962168632688730) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 69823216705591) (lf 981883680853540916) (lf 69823216705591) (lf 69823216705591)) (node (lf 7181459523) (lf 1130512367248523272) (lf 7181459523) (lf 7181459523)) (node (lf 3547567) (lf 828750302298767380) (lf 3547567) (lf 3547567)))) (node (node (node (lf 319495) (lf 1080947482513244184) (lf 828753601907441700) (lf 319495)) (node (lf 11879637129) (lf 8855247886883911794712) (lf 11879637129) (lf 11879637129)) (node (lf 8486466157489704943750) (lf 8855446061760190873654) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 110620845065368920025317422) (lf 1130512369261789222) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10805715085) (lf 819754097556504628) (lf 10805715085) (lf 10805715085)) (node (lf 7449468967) (lf 8855256896282189807644) (lf 7449468967) (lf 7449468967)) (node (lf 1843401) (lf 963880279876485192) (lf 1843401) (lf 1843401)) (node (lf 2105595) (lf 6272586614173472079880) (lf 2105595) (lf 2105595))) (node (node (lf 1261025489527685128) (lf 131948912001035) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 11437512784544503578662) (lf 1053936877918699564) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6376087627) (lf 1053962168028708954) (lf 6376087627) (lf 6376087627)) (node (lf 3490073) (lf 8191029985643268849676) (lf 3490073) (lf 3490073))) (node (node (lf 18144022470681) (lf 1053965465221333003) (lf 18144022470681) (lf 18144022470681)) (node (lf 12416589985) (lf 8855401024664405458996) (lf 12416589985) (lf 12416589985)) (node (lf 125909316706469) (lf 1130514566540247052) (lf 125909316706469) (lf 125909316706469)) (node (lf 3293515) (lf 8781541973183208931348) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 548883) (lf 3285391) (lf 8191120063133374562326) (lf 548883)) (node (lf 11476967587) (lf 125352782102539) (lf 11476967587) (lf 11476967587)) (node (lf 14161600707) (lf 8634112153373526245428) (lf 14161600707) (lf 14161600707)) (node (lf 9076870067985174806694) (lf 1130496975025029142) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 221195) (lf 1008892087766876188) (lf 7453376409769309945894) (lf 221195)) (node (lf 90068884478223274941366282) (lf 8633977029991542095896) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12175256455500754599946) (lf 1035937872303685690) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 17248952497) (lf 138001998348358) (lf 17248952497) (lf 17248952497))) (node (node (lf 12013756563) (lf 1116991672695062580) (lf 12013756563) (lf 12013756563)) (node (lf 132503030849709) (lf 9150548916650155622428) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698569923) (lf 8855473093253559795784) (lf 14698569923) (lf 14698569923)) (node (lf 3162371) (lf 7305658325498614562824) (lf 3162371) (lf 3162371))) (node (node (lf 50031738740763) (lf 109960223506504) (lf 50031738740763) (lf 50031738740763)) (node (lf 1515703) (lf 8486511174787770613804) (lf 1515703) (lf 1515703)) (node (lf 69825498701911) (lf 1035953267077333092) (lf 69825498701911) (lf 69825498701911)) (node (lf 3391789) (lf 7305676342096147333132) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597587) (lf 3219847) (lf 6272631660065350516762) (lf 1597587)) (node (lf 125906229436579) (lf 1117021358502264843) (lf 125906229436579) (lf 125906229436579)) (node (lf 15369576645) (lf 1080963973643714614) (lf 15369576645) (lf 15369576645)) (node (lf 1630363545428901930) (lf 1130511268944838682) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 95118293049477) (lf 810742494416699403) (lf 8781559999676346351658) (lf 95118293049477)) (node (lf 1351106279510458380) (lf 9150593950447406153752) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 13624713357) (lf 1026943867054456890) (lf 13624713357) (lf 13624713357)) (node (lf 1859763) (lf 1130534361910591562) (lf 1859763) (lf 1859763))) (node (node (lf 12147957909) (lf 1035927979182309430) (lf 12147957909) (lf 12147957909)) (node (lf 3959857203) (lf 8634112140179386712092) (lf 3959857203) (lf 3959857203)) (node (lf 14967038151) (lf 8855446079352376918102) (lf 14967038151) (lf 14967038151)) (node (lf 3211529) (lf 909828288926007304) (lf 3211529) (lf 3211529))) (node (node (lf 1946378253) (lf 117656804900950) (lf 1946378253) (lf 1946378253)) (node (lf 1414164371814563866) (lf 819754092120686644) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6510338081) (lf 1130480481410842632) (lf 6510338081) (lf 6510338081)) (node (lf 3408183) (lf 828744804740546580) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11074084997) (lf 819738704393715736) (lf 7453376403172240179226) (lf 11074084997)) (node (lf 88859811120685952352403462) (lf 8633778871607937433624) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821735768159698950) (lf 8855401025763917086774) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1974509) (lf 1130496975964553252) (lf 1974509) (lf 1974509))) (node (node (lf 1433735) (lf 1035922479140667403) (lf 8781560015069509140550) (lf 1433735)) (node (lf 8707709976289488486540) (lf 8043591149838238384156) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1958095) (lf 1117021358502264890) (lf 1958095) (lf 1958095)) (node (lf 16712130743) (lf 5682272789415183171592) (lf 16712130743) (lf 16712130743))) (node (node (lf 819738705199775878) (lf 119856096297018) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1387137825643986964) (lf 7896026213243641315372) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1843401) (lf 9150593986731289870426) (lf 1843401) (lf 1843401)) (node (lf 3326223) (lf 6051198665889813790732) (lf 3326223) (lf 3326223))) (node (node (lf 846764701413179532) (lf 1117012562409111559) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12819284142) (lf 1116991671687921716) (lf 12819284142) (lf 12819284142)) (node (lf 15369789635) (lf 1130484879725854732) (lf 15369789635) (lf 15369789635)) (node (lf 3162439) (lf 8191075026037589147668) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1368199) (lf 83571944439832) (lf 7305676355290286866468) (lf 1368199)) (node (lf 12416491657) (lf 7379517368183718068248) (lf 12416491657) (lf 12416491657)) (node (lf 4899528713) (lf 9150611981338590085174) (lf 4899528713) (lf 4899528713)) (node (lf 132507192058063) (lf 1130500274902138922) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 11879456905) (lf 900818886352863243) (lf 11879456905) (lf 11879456905)) (node (lf 12819243183) (lf 1008892084880883740) (lf 12819243183) (lf 12819243183)) (node (lf 1843345) (lf 8634058121173113978952) (lf 1843345) (lf 1843345)) (node (lf 2105533) (lf 8191047997842755108872) (lf 2105533) (lf 2105533))) (node (node (lf 88520954929289) (lf 136348770959418) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015777091735) (lf 8265042159511796252716) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232909905947) (lf 8486529217773582450784) (lf 52232909905947) (lf 52232909905947)) (node (lf 3178785) (lf 6493947545257412608012) (lf 3178785) (lf 3178785))) (node (node (lf 10625473221738958618640) (lf 1117015861950873696) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 855787295642878112) (lf 8412697181293080428596) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 1062975421309026468) (lf 1130488178797658132) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3490139) (lf 828747003898052630) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1138821) (lf 3391859) (lf 891813891356016662) (lf 1138821)) (node (lf 12013854883) (lf 1080990361923141643) (lf 12013854883) (lf 12013854883)) (node (lf 8338874188302428700867) (lf 9150639001836842729524) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8121098343) (lf 1130511268676403222) (lf 8121098343) (lf 8121098343))) (node (node (lf 1269899) (lf 1035913685262712860) (lf 7010555475006696325162) (lf 1269899)) (node (lf 783720904639398026) (lf 8412679151501408124952) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13893198019) (lf 109959619084346) (lf 13893198019) (lf 13893198019)) (node (lf 811091) (lf 1130511271360757822) (lf 811091) (lf 811091))) (node (node (lf 29138736029715) (lf 98964502642699) (lf 29138736029715) (lf 29138736029715)) (node (lf 1450157) (lf 8634058096983858167836) (lf 1450157) (lf 1450157)) (node (lf 1613973) (lf 9150639012831959007304) (lf 1613973) (lf 1613973)) (node (lf 3227907) (lf 6494019600652427411464) (lf 3227907) (lf 3227907))) (node (node (lf 85232590957989897477251082) (lf 1008923970718318603) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 16711622839) (lf 8855464070661142249516) (lf 16711622839) (lf 16711622839)) (node (lf 69825364418639) (lf 9150666049822886068324) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178801) (lf 7010555458514021908492) (lf 3178801) (lf 3178801)))) (node (node (node (lf 872488965) (lf 3408255) (lf 6272640667264605274138) (lf 872488965)) (node (lf 12148056197) (lf 128652189614186) (lf 12148056197) (lf 12148056197)) (node (lf 1876165) (lf 8043681236124437119030) (lf 1876165) (lf 1876165)) (node (lf 131407411962027) (lf 1130534358689366042) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 6346382602072256233604) (lf 94561892663303) (lf 891817192172601406) (lf 6346382602072256233604)) (node (lf 103915728511147) (lf 8855473066865280729112) (lf 103915728511147) (lf 103915728511147)) (node (lf 15906414733) (lf 1117015860944044090) (lf 15906414733) (lf 15906414733)) (node (lf 8523817079) (lf 5903588682303826657288) (lf 8523817079) (lf 8523817079))) (node (node (lf 12147925125) (lf 1080963975187660854) (lf 12147925125) (lf 12147925125)) (node (lf 3959840803) (lf 9150638988642703196188) (lf 3959840803) (lf 3959840803)) (node (lf 14430036119) (lf 1026938371241181270) (lf 14430036119) (lf 14430036119)) (node (lf 3326217) (lf 7453340364479616499720) (lf 3326217) (lf 3326217))) (node (node (lf 103914654638235) (lf 1008926172627337306) (lf 103914654638235) (lf 103914654638235)) (node (lf 1548461) (lf 8264961099116549947444) (lf 1548461) (lf 1548461)) (node (lf 15101321377) (lf 1130491476527284232) (lf 15101321377) (lf 15101321377)) (node (lf 3359035) (lf 5903651739295679725588) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221601413) (lf 963853892201398296) (lf 882806692772347936) (lf 13221601413)) (node (lf 15503581351) (lf 7379472332187444281368) (lf 15503581351) (lf 15503581351)) (node (lf 127008023060679) (lf 8486484158687564480566) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941677) (lf 1130514568150859812) (lf 1941677) (lf 1941677))) (node (node (lf 1187857) (lf 1080958476085461003) (lf 1187857) (lf 1187857)) (node (lf 3288719403) (lf 8633886960198017777692) (lf 3288719403) (lf 3288719403)) (node (lf 14966972615) (lf 136347898544186) (lf 14966972615) (lf 14966972615)) (node (lf 1117028512710705334) (lf 6272568599774962565128) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 963870385950048390) (lf 125353654517818) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 101716973625493) (lf 8633895976193365557292) (lf 101716973625493) (lf 101716973625493)) (node (lf 1646745) (lf 9150612001129799385178) (lf 1646745) (lf 1646745)) (node (lf 3162391) (lf 7305577262904345001996) (lf 3162391) (lf 3162391))) (node (node (lf 6375612447) (lf 119855828156506) (lf 6375612447) (lf 6375612447)) (node (lf 12819308721) (lf 8412616116499787612212) (lf 12819308721) (lf 12819308721)) (node (lf 15504007331) (lf 1130493675819008012) (lf 15504007331) (lf 15504007331)) (node (lf 3293511) (lf 8191102047635353419796) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9739988966106397196292) (lf 810733703893778460) (lf 7010555471708161441828) (lf 9739988966106397196292)) (node (lf 96768164659336) (lf 963853888912834584) (lf 96768164659336) (lf 96768164659336)) (node (lf 13490512069) (lf 9150620988537844842550) (lf 13490512069) (lf 13490512069)) (node (lf 1080995317913796814) (lf 1130512369530224682) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1450129) (lf 981883684142137396) (lf 1450129) (lf 1450129)) (node (lf 16040452267) (lf 7896107269240841109532) (lf 16040452267) (lf 16040452267)) (node (lf 16175079569) (lf 8412724213885960978504) (lf 16175079569) (lf 16175079569)) (node (lf 69826438225983) (lf 828750301493461000) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 88520954912905) (lf 963880280748900424) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015642742935) (lf 900814491930394668) (lf 105015642742935) (lf 105015642742935)) (node (lf 1126021967331868874) (lf 1026943868799320160) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3227941) (lf 7305631306099873546252) (lf 3227941) (lf 3227941))) (node (node (lf 10625756950164750401552) (lf 123153758814219) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1153025970560958624) (lf 9150566944242804670516) (lf 1153025970560958624) (lf 1153025970560958624)) (node (lf 7449927719) (lf 1130496974890811412) (lf 7449927719) (lf 7449927719)) (node (lf 3490145) (lf 828750302432985110) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 286725) (lf 3228009) (lf 828752501456273430) (lf 286725)) (node (lf 15100813457) (lf 1053967664244621323) (lf 15100813457) (lf 15100813457)) (node (lf 5033746499) (lf 9150593965840568942644) (lf 5033746499) (lf 5033746499)) (node (lf 135805726941351) (lf 1130514567077117972) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 10268778629) (lf 85765799510027) (lf 855785095410728998) (lf 10268778629)) (node (lf 32438747504683) (lf 1053925882802421784) (lf 32438747504683) (lf 32438747504683)) (node (lf 1646789) (lf 9150666024534118629430) (lf 1646789) (lf 1646789)) (node (lf 1076488969238724782) (lf 1130507971886301232) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10134659219) (lf 1035926877187244043) (lf 10134659219) (lf 10134659219)) (node (lf 1450033) (lf 8855337961075482624028) (lf 1450033) (lf 1450033)) (node (lf 1761491) (lf 1008916276150272072) (lf 1761491) (lf 1761491)) (node (lf 14093884494345342271550) (lf 8191075019440519381000) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 101715631349897) (lf 1026930675532202056) (lf 101715631349897) (lf 101715631349897)) (node (lf 9076653869361651925142) (lf 9150548925446248644652) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 794715) (lf 1053965466563592288) (lf 794715) (lf 794715)) (node (lf 3309863) (lf 6272640659568023879692) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1204359) (lf 3408249) (lf 7305793441184017317910) (lf 1204359)) (node (lf 1351717) (lf 126452897923174) (lf 1351717) (lf 1351717)) (node (lf 13490495683) (lf 900819985864540214) (lf 13490495683) (lf 13490495683)) (node (lf 8121000009) (lf 1130491477735243802) (lf 8121000009) (lf 8121000009))) (node (node (lf 80999653353768227677749252) (lf 1080949681536499740) (lf 891813892698193962) (lf 80999653353768227677749252)) (node (lf 1417261) (lf 8486484142194890063896) (lf 1417261) (lf 1417261)) (node (lf 15772377291) (lf 1117010363385823290) (lf 15772377291) (lf 15772377291)) (node (lf 2023651) (lf 1130514570298343492) (lf 2023651) (lf 2023651))) (node (node (lf 99516339626131) (lf 963870384875814966) (lf 99516339626131) (lf 99516339626131)) (node (lf 132503030833297) (lf 8855446047466539712540) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232641372183) (lf 8265123247394833252438) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326211) (lf 8191120055436793167880) (lf 3326211) (lf 3326211))) (node (node (lf 981870491076804746) (lf 1035945568885194763) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1515673) (lf 1035922480751755308) (lf 1515673) (lf 1515673)) (node (lf 122610245099727) (lf 1053968765098475622) (lf 122610245099727) (lf 122610245099727)) (node (lf 3375413) (lf 7305793435686459179020) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2483134469) (lf 109960223064075) (lf 7010528444612839030810) (lf 2483134469)) (node (lf 125906229436549) (lf 136348502573176) (lf 125906229436549) (lf 125906229436549)) (node (lf 47834058006599) (lf 8855337975369133785142) (lf 47834058006599) (lf 47834058006599)) (node (lf 9224435015574619766954) (lf 138001058627616) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 81605370723245044590002182) (lf 963864887586111532) (lf 1071964475802632260) (lf 81605370723245044590002182)) (node (lf 97318390243469) (lf 1053925884144992280) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731147) (lf 1117018059967332410) (lf 7449731147) (lf 7449731147)) (node (lf 8523800663) (lf 5682263782215928414216) (lf 8523800663) (lf 8523800663))) (node (node (lf 84022336846697872777953286) (lf 100064618856502) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12282388643) (lf 6715425585324827770924) (lf 12282388643) (lf 12282388643)) (node (lf 1761481) (lf 9150639020528540401750) (lf 1761481) (lf 1761481)) (node (lf 3293453) (lf 8781532959386884407304) (lf 3293453) (lf 3293453))) (node (node (lf 103914654638229) (lf 1035947770123173978) (lf 103914654638229) (lf 103914654638229)) (node (lf 1564735) (lf 9150404814656219037748) (lf 1564735) (lf 1564735)) (node (lf 6913040483) (lf 138001058430984) (lf 6913040483) (lf 6913040483)) (node (lf 3522875) (lf 6051252713483388846100) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1105927) (lf 1026904287253135384) (lf 8191246169420499304480) (lf 1105927)) (node (lf 12416508069) (lf 8264952076524132401176) (lf 12416508069) (lf 12416508069)) (node (lf 8486430125394151096454) (lf 8412724203990356328502) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 69826438324327) (lf 138001058676774) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 3288473609) (lf 94567329153068) (lf 3288473609) (lf 3288473609)) (node (lf 4228243499) (lf 8412535038512355262492) (lf 4228243499) (lf 4228243499)) (node (lf 1974479) (lf 8634040106774604464200) (lf 1974479) (lf 1974479)) (node (lf 140754200477880) (lf 7453160220494521352200) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 18143619751945) (lf 128651921014842) (lf 18143619751945) (lf 18143619751945)) (node (lf 1499191) (lf 963864884029112364) (lf 1499191) (lf 1499191)) (node (lf 16711753881) (lf 1035947769519194202) (lf 16711753881) (lf 16711753881)) (node (lf 3326231) (lf 6493929530858903093260) (lf 3326231) (lf 3326231))) (node (node (lf 6375596055) (lf 1026943869671735392) (lf 6375596055) (lf 6375596055)) (node (lf 12685090993) (lf 900818889976905780) (lf 12685090993) (lf 12685090993)) (node (lf 6778806309) (lf 1130507969470382092) (lf 6778806309) (lf 6778806309)) (node (lf 3195211) (lf 909828289731313684) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 286731) (lf 3457387) (lf 6494019608349008805910) (lf 286731)) (node (lf 2885984291) (lf 1117018060974129252) (lf 2885984291) (lf 2885984291)) (node (lf 14161584323) (lf 8855464075059188760628) (lf 14161584323) (lf 14161584323)) (node (lf 1071983720075411622) (lf 1130491477466808342) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 7379382255801213173892) (lf 963856091493089308) (lf 999900283486847014) (lf 7379382255801213173892)) (node (lf 32438747488291) (lf 8043681219631762702360) (lf 32438747488291) (lf 32438747488291)) (node (lf 1663051) (lf 981894675969933370) (lf 1663051) (lf 1663051)) (node (lf 17248952559) (lf 1130525564072607792) (lf 17248952559) (lf 17248952559))) (node (node (lf 10403111059) (lf 1080962875676033076) (lf 10403111059) (lf 10403111059)) (node (lf 1369155862660497424) (lf 8412679153700431380508) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 14698602707) (lf 9150611991234194735176) (lf 14698602707) (lf 14698602707)) (node (lf 17248952545) (lf 6272640657369000624136) (lf 17248952545) (lf 17248952545))) (node (node (lf 1269787) (lf 1080973871060746312) (lf 1269787) (lf 1269787)) (node (lf 12416639157) (lf 8634058105779951190060) (lf 12416639157) (lf 12416639157)) (node (lf 53332690034775) (lf 8634112179761805312100) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260715) (lf 6494019602851450667020) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1335435) (lf 3506553) (lf 6272613645666841002010) (lf 1335435)) (node (lf 12148056227) (lf 1080992560946429963) (lf 12148056227) (lf 12148056227)) (node (lf 15369543875) (lf 1026920777309962294) (lf 15369543875) (lf 15369543875)) (node (lf 61030076604459) (lf 1130500273828397082) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 95118293082253) (lf 1116978477548142603) (lf 7453340383171314171946) (lf 95118293082253)) (node (lf 26941055082509) (lf 8412724187497681911832) (lf 26941055082509) (lf 26941055082509)) (node (lf 1941707) (lf 1053962166686400570) (lf 1941707) (lf 1941707)) (node (lf 2056403) (lf 1130525565549002822) (lf 2056403) (lf 2056403))) (node (node (lf 99516339658901) (lf 1026920777309929483) (lf 99516339658901) (lf 99516339658901)) (node (lf 16174686353) (lf 8855464061865049227292) (lf 16174686353) (lf 16174686353)) (node (lf 12618104419007622332438) (lf 981902374967394390) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3547567) (lf 7305703361494888349704) (lf 3547567) (lf 3547567))) (node (node (lf 18143888236557) (lf 1117010364392734806) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638576050203) (lf 9150666019036560490540) (lf 34638576050203) (lf 34638576050203)) (node (lf 123160269340878) (lf 9150666053121420951658) (lf 123160269340878) (lf 123160269340878)) (node (lf 3506485) (lf 5903633724897170210836) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4630814725) (lf 810731504870522904) (lf 909828290133966874) (lf 4630814725)) (node (lf 10846928735012479320070) (lf 702645108646051864) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98530627489893313900199942) (lf 8412679167994082541622) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941739) (lf 1130525562998865952) (lf 1941739) (lf 1941739))) (node (node (lf 1695889) (lf 1008900880973791243) (lf 7453376426261984362564) (lf 1695889)) (node (lf 6936768500368374268044) (lf 8486276978811053899804) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1695947) (lf 1117019159478976570) (lf 1695947) (lf 1695947)) (node (lf 7986667575) (lf 7305577260705321746440) (lf 7986667575) (lf 7986667575))) (node (node (lf 100615582834835) (lf 117656804573242) (lf 100615582834835) (lf 100615582834835)) (node (lf 1387137825643986964) (lf 8486313016404165951532) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15101255833) (lf 8412724223781565628506) (lf 15101255833) (lf 15101255833)) (node (lf 3244303) (lf 8191264170624869285896) (lf 3244303) (lf 3244303))) (node (node (lf 846764701413228692) (lf 1053962166686400523) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 69823216672815) (lf 1008905279020417076) (lf 69823216672815) (lf 69823216672815)) (node (lf 7181459491) (lf 1130514566271811592) (lf 7181459491) (lf 7181459491)) (node (lf 3178821) (lf 7231844334202947633172) (lf 3178821) (lf 3178821)))) (node (node (node (lf 581639) (lf 1116976278524854279) (lf 6494019616045590200356) (lf 581639)) (node (lf 12416508041) (lf 9150395792063801491480) (lf 12416508041) (lf 12416508041)) (node (lf 1646665) (lf 9150593966940080570422) (lf 1646665) (lf 1646665)) (node (lf 110621361578709332299202606) (lf 1130514568285077542) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 11879456909) (lf 98959939239947) (lf 11879456909) (lf 11879456909)) (node (lf 7449600047) (lf 9150404801462079504412) (lf 7449600047) (lf 7449600047)) (node (lf 1974473) (lf 8265123239698251857992) (lf 1974473) (lf 1974473)) (node (lf 2056429) (lf 828747002958528520) (lf 2056429) (lf 2056429))) (node (node (lf 88520954929301) (lf 131950724382778) (lf 88520954929301) (lf 88520954929301)) (node (lf 11437512784544503578646) (lf 94566456180780) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6376087579) (lf 9150666044325327929434) (lf 6376087579) (lf 6376087579)) (node (lf 3195163) (lf 5903651734897633214476) (lf 3195163) (lf 3195163))) (node (node (lf 53328528793629) (lf 1080987064931844192) (lf 53328528793629) (lf 53328528793629)) (node (lf 17248493745) (lf 9150548929844295155764) (lf 17248493745) (lf 17248493745)) (node (lf 129757741859012) (lf 1130525561656688652) (lf 129757741859012) (lf 129757741859012)) (node (lf 3359063) (lf 5903651740395191353366) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 548899) (lf 3309935) (lf 828759098526138390) (lf 548899)) (node (lf 12013838499) (lf 1053968763756265483) (lf 12013838499) (lf 12013838499)) (node (lf 15235342531) (lf 8855473082258443518004) (lf 15235342531) (lf 15235342531)) (node (lf 7584145509) (lf 1130500273559961622) (lf 7584145509) (lf 7584145509))) (node (node (lf 352267) (lf 1026906486007955484) (lf 8191246172719034187814) (lf 352267)) (node (lf 90068884532267569981440010) (lf 8855337958876459368472) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12175328513094792527882) (lf 1053952271081603130) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1153054011731837104) (lf 138002266783818) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 14161240211) (lf 1116991671687872523) (lf 14161240211) (lf 14161240211)) (node (lf 1450159) (lf 8265123215508996046876) (lf 1450159) (lf 1450159)) (node (lf 14698569875) (lf 9150620998433449492552) (lf 14698569875) (lf 14698569875)) (node (lf 3187075) (lf 7453232278088559411208) (lf 3187075) (lf 3187075))) (node (node (lf 50031738707987) (lf 981902375571374166) (lf 50031738707987) (lf 50031738707987)) (node (lf 12416639129) (lf 8855446056262632734764) (lf 12416639129) (lf 12416639129)) (node (lf 69825498701903) (lf 8855491123045232099428) (lf 69825498701903) (lf 69825498701903)) (node (lf 3440941) (lf 7453250294686092181516) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597603) (lf 3416479) (lf 6493992588950267789338) (lf 1597603)) (node (lf 12148121765) (lf 1117021359777448042) (lf 12148121765) (lf 12148121765)) (node (lf 15369576645) (lf 1116992771199549494) (lf 15369576645) (lf 15369576645)) (node (lf 1630361895557480490) (lf 1130512368456482842) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 10537246853) (lf 810742500255236140) (lf 891813893100847152) (lf 10537246853)) (node (lf 1351104630041640972) (lf 8855464059666025971736) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1941701) (lf 1035951066443415610) (lf 1941701) (lf 1941701)) (node (lf 1728691) (lf 1130534363252768862) (lf 1728691) (lf 1728691))) (node (node (lf 99516339626117) (lf 1053942377423388726) (lf 99516339626117) (lf 99516339626117)) (node (lf 3959873587) (lf 8855473069064303984668) (lf 3959873587) (lf 3959873587)) (node (lf 16577716439) (lf 9150593984532266614870) (lf 16577716439) (lf 16577716439)) (node (lf 3227913) (lf 999900281473581064) (lf 3227913) (lf 3227913))) (node (node (lf 18143888187405) (lf 117657073336406) (lf 18143888187405) (lf 18143888187405)) (node (lf 1414162721943142426) (lf 7379517383576880857140) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 193520556818464) (lf 1130484879457419272) (lf 193520556818464) (lf 193520556818464)) (node (lf 3424567) (lf 7010438369321756573716) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221568645) (lf 83571943882776) (lf 8781541976481743814682) (lf 13221568645)) (node (lf 12282290339) (lf 8855139800492854706200) (lf 12282290339) (lf 12282290339)) (node (lf 113812943986883) (lf 963870384271835190) (lf 113812943986883) (lf 113812943986883)) (node (lf 16175177901) (lf 1130500274499485732) (lf 16175177901) (lf 16175177901))) (node (node (lf 1695879) (lf 1035922481624170540) (lf 8781650087062056714310) (lf 1695879)) (node (lf 8707709974640019669132) (lf 8264952078723155656732) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13893198023) (lf 128651317035066) (lf 13893198023) (lf 13893198023)) (node (lf 16577781975) (lf 5903633718300100444168) (lf 16577781975) (lf 16577781975))) (node (node (lf 963853893275631750) (lf 123154362794042) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 169328347742228) (lf 8043600165833586163756) (lf 169328347742228) (lf 169328347742228)) (node (lf 2040033) (lf 8486529214475047567450) (lf 2040033) (lf 2040033)) (node (lf 3178773) (lf 6272559594774731063308) (lf 3178773) (lf 3178773))) (node (node (lf 2214846491) (lf 1117012563415990362) (lf 2214846491) (lf 2214846491)) (node (lf 12819341497) (lf 7896107282434980642868) (lf 12819341497) (lf 12819341497)) (node (lf 15369789603) (lf 1130485979237498892) (lf 15369789603) (lf 15369789603)) (node (lf 3211591) (lf 6272631656766815633428) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1630343) (lf 83572212875288) (lf 7453250307880231714852) (lf 1630343)) (node (lf 12416589961) (lf 8412535036313332006936) (lf 12416589961) (lf 12416589961)) (node (lf 4899512329) (lf 1026920779055136822) (lf 4899512329) (lf 4899512329)) (node (lf 132507192058031) (lf 138001058709546) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1187977) (lf 900818890849321012) (lf 1187977) (lf 1187977)) (node (lf 16040468655) (lf 1026906483658801180) (lf 16040468655) (lf 16040468655)) (node (lf 1974417) (lf 8855419050058031251528) (lf 1974417) (lf 1974417)) (node (lf 1941693) (lf 6125039683181291503624) (lf 1941693) (lf 1941693))) (node (node (lf 101715631349911) (lf 9060728890) (lf 101715631349911) (lf 101715631349911)) (node (lf 101717107859607) (lf 8486403088396713525292) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232909840411) (lf 8634103170363527299168) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211553) (lf 828747003226963980) (lf 3211553) (lf 3211553))) (node (node (lf 87046200935750735069642768) (lf 1117015860944044043) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1153025970829459632) (lf 8486484157588052852788) (lf 1153025970829459632) (lf 1153025970829459632)) (node (lf 129757741613220) (lf 1130491477332590612) (lf 129757741613220) (lf 129757741613220)) (node (lf 3211615) (lf 7305604289999667413014) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 1204357) (lf 3424627) (lf 909828289865531414) (lf 1204357)) (node (lf 15235080355) (lf 1080990363735162982) (lf 15235080355) (lf 15235080355)) (node (lf 1613893) (lf 1053941277307781172) (lf 1613893) (lf 1613893)) (node (lf 7584145481) (lf 1130512368188047382) (lf 7584145481) (lf 7584145481))) (node (node (lf 1400971) (lf 1035913683047514123) (lf 7305703380186586021930) (lf 1400971)) (node (lf 8633859947400709554314) (lf 8855401009271242670104) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14698537163) (lf 981902372551442490) (lf 14698537163) (lf 14698537163)) (node (lf 811059) (lf 1130512370872401982) (lf 811059) (lf 811059))) (node (node (lf 29139004497941) (lf 100059450884103) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686289) (lf 8855419025868775440412) (lf 11879686289) (lf 11879686289)) (node (lf 14094467220) (lf 1053952272424058952) (lf 14094467220) (lf 14094467220)) (node (lf 3252619) (lf 828755799051681800) (lf 3252619) (lf 3252619))) (node (node (lf 85232590957989897410068490) (lf 1008923973604081750) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1515701) (lf 9150611975841031946284) (lf 1515701) (lf 1515701)) (node (lf 105784551419033653416149022) (lf 1080989263351119972) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211569) (lf 7305703363693911605260) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1409359877) (lf 3441023) (lf 828753601236353050) (lf 1409359877)) (node (lf 15369412773) (lf 1117024658043895920) (lf 15369412773) (lf 15369412773)) (node (lf 1613957) (lf 8265042165009354391606) (lf 1613957) (lf 1613957)) (node (lf 131407411765419) (lf 1130493677161185312) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 253969) (lf 94561892663307) (lf 999903583229689918) (lf 253969)) (node (lf 97318390292621) (lf 9150620972045170425880) (lf 97318390292621) (lf 97318390292621)) (node (lf 129755929673868) (lf 123153758814266) (lf 129755929673868) (lf 129755929673868)) (node (lf 8121147495) (lf 6272523563778688778248) (lf 8121147495) (lf 8121147495))) (node (node (lf 6641530511650192507012) (lf 1080963973643681803) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3959840787) (lf 1053928083168247836) (lf 3959840787) (lf 3959840787)) (node (lf 118211661586583) (lf 8634112172065223917654) (lf 118211661586583) (lf 118211661586583)) (node (lf 3178765) (lf 8191210127429340741640) (lf 3178765) (lf 3178765))) (node (node (lf 86322065875085) (lf 1026940568519524359) (lf 86322065875085) (lf 86322065875085)) (node (lf 1548445) (lf 8412535051706494795828) (lf 1548445) (lf 1548445)) (node (lf 2105569) (lf 1130493675550572552) (lf 2105569) (lf 2105569)) (node (lf 3391803) (lf 6051225691885624573972) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074183301) (lf 981868290710913048) (lf 891813892027105312) (lf 11074183301)) (node (lf 15503646887) (lf 8855211858086892765208) (lf 15503646887) (lf 15503646887)) (node (lf 127007486173379) (lf 8634058111277509328950) (lf 127007486173379) (lf 127007486173379)) (node (lf 1957999) (lf 1130525563267301412) (lf 1957999) (lf 1957999))) (node (node (lf 1140957193) (lf 1080958477897957420) (lf 1140957193) (lf 1140957193)) (node (lf 3288719399) (lf 8855247889082935050268) (lf 3288719399) (lf 3288719399)) (node (lf 16040714439) (lf 8043744296414825070664) (lf 16040714439) (lf 16040714439)) (node (lf 2039929) (lf 6493929528659879837704) (lf 2039929) (lf 2039929))) (node (node (lf 1253401) (lf 126452897726522) (lf 1253401) (lf 1253401)) (node (lf 846777897163571364) (lf 8855256905078282829868) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 2039961) (lf 1026940570264436826) (lf 2039961) (lf 2039961)) (node (lf 3211543) (lf 7453151215494289850380) (lf 3211543) (lf 3211543))) (node (node (lf 2080595991) (lf 119856096591962) (lf 2080595991) (lf 2080595991)) (node (lf 12819308705) (lf 8486403092794760036404) (lf 12819308705) (lf 12819308705)) (node (lf 15772442819) (lf 1130494775330652172) (lf 15772442819) (lf 15772442819)) (node (lf 3342663) (lf 6494019607249497178132) (lf 3342663) (lf 3342663)))) (node (node (node (lf 79791760533807327459983364) (lf 810733698323546123) (lf 6494019617145101828134) (lf 79791760533807327459983364)) (node (lf 101166211170440) (lf 981868287690752024) (lf 101166211170440) (lf 101166211170440)) (node (lf 110514274869385) (lf 1035927978309894198) (lf 110514274869385) (lf 110514274869385)) (node (lf 1080995317913796782) (lf 1130514568553513002) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1204243) (lf 1008905281906409524) (lf 1204243) (lf 1204243)) (node (lf 12819226791) (lf 8043681221830785957916) (lf 12819226791) (lf 12819226791)) (node (lf 1080987069697294480) (lf 8486511190180933402696) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 1720444884563640414) (lf 7010483398720960593928) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 101715631349909) (lf 981894679258415176) (lf 101715631349909) (lf 101715631349909)) (node (lf 135802505322663) (lf 8412679162496524402732) (lf 135802505322663) (lf 135802505322663)) (node (lf 1126021967331868826) (lf 8855473106447699329120) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3162407) (lf 7453205258689818394636) (lf 3162407) (lf 3162407))) (node (node (lf 10805813401) (lf 123154631475296) (lf 10805813401) (lf 10805813401)) (node (lf 1153024871049330848) (lf 8412724202890844700724) (lf 1153024871049330848) (lf 1153024871049330848)) (node (lf 6912794663) (lf 1130500273425743892) (lf 6912794663) (lf 6912794663)) (node (lf 3514795) (lf 7231844335302459260950) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 548869) (lf 3359083) (lf 828753600967917590) (lf 548869)) (node (lf 1008894837687255184) (lf 1080989263955099748) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 6644392003) (lf 1008905281033994292) (lf 6644392003) (lf 6644392003)) (node (lf 131407143297191) (lf 1130525562193559572) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 13490004101) (lf 85771235573788) (lf 882806693175001126) (lf 13490004101)) (node (lf 58827026571307) (lf 1080947480969297944) (lf 58827026571307) (lf 58827026571307)) (node (lf 13490495625) (lf 1080963974583681078) (lf 13490495625) (lf 13490495625)) (node (lf 1974385) (lf 1130511270421233712) (lf 1974385) (lf 1974385))) (node (node (lf 10403094675) (lf 1035926879670681652) (lf 10403094675) (lf 10403094675)) (node (lf 1369121227842879504) (lf 9150485866255372320796) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1794259) (lf 8486529204579442917448) (lf 1794259) (lf 1794259)) (node (lf 17249018097) (lf 6272631650169745866760) (lf 17249018097) (lf 17249018097))) (node (node (lf 10805780617) (lf 1035937874518523976) (lf 10805780617) (lf 10805780617)) (node (lf 9076626847213796245654) (lf 963864886713696300) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 745501) (lf 9150666047623862812768) (lf 745501) (lf 745501)) (node (lf 3162411) (lf 828753600296828940) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1335431) (lf 3424633) (lf 8191237156723686408214) (lf 1335431)) (node (lf 55528894341157) (lf 126452293746699) (lf 55528894341157) (lf 55528894341157)) (node (lf 13490495683) (lf 963870381587251254) (lf 13490495683) (lf 13490495683)) (node (lf 8121098313) (lf 1130493676758532122) (lf 8121098313) (lf 8121098313))) (node (node (lf 9887580933094851559428) (lf 1080949679992307723) (lf 909828291207708714) (lf 9887580933094851559428)) (node (lf 26941055131685) (lf 8855419023669752184856) (lf 26941055131685) (lf 26941055131685)) (node (lf 129206509461699) (lf 1008926169741606970) (lf 129206509461699) (lf 129206509461699)) (node (lf 2023635) (lf 1130525565414785092) (lf 2023635) (lf 2023635))) (node (node (lf 10537312403) (lf 981884783653765174) (lf 10537312403) (lf 10537312403)) (node (lf 1450129) (lf 9150593952646429409308) (lf 1450129) (lf 1450129)) (node (lf 65427317907479) (lf 8412697199984778100822) (lf 65427317907479) (lf 65427317907479)) (node (lf 3350935) (lf 8781415865796572561416) (lf 3350935) (lf 3350935))) (node (node (lf 119857170497674) (lf 1053959967663112203) (lf 119857170497674) (lf 119857170497674)) (node (lf 2039993) (lf 8855491092258906521644) (lf 2039993) (lf 2039993)) (node (lf 1008928926708973774) (lf 9150666050922397696102) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3391797) (lf 7453376395475658784780) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630618117) (lf 702645113813434392) (lf 7305676349792728727578) (lf 4630618117)) (node (lf 8412526040113556504708) (lf 136347898544139) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56630151028807) (lf 9150485880549023481910) (lf 56630151028807) (lf 56630151028807)) (node (lf 9224444022773874507946) (lf 1130507970812559392) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 1187979) (lf 981879282806915079) (lf 999907981276201030) (lf 1187979)) (node (lf 103915728511117) (lf 9150666008041444212760) (lf 103915728511117) (lf 103915728511117)) (node (lf 6375989319) (lf 125352782102586) (lf 6375989319) (lf 6375989319)) (node (lf 8523800631) (lf 6124985639985762959368) (lf 8523800631) (lf 8523800631))) (node (node (lf 84023517438318590189256710) (lf 109960223064122) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12282388627) (lf 7379508371979579588652) (lf 12282388627) (lf 12282388627)) (node (lf 2040023) (lf 9150666042126304673878) (lf 2040023) (lf 2040023)) (node (lf 3326221) (lf 7453376393276635529224) (lf 3326221) (lf 3326221))) (node (node (lf 103914654638221) (lf 1035947767908483083) (lf 103914654638221) (lf 103914654638221)) (node (lf 34638576148527) (lf 900818886352912436) (lf 34638576148527) (lf 34638576148527)) (node (lf 7181475939) (lf 1130507969201946632) (lf 7181475939) (lf 7181475939)) (node (lf 3211583) (lf 6272613642368306118676) (lf 3211583) (lf 3211583)))) (node (node (node (lf 73735) (lf 1035911486239457304) (lf 8781541979780278698016) (lf 73735)) (node (lf 11208532105) (lf 8412526029114077249560) (lf 11208532105) (lf 11208532105)) (node (lf 8486466154191170060422) (lf 8486511180285328752694) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 69826438324303) (lf 1130507971215212582) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3288604689) (lf 819754097288069172) (lf 3288604689) (lf 3288604689)) (node (lf 7449468971) (lf 8486322014807327686684) (lf 7449468971) (lf 7449468971)) (node (lf 15101190345) (lf 8855401035659521736776) (lf 15101190345) (lf 15101190345)) (node (lf 2056427) (lf 8191029983444245594120) (lf 2056427) (lf 2056427))) (node (node (lf 1261025489527685140) (lf 128649974464523) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 30239992635415) (lf 981879282807029804) (lf 30239992635415) (lf 30239992635415)) (node (lf 1117015867253129368) (lf 8855491117547673960538) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 3375385) (lf 828744804203675660) (lf 3375385) (lf 3375385))) (node (node (lf 6375858207) (lf 1035951068658057312) (lf 6375858207) (lf 6375858207)) (node (lf 12685090977) (lf 8412679166894570913844) (lf 12685090977) (lf 12685090977)) (node (lf 6778560549) (lf 1130511268005314572) (lf 6778560549) (lf 6778560549)) (node (lf 3244363) (lf 7305793440084505690132) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 548875) (lf 3539307) (lf 828755799991205910) (lf 548875)) (node (lf 2886000675) (lf 1117018059967332363) (lf 2886000675) (lf 2886000675)) (node (lf 15235326147) (lf 9150611980239078457396) (lf 15235326147) (lf 15235326147)) (node (lf 1108012517094375590) (lf 1130493676490096662) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1138699) (lf 981870486713761803) (lf 1071957877524906022) (lf 1138699)) (node (lf 58827831894059) (lf 8412616101106624823320) (lf 58827831894059) (lf 58827831894059)) (node (lf 58829979639883) (lf 1008916274136809530) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194289) (lf 1130534360165761072) (lf 16175194289) (lf 16175194289))) (node (node (lf 12013723795) (lf 1080962874132037643) (lf 12013723795) (lf 12013723795)) (node (lf 11879702701) (lf 8634040082585348653084) (lf 11879702701) (lf 11879702701)) (node (lf 14430134467) (lf 1026930674659786824) (lf 14430134467) (lf 14430134467)) (node (lf 2105585) (lf 828753600028393480) (lf 2105585) (lf 2105585))) (node (node (lf 32437539397651) (lf 1117002667811340360) (lf 32437539397651) (lf 32437539397651)) (node (lf 12416639157) (lf 8855419034664868462636) (lf 12416639157) (lf 12416639157)) (node (lf 69825498701915) (lf 8855473108646722584676) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309867) (lf 828755799320117260) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597579) (lf 3539321) (lf 6493974574551758274586) (lf 1597579)) (node (lf 15369281699) (lf 1080992562758418538) (lf 15369281699) (lf 15369281699)) (node (lf 15369543875) (lf 1035927976698921014) (lf 15369543875) (lf 15369543875)) (node (lf 1630363545429098570) (lf 138001058578458) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 10537279629) (lf 1116978478823964700) (lf 8781532978078582079530) (lf 10537279629)) (node (lf 11068262641749675245580) (lf 8634085116382599184408) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1663117) (lf 1117012562409111610) (lf 1663117) (lf 1663117)) (node (lf 2056371) (lf 1130534361642156102) (lf 2056371) (lf 2056371))) (node (node (lf 10537345173) (lf 1035927978913873974) (lf 10537345173) (lf 10537345173)) (node (lf 1466419) (lf 9150611967044938924060) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248573974) (lf 8412724221582542372950) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3383707) (lf 882806691161735176) (lf 3383707) (lf 3383707))) (node (node (lf 2214830107) (lf 1117010363385823243) (lf 2214830107) (lf 2214830107)) (node (lf 1414164371814629418) (lf 1080958477025542188) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122610177982670) (lf 1117021358905032810) (lf 122610177982670) (lf 122610177982670)) (node (lf 3522869) (lf 6051207677487115059220) (lf 3522869) (lf 3522869)))) (node (node (node (lf 9463472261) (lf 810731505138958360) (lf 999900282681540634) (lf 9463472261)) (node (lf 10847144907794593103878) (lf 7379400274593406222360) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217785703672605851654) (lf 8486466144289054965814) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906726061) (lf 1130534359092019232) (lf 15906726061) (lf 15906726061))) (node (node (lf 1433739) (lf 1008900883859898412) (lf 8191246189211708604484) (lf 1433739)) (node (lf 8707709976289488486564) (lf 9150359765465805717532) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1695943) (lf 126452293746746) (lf 1695943) (lf 1695943)) (node (lf 16712130791) (lf 7453151213295266594824) (lf 16712130791) (lf 16712130791))) (node (node (lf 118209782161559) (lf 119855827861562) (lf 118209782161559) (lf 118209782161559)) (node (lf 169328347856932) (lf 9150395803058917769260) (lf 169328347856932) (lf 169328347856932)) (node (lf 16711868617) (lf 8634085152666482901082) (lf 16711868617) (lf 16711868617)) (node (lf 3260687) (lf 5534689831825006821388) (lf 3260687) (lf 3260687))) (node (node (lf 846764701413228684) (lf 1053962168901124186) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 11732412989545260630046) (lf 1035926877187293236) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15504023779) (lf 1130525561388253192) (lf 15504023779) (lf 15504023779)) (node (lf 3195205) (lf 7305631310497920057364) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1122439) (lf 1116976279532273688) (lf 828755800930730020) (lf 1122439)) (node (lf 12416589989) (lf 810731504266543128) (lf 12416589989) (lf 12416589989)) (node (lf 4899528773) (lf 8634103147273783115830) (lf 4899528773) (lf 4899528773)) (node (lf 132507192090855) (lf 1130525563401519142) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1187981) (lf 98965375107124) (lf 1187981) (lf 1187981)) (node (lf 11879702699) (lf 900805692213379100) (lf 11879702699) (lf 11879702699)) (node (lf 1646737) (lf 8412697192288196706376) (lf 1646737) (lf 1646737)) (node (lf 2056381) (lf 7305604282303086018568) (lf 2056381) (lf 2056381))) (node (node (lf 84122774184073) (lf 136348502523962) (lf 84122774184073) (lf 84122774184073)) (node (lf 11437512780695877238806) (lf 7896107278036934131756) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6107586635) (lf 1080983765792981082) (lf 6107586635) (lf 6107586635)) (node (lf 3244315) (lf 6051225687487578062860) (lf 3244315) (lf 3244315))) (node (node (lf 18143888220177) (lf 1080987063388209163) (lf 18143888220177) (lf 18143888220177)) (node (lf 17248493729) (lf 963869284760207412) (lf 17248493729) (lf 17248493729)) (node (lf 129757741858980) (lf 1130534357749841932) (lf 129757741858980) (lf 129757741858980)) (node (lf 3490135) (lf 6051225692985136201750) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 855785094336987158) (lf 77978150488493595035746308)) (node (lf 15235063971) (lf 1053968765970890854) (lf 15235063971) (lf 15235063971)) (node (lf 14161633475) (lf 9150620987438333214772) (lf 14161633475) (lf 14161633475)) (node (lf 8121016421) (lf 138001058545686) (lf 8121016421) (lf 8121016421))) (node (node (lf 614411) (lf 1026906483658555403) (lf 8781559997477323096102) (lf 614411)) (node (lf 129204361732267) (lf 9150485864056349065240) (lf 129204361732267) (lf 129204361732267)) (node (lf 12175328519692063694858) (lf 1080973869248479290) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 974947) (lf 138003608961118) (lf 974947) (lf 974947))) (node (node (lf 7748434236364146507923) (lf 1116991672963498036) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16174686383) (lf 8412697168098940895260) (lf 16174686383) (lf 16174686383)) (node (lf 1728709) (lf 1035937873914544200) (lf 1728709) (lf 1728709)) (node (lf 3195139) (lf 8191102041038283653128) (lf 3195139) (lf 3195139))) (node (node (lf 85231410240267290920763402) (lf 981902375839809622) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16711622839) (lf 9150593961442522431532) (lf 16711622839) (lf 16711622839)) (node (lf 69825364451415) (lf 9150639028225121796196) (lf 69825364451415) (lf 69825364451415)) (node (lf 3457325) (lf 8781415867995595816972) (lf 3457325) (lf 3457325)))) (node (node (node (lf 7158066364012550996100) (lf 3359103) (lf 828752501724708890) (lf 7158066364012550996100)) (node (lf 11611185285) (lf 128651921178730) (lf 11611185285) (lf 11611185285)) (node (lf 13490495621) (lf 100064014319670) (lf 13490495621) (lf 13490495621)) (node (lf 13355938164155175485482) (lf 1130514567479771162) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 11610988677) (lf 819749693805658123) (lf 999900284157935664) (lf 11610988677)) (node (lf 1351106279510409228) (lf 9150611964845915668504) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1613965) (lf 1053965465221333050) (lf 1613965) (lf 1613965)) (node (lf 1126035161941164210) (lf 5534653800828964536328) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 10537312389) (lf 1053942375476805643) (lf 10537312389) (lf 10537312389)) (node (lf 3691405347) (lf 9150620974244193681436) (lf 3691405347) (lf 3691405347)) (node (lf 14967038103) (lf 8855464093750886432854) (lf 14967038103) (lf 14967038103)) (node (lf 3260681) (lf 1071957875511640072) (lf 3260681) (lf 3260681))) (node (node (lf 88521223397525) (lf 1008926172358901850) (lf 88521223397525) (lf 88521223397525)) (node (lf 11584834533905444192282) (lf 7896026217641687826484) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1843423) (lf 1130485978969063432) (lf 1843423) (lf 1843423)) (node (lf 3506487) (lf 7305586274501646270484) (lf 3506487) (lf 3506487)))) (node (node (node (lf 10000375941) (lf 83572212318232) (lf 828753601639006240) (lf 10000375941)) (node (lf 15503515811) (lf 9150287705672744402968) (lf 15503515811) (lf 15503515811)) (node (lf 127007083520195) (lf 8265123229802647207990) (lf 127007083520195) (lf 127007083520195)) (node (lf 1941733) (lf 138001058660388) (lf 1941733) (lf 1941733))) (node (node (lf 1695919) (lf 1053936877918584843) (lf 1695919) (lf 1695919)) (node (lf 8707709976289488437388) (lf 8412526031313100505116) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14966972619) (lf 1117024657037197370) (lf 14966972619) (lf 14966972619)) (node (lf 16577781943) (lf 6051207670890045292552) (lf 16577781943) (lf 16577781943))) (node (node (lf 7896026202252887867526) (lf 123154631229498) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 99517816152213) (lf 8412535047308448284716) (lf 99517816152213) (lf 99517816152213)) (node (lf 1843353) (lf 8634103167064992415834) (lf 1843353) (lf 1843353)) (node (lf 3195157) (lf 828743704692031500) (lf 3195157) (lf 3195157))) (node (node (lf 2214846487) (lf 1117012562409111563) (lf 2214846487) (lf 2214846487)) (node (lf 12819341489) (lf 8043681235024925491252) (lf 12819341489) (lf 12819341489)) (node (lf 15772475619) (lf 1130488178260787212) (lf 15772475619) (lf 15772475619)) (node (lf 3227975) (lf 6272640663966070390804) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1122313) (lf 774704900767711243) (lf 8781415881189735350308) (lf 1122313)) (node (lf 828759099600830600) (lf 9150404799263056248856) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1477220814650114056) (lf 8634112154473037873206) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 131407411994831) (lf 1130507971483648042) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 11879587985) (lf 963869285364187188) (lf 11879587985) (lf 11879587985)) (node (lf 11745452199) (lf 1053928081825677340) (lf 11745452199) (lf 11745452199)) (node (lf 15101141137) (lf 9150566955237920948296) (lf 15101141137) (lf 15101141137)) (node (lf 140754267504828) (lf 6272613635771236352008) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 10805780631) (lf 8456192011) (lf 10805780631) (lf 10805780631)) (node (lf 105015642841255) (lf 8855337969871575646252) (lf 105015642841255) (lf 105015642841255)) (node (lf 12765570287405265141786) (lf 8855464099248444571744) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3244321) (lf 7305604284502109274124) (lf 3244321) (lf 3244321))) (node (node (lf 10625756950164884652056) (lf 1117015862219309152) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1153025970829459616) (lf 8634058110177997701172) (lf 1153025970829459616) (lf 1153025970829459616)) (node (lf 1892455) (lf 1130493676355878932) (lf 1892455) (lf 1892455)) (node (lf 3277151) (lf 6272613643467817746454) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1335429) (lf 3506547) (lf 999900282413105174) (lf 1335429)) (node (lf 12013887651) (lf 1117019160485757030) (lf 12013887651) (lf 12013887651)) (node (lf 1459205866317692932) (lf 9150666023434607001652) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 8121016393) (lf 1130514567211335702) (lf 8121016393) (lf 8121016393))) (node (node (lf 1663115) (lf 1035913685531148316) (lf 7453277332776530870314) (lf 1663115)) (node (lf 1053937981860438154) (lf 9150548914451132366872) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 15772278987) (lf 1008923970718318650) (lf 15772278987) (lf 15772278987)) (node (lf 679987) (lf 1130514569895690302) (lf 679987) (lf 679987))) (node (node (lf 83417800140907063963435012) (lf 100064886734902) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16174686381) (lf 9150566931048665137180) (lf 16174686381) (lf 16174686381)) (node (lf 1761367) (lf 9150666034429723279432) (lf 1761367) (lf 1761367)) (node (lf 3260675) (lf 7010528434717234380808) (lf 3260675) (lf 3260675))) (node (node (lf 120407060603027) (lf 1026938371845161046) (lf 120407060603027) (lf 120407060603027)) (node (lf 12416622745) (lf 8634112148975479734316) (lf 12416622745) (lf 12416622745)) (node (lf 105785658223678075989245982) (lf 1117018060370149476) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3244337) (lf 891813890684928012) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2483101701) (lf 3473791) (lf 7305658335394219212826) (lf 2483101701)) (node (lf 15369281669) (lf 1117024657037197323) (lf 15369281669) (lf 15369281669)) (node (lf 15369543813) (lf 8412616117599299239990) (lf 15369543813) (lf 15369543813)) (node (lf 9224444023324234498250) (lf 1130494776672829472) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 647185) (lf 94567328596012) (lf 891820490707484740) (lf 647185)) (node (lf 103915460059301) (lf 1035911485635477528) (lf 103915460059301) (lf 103915460059301)) (node (lf 1695823) (lf 1035953265466703930) (lf 1695823) (lf 1695823)) (node (lf 8121147479) (lf 828739306377019400) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237015) (lf 1116992772206690358) (lf 1237015) (lf 1237015)) (node (lf 12282405043) (lf 9150666010240467468316) (lf 12282405043) (lf 12282405043)) (node (lf 122609976533143) (lf 8855473100950141190230) (lf 122609976533143) (lf 122609976533143)) (node (lf 3195149) (lf 8781505937789120135176) (lf 3195149) (lf 3195149))) (node (node (lf 103914386186389) (lf 1026940570868416602) (lf 103914386186389) (lf 103914386186389)) (node (lf 12685058221) (lf 8486322028001467220020) (lf 12685058221) (lf 12685058221)) (node (lf 1843361) (lf 1130494775062216712) (lf 1843361) (lf 1843361)) (node (lf 3440955) (lf 6272586620770541846548) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221666949) (lf 981868290979348504) (lf 999900283084193824) (lf 13221666949)) (node (lf 127005875298467) (lf 9150359763266782461976) (lf 127005875298467) (lf 127005875298467)) (node (lf 127008023044291) (lf 8855419040162426601526) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129856929895) (lf 1130534359360454692) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 2214731789) (lf 1116987274648551468) (lf 2214731789) (lf 2214731789)) (node (lf 4228259887) (lf 9150395794262824747036) (lf 4228259887) (lf 4228259887)) (node (lf 16040845519) (lf 8265105225299742343240) (lf 16040845519) (lf 16040845519)) (node (lf 25233924214) (lf 828744803935240200) (lf 25233924214) (lf 25233924214))) (node (node (lf 18143619768341) (lf 126450682773515) (lf 18143619768341) (lf 18143619768341)) (node (lf 846777897163571348) (lf 9150404810258172526636) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 16711950537) (lf 8634112174264247173210) (lf 16711950537) (lf 16711950537)) (node (lf 3227927) (lf 5682272791614206427148) (lf 3227927) (lf 3227927))) (node (node (lf 4228112411) (lf 1026943867054456839) (lf 4228112411) (lf 4228112411)) (node (lf 17248542905) (lf 8633977045384704884788) (lf 17248542905) (lf 17248542905)) (node (lf 15772442787) (lf 1130496974353940492) (lf 15772442787) (lf 15772442787)) (node (lf 3375433) (lf 7010528441314304147476) (lf 3375433) (lf 3375433)))) (node (node (node (lf 9740205138888510980100) (lf 810733704162213916) (lf 828755801064947750) (lf 9740205138888510980100)) (node (lf 101166882275464) (lf 1008889885857628184) (lf 101166882275464) (lf 101166882275464)) (node (lf 1646791) (lf 8855491097756464660534) (lf 1646791) (lf 1646791)) (node (lf 8855513644349823500462) (lf 1130525563669954602) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1543675923) (lf 1026919677798285323) (lf 1543675923) (lf 1543675923)) (node (lf 16040452263) (lf 8265042150715703230492) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 8634085142770878251080) (lf 1728595) (lf 1728595)) (node (lf 1720444884563640382) (lf 7231844327605877866504) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10805780629) (lf 1008916276754251848) (lf 10805780629) (lf 10805780629)) (node (lf 135802505322647) (lf 8486466138791496826924) (lf 135802505322647) (lf 135802505322647)) (node (lf 1126021967331803290) (lf 9150621011627589025888) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3211559) (lf 6272631652368769122316) (lf 3211559) (lf 3211559))) (node (node (lf 10805813393) (lf 1035953267681312868) (lf 10805813393) (lf 10805813393)) (node (lf 1597507) (lf 8486511179185817124916) (lf 1597507) (lf 1597507)) (node (lf 61029808365639) (lf 138001058529300) (lf 61029808365639) (lf 61029808365639)) (node (lf 3391845) (lf 7305631311597431685142) (lf 3391845) (lf 3391845)))))) (node (node (node (node (node (lf 286727) (lf 3391851) (lf 7305658333195195957270) (lf 286727)) (node (lf 1335331) (lf 1080989262411497483) (lf 1335331) (lf 1335331)) (node (lf 13356277955) (lf 8486529193584326639668) (lf 13356277955) (lf 13356277955)) (node (lf 1108016365720846534) (lf 1130534358286712852) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 13490069641) (lf 900805696441352220) (lf 891813892429758502) (lf 13490069641)) (node (lf 58826892337187) (lf 1116976278525132824) (lf 58826892337187) (lf 58826892337187)) (node (lf 13490495625) (lf 1116992771602710582) (lf 13490495625) (lf 13490495625)) (node (lf 7584210993) (lf 1130512369932877872) (lf 7584210993) (lf 7584210993))) (node (node (lf 12013707411) (lf 1053941277911760948) (lf 12013707411) (lf 12013707411)) (node (lf 11216124826914795126800) (lf 900805695837372444) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1728707) (lf 8634103157169387765832) (lf 1728707) (lf 1728707)) (node (lf 17249018081) (lf 828752500516749320) (lf 17249018081) (lf 17249018081))) (node (node (lf 12416458905) (lf 1035937872303685643) (lf 12416458905) (lf 12416458905)) (node (lf 9076653869361651826838) (lf 8412697176895033917484) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794653) (lf 1080987064327864416) (lf 794653) (lf 794653)) (node (lf 3195179) (lf 7305658327697637818380) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597575) (lf 3449251) (lf 8191246163922941165590) (lf 1597575)) (node (lf 10773348923200854310916) (lf 126453166358630) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125907571876035) (lf 981884780365168694) (lf 125907571876035) (lf 125907571876035)) (node (lf 1621361844068073572) (lf 1130494776270176282) (lf 1621361844068073572) (lf 1621361844068073572))) (node (node (lf 9887652990688889487364) (lf 1080949681804935196) (lf 999900283755282474) (lf 9887652990688889487364)) (node (lf 26941055131661) (lf 9150566928849641881624) (lf 26941055131661) (lf 26941055131661)) (node (lf 8634058124478159274122) (lf 1026940568519524410) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2023603) (lf 1130534361507938372) (lf 2023603) (lf 2023603))) (node (node (lf 12147925139) (lf 1008906381149601846) (lf 12147925139) (lf 12147925139)) (node (lf 1974449) (lf 8486529180390187106332) (lf 1974449) (lf 1974449)) (node (lf 12618104422856248672326) (lf 8634058128869695373398) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3449251) (lf 828759097586614280) (lf 3449251) (lf 3449251))) (node (node (lf 1286173) (lf 1080981567373705302) (lf 1286173) (lf 1286173)) (node (lf 16711622809) (lf 9150638997438796218412) (lf 16711622809) (lf 16711622809)) (node (lf 123160269373654) (lf 1080990362862747750) (lf 123160269373654) (lf 123160269373654)) (node (lf 3424565) (lf 8781541968785162420236) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483200005) (lf 702645114081869848) (lf 882806692369694746) (lf 2483200005)) (node (lf 1368103) (lf 136348771008632) (lf 1368103) (lf 1368103)) (node (lf 56630687899719) (lf 900819989488533558) (lf 56630687899719) (lf 56630687899719)) (node (lf 16175177963) (lf 1130512368859136032) (lf 16175177963) (lf 16175177963))) (node (node (lf 1187975) (lf 981879282806915083) (lf 1071965575314260038) (lf 1187975)) (node (lf 130304007577741) (lf 1080947481909264408) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731143) (lf 1053968763756265530) (lf 7449731143) (lf 7449731143)) (node (lf 7986798679) (lf 828743704423596040) (lf 7986798679) (lf 7986798679))) (node (node (lf 84023517546404981246148614) (lf 109955995090955) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 819754100241744018) (lf 7896017206044386557996) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1761433) (lf 1080981566769725526) (lf 1761433) (lf 1761433)) (node (lf 3162383) (lf 8191246156226359771144) (lf 3162383) (lf 3162383))) (node (node (lf 103914386137229) (lf 1035947770391609434) (lf 103914386137229) (lf 103914386137229)) (node (lf 34638576148511) (lf 963869282075623476) (lf 34638576148511) (lf 34638576148511)) (node (lf 7181492323) (lf 1130511267736879112) (lf 7181492323) (lf 7181492323)) (node (lf 3350935) (lf 6493974571253223391252) (lf 3350935) (lf 3350935)))) (node (node (node (lf 188423) (lf 1053925885017407512) (lf 6272640672762163413028) (lf 188423)) (node (lf 12416589991) (lf 8486313005409049673752) (lf 12416589991) (lf 12416589991)) (node (lf 8486466157489772093574) (lf 8634085132875273601078) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 69826438324271) (lf 1130511269750145062) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 9731940489) (lf 819754091852234763) (lf 9731940489) (lf 9731940489)) (node (lf 4228243495) (lf 8633895967397272535068) (lf 4228243495) (lf 4228243495)) (node (lf 16174932169) (lf 9150548940839411433544) (lf 16174932169) (lf 16174932169)) (node (lf 2056411) (lf 6125012661583527231496) (lf 2056411) (lf 2056411))) (node (node (lf 1261021641035644936) (lf 128652189450298) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 34638307581975) (lf 1035922479140782124) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794139) (lf 9150639022727563657306) (lf 1794139) (lf 1794139)) (node (lf 3408153) (lf 7305586270103599759372) (lf 3408153) (lf 3408153))) (node (node (lf 1318945) (lf 1035951066443415563) (lf 1318945) (lf 1318945)) (node (lf 12685025441) (lf 8486466143189543338036) (lf 12685025441) (lf 12685025441)) (node (lf 1603336999258325028) (lf 1130512367516958732) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3260747) (lf 8191246162823429537812) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 286739) (lf 3244399) (lf 7453250300183650320406) (lf 286739)) (node (lf 11208532131) (lf 1117018061242564708) (lf 11208532131) (lf 11208532131)) (node (lf 13624729795) (lf 1026919679543509044) (lf 13624729795) (lf 13624729795)) (node (lf 1108016365720617126) (lf 1130494776001740822) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 106507) (lf 981870490002604060) (lf 7305793449980110340134) (lf 106507)) (node (lf 90067113590792198824411146) (lf 8486403077401597247512) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 58829979607107) (lf 1026930672914726970) (lf 58829979607107) (lf 58829979607107)) (node (lf 16175177905) (lf 138001461477438) (lf 16175177905) (lf 16175177905))) (node (node (lf 14161207443) (lf 1080962875944468532) (lf 14161207443) (lf 14161207443)) (node (lf 11879702701) (lf 8855401011470265925660) (lf 11879702701) (lf 11879702701)) (node (lf 14430134419) (lf 8634112164368642523208) (lf 14430134419) (lf 14430134419)) (node (lf 2105569) (lf 7231871349203642138632) (lf 2105569) (lf 2105569))) (node (node (lf 50031738724379) (lf 1117002668079775816) (lf 50031738724379) (lf 50031738724379)) (node (lf 101717107974297) (lf 9150566939844758159404) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332690001999) (lf 9150621013826612281444) (lf 53332690001999) (lf 53332690001999)) (node (lf 3375405) (lf 7010528436916257636364) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1335443) (lf 3187075) (lf 7305631313796454940698) (lf 1335443)) (node (lf 125905692565667) (lf 1117021359509012586) (lf 125905692565667) (lf 125905692565667)) (node (lf 1646789) (lf 1053942375476838454) (lf 1646789) (lf 1646789)) (node (lf 1630363545429098538) (lf 1130507970409906202) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 11611021453) (lf 85771236130844) (lf 8781541985277836836906) (lf 11611021453)) (node (lf 1351106279510458404) (lf 8855446045267516456984) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 15906463941) (lf 119855223881786) (lf 15906463941) (lf 15906463941)) (node (lf 1859795) (lf 1130525565817438282) (lf 1859795) (lf 1859795))) (node (node (lf 10268876933) (lf 1035927976698888203) (lf 10268876933) (lf 10268876933)) (node (lf 3691421747) (lf 1026906485403975708) (lf 3691421747) (lf 3691421747)) (node (lf 14430134423) (lf 8634085150467459645526) (lf 14430134423) (lf 14430134423)) (node (lf 3178761) (lf 891813890416492552) (lf 3178761) (lf 3178761))) (node (node (lf 15944730714125) (lf 1117010364661170262) (lf 15944730714125) (lf 15944730714125)) (node (lf 1414164371814629402) (lf 1116987274044571692) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1843297) (lf 1117024657439916144) (lf 1843297) (lf 1843297)) (node (lf 3359031) (lf 6272568606372032331796) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10000343173) (lf 819738704125280280) (lf 7305793443383040573466) (lf 10000343173)) (node (lf 10847144912193109417990) (lf 8043483061248158040088) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 98531217821735768226848774) (lf 8634040096878999814198) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16175177957) (lf 1130494776941264932) (lf 16175177957) (lf 16175177957))) (node (node (lf 1695883) (lf 1026915279751708683) (lf 8781541999571487998020) (lf 1695883)) (node (lf 8707655931444491223180) (lf 7379508363183486566428) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1827023) (lf 1080992560946430010) (lf 1827023) (lf 1827023)) (node (lf 16712130775) (lf 8191020976244990836744) (lf 16712130775) (lf 16712130775))) (node (node (lf 118209782145171) (lf 119852807700491) (lf 118209782145171) (lf 118209782145171)) (node (lf 169328347856916) (lf 7379517379178834346028) (lf 169328347856916) (lf 169328347856916)) (node (lf 16711868569) (lf 8855446081551400173658) (lf 16711868569) (lf 16711868569)) (node (lf 3293455) (lf 5682263784414951669772) (lf 3293455) (lf 3293455))) (node (node (lf 846763051944411276) (lf 1080983766665396314) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12819292335) (lf 1053941275965210676) (lf 12819292335) (lf 12819292335)) (node (lf 15772459235) (lf 1130534357481406472) (lf 15772459235) (lf 15772459235)) (node (lf 3342661) (lf 7453205263087864905748) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1237127) (lf 1116976279800709144) (lf 7010528450110397169700) (lf 1237127)) (node (lf 11879620745) (lf 819738698957897752) (lf 11879620745) (lf 11879620745)) (node (lf 40136939708425) (lf 8855464076158700388406) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507192090799) (lf 1130534359494672422) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10805715081) (lf 900818890580885556) (lf 10805715081) (lf 10805715081)) (node (lf 11879702695) (lf 981870486714007580) (lf 11879702695) (lf 11879702695)) (node (lf 1974497) (lf 8486484168583169130568) (lf 1974497) (lf 1974497)) (node (lf 2105581) (lf 7453178234893030866952) (lf 2105581) (lf 2105581))) (node (node (lf 10268893333) (lf 136347495383051) (lf 10268893333) (lf 10268893333)) (node (lf 105015777091751) (lf 8043681230626878980140) (lf 105015777091751) (lf 105015777091751)) (node (lf 6107521051) (lf 1117012562812010586) (lf 6107521051) (lf 6107521051)) (node (lf 3277083) (lf 6272586616372495335436) (lf 3277083) (lf 3277083))) (node (node (lf 53328528744465) (lf 1080987065200279648) (lf 53328528744465) (lf 53328528744465)) (node (lf 17248428193) (lf 8265123228703135580212) (lf 17248428193) (lf 17248428193)) (node (lf 125909249589412) (lf 1130485979774369812) (lf 125909249589412) (lf 125909249589412)) (node (lf 3391835) (lf 6272586621870053474326) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1106053) (lf 3359091) (lf 882806692101259286) (lf 1106053)) (node (lf 11476983971) (lf 1080990363466727526) (lf 11476983971) (lf 11476983971)) (node (lf 15235375299) (lf 8855491096656953032756) (lf 15235375299) (lf 15235375299)) (node (lf 6913040457) (lf 1130507970141470742) (lf 6913040457) (lf 6913040457))) (node (node (lf 1155211) (lf 1026906486276390940) (lf 828759099868315690) (lf 1155211)) (node (lf 129204227498147) (lf 900803496814116888) (lf 129204227498147) (lf 129204227498147)) (node (lf 99740291233317385788735498) (lf 1117002666804314170) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974899) (lf 138004682702958) (lf 974899) (lf 974899))) (node (node (lf 1220629) (lf 98965107228724) (lf 1220629) (lf 1220629)) (node (lf 16174686383) (lf 8486484144393913319452) (lf 16174686383) (lf 16174686383)) (node (lf 1728661) (lf 8855491107652069310536) (lf 1728661) (lf 1728661)) (node (lf 3219847) (lf 8781397851398063046664) (lf 3219847) (lf 3219847))) (node (node (lf 85232590831888008332066826) (lf 1008923973335646294) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12416639129) (lf 8634103141776224976940) (lf 12416639129) (lf 12416639129)) (node (lf 69825364451407) (lf 1053967665586847844) (lf 69825364451407) (lf 69825364451407)) (node (lf 3522861) (lf 828759097855049740) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1089541) (lf 3383707) (lf 7305649328194964455450) (lf 1089541)) (node (lf 15369347237) (lf 128651317035019) (lf 15369347237) (lf 15369347237)) (node (lf 125907571875973) (lf 7896107283534492270646) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407546245347) (lf 1130525562596212762) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 11611119757) (lf 819749699509993516) (lf 1071957878195994672) (lf 11611119757)) (node (lf 97318390292645) (lf 1026904286380720152) (lf 97318390292645) (lf 97318390292645)) (node (lf 1941645) (lf 1080987063388209210) (lf 1941645) (lf 1941645)) (node (lf 2023543) (lf 5682227753418909384712) (lf 2023543) (lf 2023543))) (node (node (lf 12147990677) (lf 1053942377691824182) (lf 12147990677) (lf 12147990677)) (node (lf 3691405331) (lf 8855491083462813499420) (lf 3691405331) (lf 3691405331)) (node (lf 16577650887) (lf 9150611998930776129622) (lf 16577650887) (lf 16577650887)) (node (lf 3293449) (lf 7305766411889671651336) (lf 3293449) (lf 3293449))) (node (node (lf 88521223397517) (lf 1008926169741606923) (lf 88521223397517) (lf 88521223397517)) (node (lf 1548469) (lf 8043600170231632674868) (lf 1548469) (lf 1548469)) (node (lf 15101321377) (lf 1130488177992351752) (lf 15101321377) (lf 15101321377)) (node (lf 3522871) (lf 8191029990041315360788) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11074117765) (lf 900803497418096664) (lf 8781415878990712094752) (lf 11074117765)) (node (lf 12282355879) (lf 774702702684110872) (lf 12282355879) (lf 12282355879)) (node (lf 127007486189767) (lf 8412697182392592056374) (lf 127007486189767) (lf 127007486189767)) (node (lf 15906676909) (lf 1130507971080994852) (lf 15906676909) (lf 15906676909))) (node (node (lf 927837190414745734) (lf 1053936880133685292) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 1433647) (lf 8486313007608072929308) (lf 1433647) (lf 1433647)) (node (lf 16040714443) (lf 131949851967546) (lf 16040714443) (lf 16040714443)) (node (lf 16577650871) (lf 6124994647185017716744) (lf 16577650871) (lf 16577650871))) (node (node (lf 963870386017198214) (lf 125351036928011) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 103916265447573) (lf 8486322023603420708908) (lf 103916265447573) (lf 103916265447573)) (node (lf 2040009) (lf 8855464095949909688410) (lf 2040009) (lf 2040009)) (node (lf 3227925) (lf 7010429357724455305228) (lf 3227925) (lf 3227925))) (node (node (lf 4228128799) (lf 1117012563684425818) (lf 4228128799) (lf 4228128799)) (node (lf 12819341473) (lf 8265042163909842763828) (lf 12819341473) (lf 12819341473)) (node (lf 15504007363) (lf 1130491476795719692) (lf 15504007363) (lf 15504007363)) (node (lf 3260743) (lf 828753600833699860) (lf 3260743) (lf 3260743)))) (node (node (node (lf 40133852274697) (lf 774704907143184412) (lf 828759099465662500) (lf 40133852274697)) (node (lf 101166882275492) (lf 900803493190123544) (lf 101166882275492) (lf 101166882275492)) (node (lf 13490512069) (lf 8855473083357955145782) (lf 13490512069) (lf 13490512069)) (node (lf 131407411994799) (lf 1130511270018580522) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1319057) (lf 981883680853491723) (lf 1319057) (lf 1319057)) (node (lf 12819226795) (lf 1116978477548388380) (lf 12819226795) (lf 12819226795)) (node (lf 16174882961) (lf 981894678385999944) (lf 16174882961) (lf 16174882961)) (node (lf 69826975096895) (lf 6493974564656153624584) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 10268893321) (lf 963880280480464968) (lf 10268893321) (lf 10268893321)) (node (lf 105015642841239) (lf 9150485875051465343020) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245001371) (lf 9150612004428334268512) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277089) (lf 6272613637970259607564) (lf 3277089) (lf 3277089))) (node (node (lf 10625756950164884652048) (lf 123154363039840) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1153025970829394080) (lf 8855419039062914973748) (lf 1153025970829394080) (lf 1153025970829394080)) (node (lf 7449927751) (lf 1130494775867523092) (lf 7449927751) (lf 7449927751)) (node (lf 3318163) (lf 6493974572352735019030) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 1071957876451164182) (lf 1597573)) (node (lf 15235113123) (lf 1117019159478976523) (lf 15235113123) (lf 15235113123)) (node (lf 11953940559313576148996) (lf 1080962875072053300) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8121098341) (lf 1130525562327777302) (lf 8121098341) (lf 8121098341))) (node (node (lf 1155085) (lf 1053928081825431563) (lf 8781442906086034505770) (lf 1155085)) (node (lf 1053936882281627786) (lf 8265123213309972791320) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14698504387) (lf 1026938369496236090) (lf 14698504387) (lf 14698504387)) (node (lf 1666396739890462770) (lf 1130525565012131902) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10182728842672787832836) (lf 900819990092513334) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11879686289) (lf 8412724189696705167388) (lf 11879686289) (lf 11879686289)) (node (lf 52232641470535) (lf 1080973870188331080) (lf 52232641470535) (lf 52232641470535)) (node (lf 3285391) (lf 7305676339897124077576) (lf 3285391) (lf 3285391))) (node (node (lf 85772310036618) (lf 1026938369496236043) (lf 85772310036618) (lf 85772310036618)) (node (lf 16711622837) (lf 8855473077860397006892) (lf 16711622837) (lf 16711622837)) (node (lf 123710025195735) (lf 8855491124144743727206) (lf 123710025195735) (lf 123710025195735)) (node (lf 3260721) (lf 999900281742016524) (lf 3260721) (lf 3260721)))) (node (node (node (lf 4630585349) (lf 3506559) (lf 6494019610548032061466) (lf 4630585349)) (node (lf 125906229502117) (lf 1117024658312331376) (lf 125906229502117) (lf 125906229502117)) (node (lf 15369543813) (lf 8486403093894271664182) (lf 15369543813) (lf 15369543813)) (node (lf 9224444023324234498218) (lf 1130496975696117792) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 385055) (lf 900814492534374444) (lf 909834889216999492) (lf 385055)) (node (lf 95119232770189) (lf 8855491081263790243864) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302214727) (lf 1053967664244621370) (lf 5302214727) (lf 5302214727)) (node (lf 8121147447) (lf 7305541231908302716936) (lf 8121147447) (lf 8121147447))) (node (node (lf 30238247673875) (lf 1116992771199516683) (lf 30238247673875) (lf 30238247673875)) (node (lf 12148170915) (lf 1080949680932519964) (lf 12148170915) (lf 12148170915)) (node (lf 9076798001593970114710) (lf 9150621006130030886998) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3244301) (lf 7305793433487435923464) (lf 3244301) (lf 3244301))) (node (node (lf 103914386186381) (lf 1026940568519524363) (lf 103914386186381) (lf 103914386186381)) (node (lf 12685058205) (lf 8633895980591412068404) (lf 12685058205) (lf 12685058205)) (node (lf 17248821409) (lf 1130496974085505032) (lf 17248821409) (lf 17248821409)) (node (lf 3473723) (lf 6493947549655459119124) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13221798021) (lf 1008889888475185176) (lf 8191210140623480274976) (lf 13221798021)) (node (lf 8486322024707295297670) (lf 7379508360984463310872) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127008023109831) (lf 9150566945342316298294) (lf 127008023109831) (lf 127008023109831)) (node (lf 69826572574827) (lf 1130496976098770982) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 3288473613) (lf 1116987273641295883) (lf 3288473613) (lf 3288473613)) (node (lf 7449485359) (lf 7379517370382741323804) (lf 7449485359) (lf 7449485359)) (node (lf 1695945) (lf 8412679177889687191624) (lf 1695945) (lf 1695945)) (node (lf 16712130745) (lf 7231799291609604079624) (lf 16712130745) (lf 16712130745))) (node (node (lf 13745439023113) (lf 126453166161978) (lf 13745439023113) (lf 13745439023113)) (node (lf 846776247694688404) (lf 819749698637578284) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 15101141145) (lf 8855473103149164445786) (lf 15101141145) (lf 15101141145)) (node (lf 3277079) (lf 5903633720499123699724) (lf 3277079) (lf 3277079))) (node (node (lf 6375596059) (lf 1026943869403299936) (lf 6375596059) (lf 6375596059)) (node (lf 12819243169) (lf 8855337974269622157364) (lf 12819243169) (lf 12819243169)) (node (lf 8634112179769926238370) (lf 1130500272888872972) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3457353) (lf 7010555462912068419604) (lf 3457353) (lf 3457353)))) (node (node (node (lf 9740205143286557491204) (lf 819740903148535836) (lf 8781415882289246978086) (lf 9740205143286557491204)) (node (lf 101166882259080) (lf 1026904284635545624) (lf 101166882259080) (lf 101166882259080)) (node (lf 13490512009) (lf 9150639002936354357302) (lf 13490512009) (lf 13490512009)) (node (lf 1080995317913600174) (lf 1130534359763107882) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1812111379) (lf 1026919680415924276) (lf 1812111379) (lf 1812111379)) (node (lf 16040583343) (lf 8412616103305648078876) (lf 16040583343) (lf 16040583343)) (node (lf 6107619411) (lf 8855446071655795523656) (lf 6107619411) (lf 6107619411)) (node (lf 1720444884563509310) (lf 7305631303900850290696) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10268876937) (lf 1008916277022687304) (lf 10268876937) (lf 10268876937)) (node (lf 7010591510958326464662) (lf 8634040091381441675308) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1126020317460381850) (lf 8855491120846208843872) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3227943) (lf 828752500785184780) (lf 3227943) (lf 3227943))) (node (node (lf 15100813469) (lf 1035953265466703883) (lf 15100813469) (lf 15100813469)) (node (lf 4765294659) (lf 8634085131775761973300) (lf 4765294659) (lf 4765294659)) (node (lf 61029808136231) (lf 1130507970007253012) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424613) (lf 8191075027137100775446) (lf 3424613) (lf 3424613)))))))
set_option maxRecDepth 524288 in
private def p36182 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39fc737820d00d245440d3919f1c720b6404982a3060a1e6438984b5095a1c443c28ea71d620a3c01f8401031a00528bec6e722de45948be519d8f320c128cbc1b7233d45468bc9151236a373a8a8d1a9088a0afc73f91af05f639bc10680d105863a3416c8093233a46a422282c31d1a0afc73f820d05b20d8c8cb9150a36b09c474b51b3860a446412551b1905e1dea8d7c1e72352111416186ed0dd246b61e8839107f546ae418876aa35311148c991a78dda1bac37282d105aa026c17b91a6815f111437686eb0dca0314064831f015e0b4416a91a784220a82057c0af08891c7e41787d08013065c3b5876f0e2e1c7c3a487e7018600242484445888a3a5a8d2c76f10221f9a8adc6ed0dd2456a8d1c0d7097a07c48d0c0c322d61dc28cfc6e7232302640d05169a2d206ac04b8deca2c30f4417883fa8f3f1ab4350806f00e20e148b04445a31e39fc3cf8021004601b406380d122aa373c1ed8e3907b239348b484451d191e7e1ed879f07b23a328bdc7130e5e01e23cfd18f1cfe1e7c1528e5d054e37b402b809705b245ec3738e4d22ee09c46e78445034e02e48af81a106c60dc41b78e391c4239bc080820d2321111616c809307a20dc41b78e211cde05841068444a2f71e7c8c78e7f0126032406682d705f60bc47378e8d041a0a941538e5d1bda015c05c81a722f60f6c726919d04e2373a8cec44502b6058c0b08e071c42466e0818150888b03948bb806903e21dc43ba87130e361d1c3bd87330186093404080790bea111401f8ead21ea3a9a8bdc0c9019a463c73f879f05e23a341528e5d054e37b402b80b905f639bc10682d706c60dc471082711b9e465c72681b7038245ea8cbc06904961dec389872f01c645dc8c88161000201e28c8c06902c2050c12591898ebe20443c0517b9c7204040ed80691c0e09c46e7815f0076038c5c5c14300f21d64417872e918b20c43aa479fa31e39fc373918916ca1b945c5828d119223148bd80932322032406a82f11d1a1e7c72685b91d6645948b780df01c637b46e79195809a44128c4d18f231239fa8c9c3d91d2d463e372917f813645fa8c4d18922f61b9c04991931d66465406480cd01aa0b5c17d82f11cde3a34034918ea32b01bc1e8836306e20de47378069041a0b84125877b0e261e648cb8e8d232a0c128cbc32507be465c8ccc4cf01ad465e72686ed012e02646f681cd1c7206ac43b519381264624037917b22ca464c1e8836306e20de47378069041a0b84125877f0e361d2c06180d9232a0f7c72680dd1bda025c8b880d71c72132c2b98eb0a32b036403786ed0dd23a341fd80df01c637b46e78097009a05c404584df01ad464e8b280cd05ae0bec17891711cde3a3471c806922de15cc06f8eb1095a37b28c4d1891d663884033917b0dce464406480cd01aa0b5c17882f71d1a39fc049918f8f3e16e47265107813a441a8c4ce2100ce45948c480950ae638e48c7919187a20e4474b518f81321b9c0d0917b0192035416b82f11d1a1e7c8b78e4d01be06dc6f6518d8ec20834125918b8e421e0a8c4c6e70dca3ac404e856b1c72461e0d28031230b132c25351839072201e4198806a3031e0c06187210e9d45c63739170a2ff0bdc14e517d8b723aca8bdd17722f339341ed8e96a2ef1b9c0e981d51c7238848bac09922e145ce106824aa2a345447105171821606928b7c305018645b63cc916b905e1d1a3cfc6e701ca0c143cc879f0e261c7c3a387770186459475985a90b5e07dc0d39169034238e28b4c1a7035206ac7038ded22cf015405c51658dce1b9426284c122c73ab48908eb0a2c303441e8515f81920f428aec3990dc5456e07883faa2b310e42f551578476447a8aac6e722a702640d2515186e23a5a899c6eb0dd21b941e783270d261ede26886828e571cac3db421ba2661ee210cc21904361ad2896c3bb2259453e12383688697045c111834aa2971cb489b48358d72452c396c72d106945360a68384a2971ae437f51498662451e36e834f228b208c3d2c8330f491cb639688210db9450e36384470a4d450619e835ca27f045c1a7513d8e0a1b8a89dc6b90db944e61098034a26f1b1437f47af906e1eba89ac835226720dc3d15131865e0d3a40dc14106d51da640d869e8e531ca43b447278e4e1ecc1b547eb906e1faa3d3c8270f4d0cae1958317862e035a897c02f0062177a896c1fd015a0732895c6cb2253050429451278d52439a892c2f505350af610882bd0531448e1aa81070275448604e84d3081e129a88fc39b223b0edc1ad511b860e44663bd882f0f31445e1dc86f4a22b032c102511380e6118c3698460a22301b407781790115443e3eb910d90221d7a885c0cf01a600d2109c213042a1ad2884c07309a61182883c4d5094d441603680f7030a1224045510389ba035a880c0ef02e20812878c0ef00da061487850ff8ace16e487c50fd899e13ea87dc6e519a516fe2df86f4a1f3372c2b98dcca1ef1c3c37a50f5899a01cc23b840708c543b626690ec8b7316e426785a8a1e701b407990f1890a022a877c4cd08fe1182876c47f09f543ae1e086f4a1d31aac873c3bb0de9439610b82988ffb20cc3fe50e38d5613d632c86f489cb139427a80d6a1c31bf486fc82121bb20dc41a50db8d7a1b7286cc6bf0db9435e28385090069435610b82f504bd) (ReplayFast.packedGroup 6 0xe48e1807d049a1cbc00987130fa21132906c725234e11ac47186a10d5218440c6917105be1b94906848909d6483c1538b9d1746197c5cf520fa3fa376c6f38db123b6131c8e1520d81c6037c2448db08e4b11ac47186a10d5218448f49171031a122490191bf241612b416f86e70dca45f439280e501c636e46db8dcb21fe18ac6ae517d8986131c7544725a3fa1b9c37287251cd238cc75491db0c561dfc6638d5d0e36064490247258e4a476c3c191c30e42372c3ec917c8e4b1b9c3728e271cd618ac2018cc71aba11340c887db01861c943a851c38ef61e0c38987210e5e1f648e1520b91c6480c8fe818d22e20b7c72f8e791b7e131c07184ad1cf6100c22687d10fb21c4c390872f0f0601f4001824ca41347a471491bf00de0f4406b8363099e093c73e92078efe077c38d92058e96030a901c0970dca0bdc14e83d1057e0dc413a520181861d1c3a587130e361cbc3ea91c3a38601f28ffc81f0fa947ee8f483d106c60c2c3cc87130e8e1dec061824f23f547f6034806b1cd147ee0c88e26a3eb081c15051e79c960f6c74a51db841a09328bec403089945c68b8917d1b8203848ed517d91c606348be91fd1d02398473886eb0d521a8413886091ca617b42fc91e6a3e30a2466451e78dca12d42568e851d1217943158d8aa3771bb437483faa2ef100c2918450a2e345f404b88e31cc206348fd91fd1ce245dc06a9171237647d28b8c20d05d201a48b891f28a7b1b9c29e5171a3d238ac8f882e900d21dfc38d874b018645c40ef8e4123ce3a2a8bbc8e31cc206348be91fd1ce2083404b91fb23e20ba403486e70dca1ab435486a107a20e441b1879f22ee0e1412580d723d21dfc715871b0e96030c0ef8e8b09b213543088e871d1217fc3158cc7032235728fec0970dca0bdc14e82bf07a20e4413b51fb8dca02440498e2b1ce2455417b91f7805e0a828fad1f105d201a4061874b0e361dfc8fa836307a20bdc738820d23e547d603486e5049645cc1038e7105ee0a828ddc09722e246ec8f6d1971c8145f60c691f111c6398417480690dce469c6ef918f011e39c48be91ed23ea030c1e880cd01aa45c472091f71c2646ec0f1919f1d1647e60ff85a8a3ef1b9c8f48e2b03be16e4745517183a6075471591711c2514f629e85aca3eb083417480690e961c6c3bf91f38bf209328f6cddf01ba476e72083db1d0145f6471818d1cc2469c8c78e71041a0ba4034836304961dfc38d874b0efa1c5c3f18ddf011e47c435686a123b6030c06e8e4123da45f28f8c6e70dca130c26391ef9d12448474351eda3d238ac03791a7231e39c46ef808f0dce16e407b8e8b0992030c06d8dc123da0f3c06b8019220947b626484cb099a3a24743862b080615cc24b51db8dce476c8f48e2b03be074c74591eb8b7239028f4c09922e1479e37391e18b6e16a28edc6ad0d4245f61c8838491c7063417d917d234e476c8f083d107220de412d8e810dd21bb41fd80bb05ca024c03886e71bc20a9c47183050f321e6c38987170f0a1cf42dc80f7238a035c8cf81b50996069c051800300820a443158e02a3cb1b945cf91e5174947860c691db22fa469c8c782fb00e247841ed83d106f2096c7408de1054e477c25e88e301ee035a471c6e511c6235c33188d2a3cb198c5d651e18dda1ba48f083faa3c7030c3a387130f321a1c18351e185f647628efc093054e037c00351dda2423aaa8edd17d234e463c17d8e7323b30dbc1e851d781f604048aa8e28a3ab38cc8908e34a3a701e4000814286130c2406151d181460c1439e91cf90621e6a8e6c09d237b132c06b517da2fa098c8de51cb903e1d728e4c6eb0dd21a4a8e3c75d2383207c3a551bd85f645dc8be8097088a01c40c686ed0dd20f4406b83fb06f2465c8de82a323810c263a783090f431c843d051c18dce47042dc91c5a38a38dc0f18e08a38b076c0ef8e1ea383470474051c3800a11328e0d1bf097a001c26680e30dd61ba4373826504b636dc6e48693099643fc34385f71abd001e16f86e70dca0c148b78799000e019c03587131c22386c3c29121052218ac70e51bf8122024c71451bd841e015c37686eb0d5a1aac354916706ba0454122910b236f10ac2f5517d85f6025c2228071031a1bb437586e90d5a1aac166917d07a20dbc1bc917707f6035c8cb9167022a46dc7398e151d0238b417281db012212f435586a900ce45bc0718dc3009a132c266910b096a10628ddce2b03b6384a8dcce2903b638428dbce81236e39528b3c0970382459a8dbc2a51ce546d64178758a367019c01e80e102c245ae03c80c322d61cba8d7c523029146a6343830aa32720443b7517d85f6094c1e851778dda1ba407483fa888b1b948bb418d8dda1bac37284452352025c0c680af05f6464c1669177842e0a82057c18d1cba39bc1048069088a0a8c37686eb015e02ec05f91771c9a0f7c74682cd05ee0f448bcc363236502be22280af06323a32057c18d1cde46a404b844505461bb437586e506060b3417b82a1005e455471c8091015e45440729178815f0bdc37291a9012e0a8401280af097a035a8a8c2db0e2301a48b7418da35211141618e8d057e39fc16c809305461bb43749151034e467c71c818d05f60f441b7837907f63884132806703b6373c071917c831b46a422282c31d1a46d46e780e3057e)) (q (ReplayFast.packedGroup 6 0x1b94890921a9b3f1b9c3728e6b22421a1c73485f71b3d2b2e07280e31b711c5e0c687170c5646a48b888e323f11c6e3c2871323391c5e9138717235201a40c684c3012a45c416f8acb231e48ac9168e3f03aa030c3a5871b0efe47cc6df82711ca217e4104824ca3e701a40ea80c30e961c6c3bf87470e261cbc0b08079000647ca916c3db0e2d48ae8c780e523730f6c71f4acba44e1c5c8d48069031a130c04a81eb22e20b7c37686eb0546469c56582cd04e236fc34380e3061207548dc91971c7d2b2e8d380970546489c8d4818d098602540f5917111c61bac37486e50d521a8417b82a1223600bc8aa922922a2039471186930c121a1c2fc8acaa45307540ed8e22a44f46a40c684c3012a07ac8b888e30dca489c708809b05ee0a74150911b054600bc705915501ca38240e99150a44f18ac8fc51cfa39e0c1a8fcc6eb0dd21b9435486a10d26182434385f91b3d1c5e0f58e1511c607ac8dd911b01aa1c5c0ed81e30dce38b48fc8e948e2f238c0f591bb22360bdc06686a10d5a0e148af91a9031a130c04a917105be1b9c73991df1bc2465c71681010b723a542b9871701c646546e1471780d2454406182a3054a1d2472a871700ae1dac05c81a7032d48961528dd8a223013c88851a991c646a47315223807601e2905c6e703b6078c7138e6d23f347e48cf51a991c646a41ed8e3ca3530634471917103d6383c03384c3012a0b7c07281d501861d1c38987992351481e07291e2a2371ab435083db070a0f420f5c8e3223607aa880ce6b0bfe3aa20f5c1eb11c64404903920b1cd54886418873ca417238c0c686e50dce4484905521f81be48762568ddaa43712b46f352138f320c2a906c36322e5482637386e51c4e38d42ff91211c6544068f481eb11c6063488085f91c4d44060c6910103d6238c903862b241239b429e920b8bee39a2904c6eb0dd21b9c37285731ad219843498d64a40f06342fc81eaa20347a48df81eb031a45c416f88e30dce1b9472f8e2900d217fc73c91210a7a440473d8e7d0986077c2b980c30e8e1c4c3cc830b0cc219746b4520381da19a602b80b883d747a40c6917105be238c37386e503d6448429e86692236397c73e8e291cf613248fec095220201a429e8e7d03be47f48b7510180de036407280e301be38fc6df91011bb947f629e8e7d0ae6077c04a806923d20a8c8fe80c301b2038c06f8dbf1bba484423f816ca3fb025403487490e961c5c38d87e30efe09348e4c0130921446e372809b05ee0a7415083d104520dc413b466983d614f48f4818d22e20b7c4718669223618ac8fd8e27239239b28fdc09300d208348ed82910efa20c43c351c9831a238c8b881eb0cd2446c31586e70dca1aa43508573238318246ae511b812614f437286e7224247a40378e351cd63abc0ef84c922a2036407280e301be39246e58de9220305c40268a2988fe022a334c6870cd1203e8e0877e8fa307fc1fd46698a7a47a416f87d1098618ac334880f0e361dfc5148e6d172301a48ed4a298dd61ba434986e70dca28a46b291db0ae6389a3e8c2a7054a0a8c049853d0dca1b9c89082df1bd239ac72c8eaf00d2476c02b84c90efa1dfc38b871b0ed61d2c407866905121f4229ec4d90a791f4604b86e50dce44848f48e3505be03b426680b90a7a069c75784c903be030c0ca80e501fe39248b38e0283d706348b888e30dd61ba435486a10c221f440f586870d261c9637291f11b3d07ae0f587d10126238c8fe91e9031a45c416f87251c4e08348ed877d0e2e1e1c148862b095a38d25b3c65f1ac52b2e05b920c8e4b1f440f5872511c647f435086a90c2247a40c6917105be03b425691c916ce1a1c906816d15952d9e37386e50c5615bc6ae4acb9cd6372c8ed80e3223507ae3e8809311c647f435086a90c2247a40c6917105be1bb437391a7220207349019207054e037c5c48b671596063c8fd8e271c462e440f59150a40f024c6ed8dd51bae476c07281d32301480e37384bd0992131c6f38eab054e16a48fdc4ef174544063929171031a1b9c88091fb0992131c2dc8eaaa20347a406c80e301be36c40b685bd220147ee8d387d10126238c8fe86a10d5218448f4818d22e20b7c37392070192032c8fd8203054e16a49015207a34e1f4447186a10d5218448b8920703192e8e3728b9d1746197c8f25207812647f48f482df0dce16e490182a7243647ea901c0931bb637546f5920723b547ee16f86e70dca2e245b38b9d1746197c8fd47d191c647f435086a90c2247a40c6917105be1b9c90992031cbe38a473c8dbf098e038c9058ddd00721f442378e77095239ec90e80f70b72486c9048e7d0ae6271a90ecddd1c5246fc90c8e3ea43747a403786ed02ea16f410283cf2336073a90cc1d30356485e06180a5242b1d1c417873aa417484c47192031b7e39e4905846f096a39da901c6e501360bdc14e9203234d484e392806f0dda1ba4372921301360bdc14e82a107a2469c00e837101ce022c0b883faa4271c9447186a10d5218448f4818d22e21bac3748e2901e605b434386932419484604b804d0171483e3728ccd0cbe331a906c6e71abe33240c78b3282db01bc376920d011605c40b681caa41b1bb4026804f039d1c9647191fd031a45c416f846b0e4a469c8c7920d1bba397c73c80df098e1f442448dbe8fa3) (q (ReplayFast.packedGroup 6 0x2efe14f802f22a91fa635486eb0dca316c728433987520f0c19d87b9106e1e8c15186ed0dd21b9419c8bbf0fd202641f98313053a39ca3f4c2a30dca38a43f4809b040e0a7a5dfc3910d521bac3729233069a088c920433987520f0c3728339177d0cee372833b07860ea41d9833906662efe19887e9246647a404c86ed0dce1ab435086e507062efc1ae810503491fa615186e70dca38a404d829f053a00cc108821701aa0b5c17682f9094e38947138e2b1c7238d41558069049602542618dd50f061fdc3f48493080212d471843a985060ea46f08e3b1c5a48f4131826d1b6e389c715806501c645cc15387831baa1fdc39b84b51c624926239803f00f938ee7128e2d1beb1aa437586e50bda0e446368225246537861d482a30d521bac3728363079228d46f08e2d04c609b41cd83a31c4e38ac1b382a71c1237540a88057005e45641224de18d5a1aa437586e51c4a447c60d8c5b844a17b46cb43a987520f0c62d83c9248e378437283a315861ab488f8c1b23d2026437386a90dd606940828e550bda365c1128df51c75395614083e9232e2e8c6ef82a91ca5378637686e907ea465c6f082a91ca9491e37386e51ad2026437686e9248a0fd40d081ff0b06360a922c2230dca0e941cd8dad1836490e1a6923f8f5a1f2441690d898b747a41d483c30d5a1a843728da3247e088c62d8263071248cc1d28c7f069a1ae491b4c5ba3d2026437686e70d5a1a8437486e518b548fe8f480990dda1b9c35686a10dd21b9491f8c5b8706316c1fa81a103fe160c633523f8d5a447c8f48da30d521bac3728391177e0e9463f86b9247e490611285ed18d948fe1a692378f5a1f2441686dc9b471ab435486a10dd61b94640838307120e64131825b1b5a17b46d192358c2a365a19dc6ed0d5a1b941d783b106760ccc19882830eaa320460d838d06ba486c91a47558eaa48dc8b88db71c5a48f613982711c560a947125237854638bc6e291e91c2e48dc6f180e7242248e40db8dff1c8a05748f48e1701ce48440db8e4503aa48e46ff806702861d643af882f10221d4c3c0811d22e6011c73282651cad48de15482a71cae09bc74147558dce48dc717809923d2385c91e8e45034a465c0828de31bfe036c0af8754a47b47a470b80e102c21d5691d806500f21cbc398882f10621dec3aa91731cca04746f182a9054e395c1308e82823b026437392391bfe04740d381a0a47302643739238a477026437380390076378c6ff9239820a06ec0d15237a2e248d63728e2d24670e441cd8bbea2e348c437686e70132486c0d091d71d4645c404f81d107be3a02918c2ff05e2001a8b8d1e924361bb435686a10dca45c4193831307b20f441ae838504b6305c33d8c11245f19840c651718dda1ba48b88ddf05fe465c8d651d7a3d21ab435086e50606001c17f8ea307a2475c1c2522d86660f241d7516781d2459a6e8c16102be37cc8cb8dd0a43f1d544188730a41738a43158e34a2b703bc8ad50f9a1f236da514c303000e0bfc1e8920b243e0c0c00382ff0f3e1bb435686a10dd20e141fd922d04fa09dc077817100a228a2916c4d124571aa435086e524531834341522789a2035a912c2d905b6397a911c4dd0b51487e181800705fe1b941e891d784b644ce899867aa35f019c73e8e7923ae078c8d74713898a1304389521d86e20f4290dc10522a937d66fa815d1c19482e8fc82ff1d4547e61818006a3e739240ea8e1ca3730cc48dc51e5a45238240e98e0aa3bf38fc0e981d51c5247a47084ba3974648946ee51bb8dce1b9473d91211cf1454604d82f70dca0a741519150a353207c3bf4e3d9c2237e46df8e1982be050a6cfc0e301be36c25d1c2ab054e3942399c81f0e651c8603492228e2f18ac73547139cd64484734447b80ce030c8e3814883d71b9c28e85230b5a39b2003c47b11c61c5c735818d22e207ac38991f91cbe024c37286e7224239a426386a10d52184490f8e0f1b3e1bac37483db1c7a0754003869305121a1c2fb8cc88e271b9437391211cd2131c70791bb2236035417b920b1cbe477c90e447b83d606348b882df11c61b9c37286ad0d4201a423d879f070a46ec8af911b019a035417b87132242129c00f803107fa10248aa8ba31c36386470884c70bfe476c3c187210fb21134235846f1b6a06140454ba38dca1b9c8908e731d2238b426381db23be12b46f0471388f61c5c749447b9b3e1c5c0f5818d22e2238c37586e90d521a841d1847b04e21a4c30487131c3a372c34385f9157205841ed8e488e2709c4111806905be1b9c1e191a90bf21c4c5d182330d0e369c50c8d5f1992304c3328309066206448dcc34d04360eba392c8370f711c4e2fc91f923520b7c3438da714321c943328dbf1c2247cc8dc447b8e2e07ac8b888e3031a1bb437586e90d521a84349860908f647e434385f9059a39443928ba288f71aa437585ed04f20e8c376847b0e2647e4166868723ca0a941558e791bba17fc6c685e5096239da8fcc2f71d470e441e84713841201a416f86ed0dd644048fc824d17461a1c3bd82cd0e260bdc3cc911b060e0394724447b80da1b9c372912123f21a1c2fc91e51b1a469c2f280e7009a3a8c23d808aa3f30a8c152918f1cf546a607180df095a36c26cfc71722e2238c0c686eb0dd21aa435086930c1247e46cf519d8dce) (ReplayFast.packedGroup 6 0x1fec41f429186620d3a08ec11d07520ce41e391e9088a385c3b28e4503aa019c74188d70dda1b9c37281a50342008c018810503a21e1473a82910f723a8449984bd0986129c74e493385b2024c90347b989a203b406b42919d0639d416c809301ca235c37386e501aa129c74e87b905fa39948fd820d0bea0a4433c87870d0a473a3dcce831cea0b6404980e51d42130c8f14785816e2efa3b2c8d7088a47a470b80671d061b9c37281a50342465c0178031020a069c6f18dff011e037c02080a30e7a1cec418882f0e921e143b282a101aa0b5c17c84a71d423a7426180c30b72078c74f47659bc6023c7418e7505b20a44106820b1cca395c1318e8e8e373a0c37686e70dd21b941fb81a50342465c0178105034e378c6ff808f01be0104051873d10621e6c18282d705b20a8473a4445a3d2235c37686e70d521a8437486eb0dca11144b083f307ee0e941cd81a5232e00bc16882d50542098c11b82f90c121c6c3b28c1b19020cc492247658e361b941e48c7f18da185463a471b8dca334465f8615198d111635686a107220e0a1e3c11d067238bc5d28961075238ac16e86ed0dd21bac1f983c71c5246fc4b182cd1c4e09c41068db70522038c38d43c78dd21bb41d483391c5e2e941fb81e707e60e8c1cd84451c560b7408e86e70dca0a0417a82f91c4e38e40348967126628dc60d8ac319020cc41e3836707661ee441b85b90eca38dc264916f01c605a2499c6e712652e9622283390d5a1a8412b8a3587220e024b3ce390dce43ec499c6f90b7238da222c3390752047422289331c4d111646b86ed0dd211144b1839107e5258e71786ed0dd6258416682631c5925863728bcf16d124ce08e83a911ae0ce437686e907e60fdc1c883a5074624ca46bc6ed0dd61b9404d809705a2235a499c3a91c560ce471782dd023a1b9c3728963126632044b0877b105e1e6418280d901ae13442dc8e390df238da4b1c963075238ac19c8e2f05ba047437686eb0dca0f241b38ba9146a36b47048151005e0a8471482cd23f608dc91a4963875238ac19c8e2f05ba047437686eb0dca2da44b18c2f19a20d9c7048151005e0a8471482cd23f608dc30a8cbe92c301a43729173049647d4714433987520ce45148e2a8753047435686a10dca258491889671b1647a41d48ea3070a0c64193825b174a19ec9178b9c9b1704744b08b9787b238b24b3c6e506322ea24b0c31912ce38bc4b086ad0d521a8437586e517520f245ac832707222e941c0826104b617b45ce8613172d2f3e5d483c916b1259e4b386e50d5209b437585ed06320e941938ba5172e187c5d34967a3d2258435686a10dca0e0c18c8ba916b20f2474749618dca0c645b4433b8c12183426d867e823b1ab435086e5023a43ec4b0896724620cec8f483a91d460e14193825b199e331c33d922e8677259c4b0811d1c5a0f7c71192310dca0e8c139921d06762a0a4b3c961023a1ab435486eb0dca259c716826d1c4a17b465f8225223e2f3a4b3cd8b0dca258c4b386e7195643ec37686e907ea0c4c19281a101ae07fc65a858d099e3a526c5c6a90dd61b9413685ed197e0e941938cd10c3e333a4b0c11d1b1625846fa82a3177e39c48f48e131d0628e437686e90dca0e441fb8c2f1caa0d9c1318e609beb28e41518bbf0dca1bb43748391074a0e6c1fb8c2f19a22f3c19791971746088c9214d97a28a0d3251cc6ed0dd20fca4b0ce2d1c5604746c58e2f0dca259c87d82a30dda1b9c3748d97019203544b08e25054a0aac7148dd5053e0be400e8e3901721be471b85a903fe0fda4b0c11d1b1638bc7158d970dca259c151826304e236dc0718a391c4e03547178e2b05ba1b944b289611c520c0410682930f121e1c40f88310efe1e6c8ed8de18bea368e18586850cf1365e16e86e5023a25944b3896105460a7471482a5247a38946db826301c6389c10682930f121e1c40f88310efe1e6c8ed85f50bf20c2c71c86850cf5362e15186e5231e48c419c8e291c5a0e8c1ed921d247a2a0c711833b9c1205846db4339a462475c7518e80823b1bb435686a10dca0cec3dc88370f1e1e8c08e92310672368c8f483a924360e141ae825b1b1644cc0034d8b81321b9c0d083a904b648c48eb921b0dda1aa437586e507be098419381d10bda19ec04f818d1b2e45c43f482251b1619846c94d978dca306c6cb82250569368e19c8e2c8eab1b0c2c886fe86730474141d2311d45047608e833905063a0c3aa826d1bea395a3aac3391d1d0a0e08e83391c5e47a470b82a3177e39d41418da306761ee441b87a3054a0a9c6f192391bfe03f43aa87e986620d3208ec33906761ee441b87a305460d8c19987e907522efc73a8283023a3994747826304ce395c1528e82823b0d8c1d482a3177e39d40498e8f023a0a941548e831bc609cc6e280eb23d2385c04c86e70dca06948cb8023006239140ea91b3097a035c25382f318b73a742618ea0977f02643728bbe823b3a3c04c82a30dca395c1a6827104da3714741811d1bc60a9c73a8a3984220a7a08ec0e3247647a470b92391bfe03f40af8721243e04723f4c363067238bc1d4d23107a10ce615186ed0dd21b941e183a906720d8c19983c9147228d43f48e29053e0a74017821705da389c1f983670746054470447e98dca28e41e182a30d5a491c88f8c1b0fd2)))) (q (q (ReplayFast.packedGroup 6 0xe405352ab8a3a055a94ec0e101c64a747244ccd8e9e1fdc4098eb105ca45941d586f9099a3aa47588ccd0d0a17dc3354ccd8dca334c35486a119ae19743038ccca46b3ac435486a10c224404666478980ca1b9404d883f054239ac0128033040e08441748e59018600f43a39181105e17d491a91008327024403286e70dca064c2b592a7013a448426b9299094e3aac73e84091d4a00fc23784ad1bd6036c92d82d705e60bf47458e6d054e0834147807d0e661e2292dc09d09ae1b9c37284a7004e496c33f52a981c612fc93252a78ad615bc7575119861644648b952a581c6036c6ef52a181c613142fd9264a53b0f7c744529b89a21b9433f868d247a4a6c94e80d700e201cc915529d9d121bb4375929ca47b1b9404d82a1004a48f294ec0971bd20b4415388bca5370f0c37686e9251303dc1fb525b813a4a7a91ec6ed0dd61b9404d829d0542035c108929aa43b112c03d828b8a3a056c0a94193831e064c145921d24b6034417f923d1d3d496e70f925b1d3e0f441b1925f23cd49ae342830aa4b71b941d5923d1cfa009401082a0a43b063c0c8809100ca487493582d705e60bfc17c925b1cea495474180db00720a9c6c580a2a4d7134437386e50cfe49ac04e84a709e649fe01380d6a4d7134437286830bea19fc346921d0ae60a2c0c9818f0322024493f8e9d1d120f44071836324be392488d8c6d23c639ec75482d9098a499290ec5730dce1b941d59289004a008401380d101a60a84935428b80de0a2c91e8e9f05fe487474a523d8dda1bac37283ab1cfa026c17c829d05420844268929c851701bc03286e70dca15cc944828b24f60bfc1e8836306f21344952867f0d064484342868d0bea39ac74480e305b648f2145c06f251215cc0c9818f0322024403286e70dca110426292a109a24a9492d8e9d01b600e404e84a707fa029439f873d103e20c438c8749002a0a2c06152a589a21aa435086e505fe0f4434192a386f21832950c06f0dca134494a8e7b1cea027417f867f253f13cc06b52898ae61bb437586e507564a2493c809b05f20a74150821125323aa4266929d8cfe035c346929b81da0b5294cc09b0dca0be415080330dce135c25352978bea4602944c3ab0ae6063c0c8809100ca1104262928901ee134494a8e7b2516027406d803901ae029416b8d8aa5131314220809100ca1b9426892951c7e4a2c070803924320b5c16e92890cfd4a5626886a90d421b9404d883f05f248a2949c6e50cfe478c3468e86a5233acc2918e20a51f1aac35084410a7e1b9c73a8e111cfa39fc29186f91a554a362568deaa4b73a7c6f1857324b54a2e73e8ddd0ae612b473d52898d1a39c2943ce211d4204041d5819aa50b385c70e92838526125a940d1211d3a12563158494a3a71be48e951699c9a3a848b483ab0546066c007828e8ea31d44061527f9c3e15cc70e527d9d6615cc8b14e15a34238528b1c6e70dca458a93dc6e70dca3a6c74f91210ae63a7293cd1bb0ae639f270ace7505ca3a82412d1bf0dce3854657819b0202209270ace150756384473e86f90a46167293bc15f028949d60328161028949be032926ea4e704749058e38a4e337a46f68573092f18ac24b51a185c64682937c0c30e8e20bc397806524db00fc237807ca4d7129c73d526987b23a52933c62b24c1478e37291e285270b8c1d580110026066c2478292a4cb11c4900c0652401498e8908eaea4c315bc655525f82c219a25d2c161174945f68be8ead097e3ac292ec7470185496e2568e9ca4b3481c16e8e74a2db45b40615257841a46028eac6e70dca130426291d4a2db45b418552558dce1b9426084c51d3a494e8908e9aa4a30c7414e524fa49e0ba41758e64a49f39bc1738ea0a3bb477475752358e5e48d2926c60908cd492e3738e751cf61be42b98d62a48f17fc8ed52458dce1be41d5856b195d490e3158caaa3034604126523da47a093a920c62b1ce948f688c830aa46b118c235807c903320cc40c869ea467016c1ac8181027548be032922e879b0eac1e6408180ca0202917c03d00f1487e73f8c1b1cb94856032916aa40f0b8c16c8e82a2e301948b851e38c0a1a0a8e9c62b1d5d473e01c803b1bb648e46fb51b380ca00fc239807a8e271b9c3728712a3430bac73f517b88e211325c5c0650e6e1fdc3c1824b001e000c5c5473780ca1cdc3b091d2a2cb13248b2480f901e093a8b8d17b0e8d451637386e50982131470e91211c3544ce74183671c2543ee17883d09d47472c3b6478d8e9e0a3c3fb878c9cab0bcc33f4e159c2a38e260dc211183538ee037853502a538561d58e7e9bfb08441684df585da397a3edc7c70fb5374604b86e505760a726c5d215018532fe3a480c2990339c41d58e8298db026c41f4c1b8dca026c15b829e979f31dc1e48da686771aa435086e506752ea60af8dfc974b04040a149678ce21aa43508966958704140e84967899a181a4b1c2ed054120fe372883e92c347a490d8188926720e43ddc8330f7519a603280e103aa07c40a191cb0ee9068637680990dce06848aa810503a2027c8f48dd11bde058c70542c3812e03ac161866891af0f7c715483f842e0bd415048259c3e1be471041f7a34207da3f7c68d0cfd1ee641987ee8f0b209c41247658e9e030a222ce2f23d2385a1e3ce15075347a471643398fda) (ReplayFast.packedGroup 6 0x27343158e5e9c870c8c0c984950fde063417883d90f3e1b9c3728e431d22448407c8e9301ae026c4e6862b1ce5390e24a832305e20f643cf81930dce1aa435084412596063430885ff138e316e07c80d6892b0c8c1ef8c5b099e125262dc32307b2316c2668e909beb0f641ef8e4298b71344191818d07b2398c19182f107a20d8c048806505d217fc407c80f018512560ef81d31c950c8e0c986e70dca0c8c07c8495097a1fbc62d8b8924a5125619180f90326024403286e7092a3a7c97b84cf03a61fbc2d6924f171214740618e9b0e9614f440f8e170eba4bea24ac32301f2064c04880650dce1b940ef8df50fde493c75080c30e9220c43f18b891d3601cc8908e9d22d2035c1768494a2d31b9c372809b248227325c4cea11cca1b9c35486a10dca11042ff86111386271c6ae8ca91ac6035c32f82ed1abe39d41888289171137d61918e650122019426584cd09a23a7474d924f1d42100c2ff80c30e96207c3ea917a8647064c19192d5097a1b9c372878922ca3acc26384c324c64c1a3c4c4bd0fdd0c8e95b81930dce47d43f783231cda39bc37c80f9195e27644ed80d7075637d2191c1dd012201948fa87ef249e030c3a688110fea1d2441887e30e8e20bc39781930dce1b941918441224245a43c483ab1956474c65747898dca1b9c890844100e60774048924d243e46ec1768788a49b39f407c930ca43f01cc0ee87ef03261aa4350859d0a3a487c235924ca43f064c04892cea2d30774048806501861d2441887e30f0e1dac0c9921f0526458a191d24f03261b9c35486a10dca184498391690bfe270c6ae8ca91ac60eac37c865f1cfa0c8c6af51698e9220c43c3876b03ba064c048921f01f20eac106819903360a3c8b480ff0546381c0d891671bd91fbe37282f30fdd47d6268924f23ea133492851f583261b9c35486a1088218448fa8e6d1cde4c4e37c85f71ac547d60ee809100ca030c3a5881f0efe035406781930dce1b9498985ff1952358c1d583c90df239f48fa8250a6270774048806501861d2441887e30f0e1dac0c98eb3243e132c666829385261242988c7d3261f20c43f1530d81360bb406b52cfa59e1242985c0f501ad4c2629c8152a60f1b9c35486a10dca3aac75686110df2358c6578d6913b219741d58d6d1cf20c8e1768322a60b01940618747105e1cbc03e800323010c8e372809b053a0c8c06b530381ea081224ac4951ce9167637c859ca4a3035406781930dce1aa435086e51d563ab430886f9195e35a46b183ab0cba39e49288d6ca603397c6e88ddaa5ff378c6e88e74a5fb07740c980910022100c0cd83ab23cd4bee0809274a35b3a8417f86e70dda1ba42dc91aca5f3030c8e38144a5ef1b9c97952f5888248aa914c6a90d421b9416b9228a5e716e472252f18316074c8f28e4525df0de41e852ed85e249fa975c6e70b714ba637386e525cf027425352e58f3e035a667d20f19a61984667520fa41e332216fc2df05d23982971c3670c5630ba970c07105de035a8f5c6e723d5375e37385b91c7e37446eb52df9cfe37446f652cb8d521a8437292caa5bb0bf492d52db85fa478a96cc6ed0dce1ba496bc5b907ed4b5637384bd25154b4e37392d10b5a14c4756529780ca4a5a3a7c1dd01221d3a968c4d909ba3ab2967c065000a01f292bd10124ad4b362fd91daa5970bcc91452c98dce122c1e186ed0dd246ec2638e7f24b616e417983f6a58f1354962c6e725154b0637392c11cd1399e04d874910621c543a3882f0e5e024403286e50542081c1088e4f007a005403e80ff08de37dc28c8e66a5871b9c960c4d9257f14c42d6520180ca480295dc2eb0122077403280c30e96207c3ea86e71cf6397c95f8e790a7a136495d8e10a57f019437384030bfe114428e92bd899e16b20c9d2b703254aee2d6810106ce4ae628e847aa56f1b9c95ac4cf2515487e3a5881f0efe1d1c417872f1cfe026c41f8e6f0786493c03286e5243e0bb4104922f0542092c0ad8025005e0d8c1b381511c413a9622084bf1d494ace16e82e71cc14a9e17c923ca51b1b9c26e928b8b6a16a28f3c4411d4b4a5473d474f82020d9c23d41938dce1b940c9856b254e4484755874f1d4a113c74f926903a6479a934ceb324d20b94263809100ca0834900c5ff2301113e752809103ba0eac2274ea581b64a32227ceb305ca1b9437391211d56131c03280c30e8e20bc39d844f1d1612b49568dea889f1b9437391211d4a3acc75584c705ca01940618747105e1cbc3a5881f0faa1dfc227895b85de49fa227ceb305ca3aac26380650d521a847368611041a17fc128895b089a113c1b18367000a147470f807b02b6055a3a7c1930ad63acc37286e7254e448475584c7013a024473e883f1cda0ba42ff928b0e9e3a7c0ee9200a51715ac73e92a701c64a2c1768e8aa4033a9437286e7224248047554ea58dca1b9c8908eab08de12a475252b19cda3acc35486a10dca3aac30892af8bfe331a6e8c2ed1ba149a6736926911c51d3e04880650dca026c41f82f7231e39b415083d105460ba4103836304961e0c3bd87f7105e1d3c3cc80c3060a074c74583df1c954ab615392aca4ff027437386e5099603e493f84a696631b9432f8661241e063c5984ea1831a3a82936c0651d5a49b4753528b813a1b9406c80db25160a8401291bca55b)) (q (ReplayFast.packedGroup 6 0x1be44ed928901ad46be04d80c30e8e20bc3cc86e52302081c73bc29f05460c12733c09b05161b949204789990202440328c5b249e030c3a5881f0efe1d2441887870ed61d1c417872f051611043c48e67075639949238ea09ccf1a8435486110326024437386e5195632bc4a8819b033232a400780ff034e198c1478e0724da0a8c153805d1bda393e07680b88f131a8462d86a9088218449278c810516064c04880650dce1b943c48e651cea3a8404d85ff1aba46046b182070cbe2d9e14f82a306111e260c98c5b0d421aa4220861119020244032924f01861b9c3c48e6f1cbe2d9c96293131cd92d9e06a84cb1cce100c735478998b632040488065249e030c3a3882f0f320a2c93586a10d52110430881930dce1b943c485ff16ce19a23c4c1930882024403280c30e9220c43f18747105e1cbc93684a90f123ac262dcc81064602440328c5b1cee481c0618747105e1cbc7278e9b1cca083494b90f524923a62727c09100ca030c3a488310f0e1dac268828b03261b9c1d589510336066400781a7051e0a8c15382a51c9e368e03280c30e8e20bc3cc86e5252e368a73bc4d1064639dc9538e749cef320462d84d105160c8c048806505ba030c3a3882f0f324a9c8dd8e5f24d6024403280c30e9220c43f184d103261b9433c91c9252d32060ee81d325ee125262dcc5b0646481c14581930122019437380c30e9220c43b58787190239941d589510336066400781a7051e0a8c15382a51c9f376c9018e4e99031d2c40f877f00ca4b3262dc4410516064c048806509a24a549148e7503ba030c62d874908de20c473b876b0fc612a497e849123cd0a2e191828b1902001a740c2f72479320614583c30646024403286e50cb6134417f923d07a21a0c73883630bea32049498e61235a0b8474581df101d320617f84d10dca1a0c1e886a90d421104306836f1d010a2e19181930122019474181dd05163a3417580c30e9220c43b587870fc6320474391ef235e31b49418e70a35f13347418e8d03261ba437591af1d16498e37c86930dce1b946b486a90d423a166b6865d1bc318246b14c8186463a0c0ee809100ca0a2c74682eb01861d2441887e303261b9c6408c6d1ce20b7c95a844e99034adc6f0428b86463a0c0ee84d1190231b417e92931ce211c41454c818646134474181dd0326024403292b301861d24418876b0f0e1f8c64091ef254e0a4c7384c8186463a0c0ee81930122110494a8e7119020a2c0cd846f01fe3a1428c8dfaa4a70eac1b38c26a3df1b9c37291eea487147429c874f1c410016048806501861d2441887e3032600142485241853a0a8c048921f80ca45ba8d7c6e7257d2d9e5b38d5c9bc3110435086a90c221b9c7418e611d1a3a2c37c85ff1ac50a2e04880650646481c061874b103e1f543a488310ed61d1c417872f0502064c3738c81129a066c07d801100020404225807b0516384a62dc09100ca030c3a3882f0f321b9472f8de126092e9674585231c25256e2208e7d1cf6384420191af0a461d8c3ed844a8cd31b9c3728d6d1aca198c6af42df9d0634ac74640afa49e0b7c0574667a44a0b84730432383261b9c3728303064601c463682ef0cce12f4334929312b63a8407c80d713b619944e6495ba2ca064c96a8e468cd312f4177844124fe1fbc8be466786460bbc33381dd25e20f7c97584948ccf0c8c1778c6d00e20c0c0c9818b0dda1b9c372866712b60f7c1e8836306f22e94949818d0cd203e493f80d7012e27340e6862b111e39240d58de88cd338fc70880f902c2040406b8669012e06ac6ee4ba5812201946668d2705ca030c3a5881f0eba13345d2495b8cce0c8c1778c6d00e20c0c0c98e912526474c4ad8c5b1d4d474e75080f924fe474c06b4c5b8dce316a753c6e71cfe39d437c80f913b6035a748c4cf09a233346938e151a56391a70ac4cd1d3534ae37383ab0df232ba693c4d1099a3ab2666c4cd1cf1199e19182ef18da064c66683d106c60de469587ef031a349c33392c51d2134ae666832305de0f441bc836318da064c268818d1a4e199c2678e908ccf110435086ab0b1214fc3334d27999a0c8c17783d106f231b40c9809100ca384493f82e51c3a030c749930f0e91199e04886e70dca04042918d271a56199c23d4ccd86460bbc63681930122019466687ef1c2a030c3a488310fc63a9c0488065064631b41778ccd0fde3854061807103261b9c90f8c5b8756254462d4ccd864631b40488065199a134470a80c32482133c74f52418e9220c43f184d1064631b4267844e999b0c8c1778c6d0326024403284d11c2a030c3a488310fc63334753ce751d4249fc7498e9c999b024403280c30e9220c43f1876b03261b9c90f83ab195e49bc0cd86f91d4e004425484911999487e3a488310fc60c8c1778c6d0326024493f91f58f1239ea8e9d1691d39256e63681930dce1b9472385ad25a6256c8bd83ab195618ac9618ea8a2f714c473c4e478dce1b947558e7d1d6644841d592431d5d113e0c980911d6639f42278e931d5d2e9670d8ba51c8d3a4e20184969d2349a473e4e439d364a0475047898806124224ac1dd03be3a7a191c6ad0d420c8c17883d107b20e1424a878905e206348b284c324fe45f429e8eae892b0c8c17883d90f3e064c37386e5092a390c07c927f0fde035c735818d0136) (q (ReplayFast.packedGroup 6 0x1dc00792a5012e39c441f86a90d42182203bc193000a036c00780e10d521a8496f8dd725fe01dc0388c6d05de39f493f8ea7099a3a4430385f7249501de00280db260203846eb800f25be064c06c86e70d521a843728077017a4c1c039924d0df235a44ed80d7062a3a1205ec6e70d521a8422085ff0c22270c6b186f9249901de0c9800f0d521a84266861124a217fc23886e70dca35746b18cef0cbe139c334400f800a038c06c81930dda1b9c37484d10fde003c9528e83012e0eac4a680d705fa398403b8e870182309c1f98717226501de26887ef000a038c06c92a5012e1b9c0c9800f1d060eac4a680d705fa39842568e89017a02ec04880650dda1ba420180c1184e0fcc89983a302ae29ec0a8851d00ee03ec225819b23561f4a060c4d10fde0014071800f1d060eac0c986e701b24a9404b894d01ae0bf42cc400586460c2c003830b000a12f419186e50cb60bfc1e886830cfe0d8c342828b24b6096c1e180c1235a164c33287131cd9199603291188b273a242608e8a85170bfc32d83c30516496c73d84c1235a39f2185c0050646064c37686e70dd21b94185859322ca1fd41d58cab195e199496b8eb28feb00142c9916525aa3a7a2c9c30b000a12f42c9807125b60bf492d87f51d3612fc74e47f58dca12f433f81930dce0eac4a8929e8b27001425e86e70fea164c92a8e9f257e3a6a2c9c3230dda1b9c37492d70b261b9c0c9830b075625343fa83230dda1ba47368eab0b32309c1b383f31c3e1c5e1d1853902ad166635686a11469164e0c9832306161c5c3fa83ab0b260a0437686e70dd6467425682a705a22d922c9c30b0756064c3738caf000a164c652859919361304389894d06461bb43748ea9104a309c1b383f307ee07fc100839b228a2bbc53d8bc902a2046c0818e02904b1ab4350853907111fd638b830b000a12f437384c50fea4a2c74f47f5800a131425f832303260eac96a82810dda1b9c3758eaf095a0b446f58789854e2d9238bc323000a1bb437386e90e2e47bc26092d71d151c5e0028323097e131474492c71d150c2e00284bd06461bb437386e90616459424b84c709864b5c2cec6e70dca477224bc6e725163aca227c39707010c2e0028323051639d418591bb09824a3473e430b898a3a949648e7c851712f4953400fa54e39c2002c323000a001c00286e505fe0f44268868304b61b9400282ff06460a2c00782d90616134433f86850cb60f0c0488065235a39b40ef916c86170a2c00782d9000a0bfc1e8836300ca1b948b9877b105e1e6418583018d0a0666268867e801f001417f83d106c60c8c03284d124b63a0400791e306f24b1473c847112b5003e1458323000a0bfc2688e810dca1a0c2fa925b1cf60f441b1865b078602440c580650d521a8472f91ad0c1a489440791fd2389001614583230326024403286e70dca32040028c6d24b2030c3a488310ed61e1c3f18301092e113c72192591902024437386e5075632ac4a8819b0332003c07f8101034e0a3c15182a7054a467438b92851a5618ac723853d1d51113e24b830119020244032828b06460014636925901861d2441887e30e8e20bc39d8193089e3a847498e9d095a4ab46f1444f892e0c04640809100ca0a2c191800518da4964061874b103e1f543a488310fc61e1c3b581930dce1b941d58cab195e25440cd81990022003c07f81a7051e0a8c15382a50b3a1c5c6958663089e114428e85ac8e2f381c6f68e5d00b6393a2cec6e703260eac4a88caf0122032c26784cb089e49c437c80b91c0e016c72e449786023204048806505160c8c0028c6d24b2030c3a688110fea064c37386e90dd639fc73a8e73092e3a442ce85ad1c8e1be434986871ad9167673f81930a3a45ec2ce8e46892f125c0028c6d1cea0c0473f8c8101220194145832324b2030c3a688110fea1d2441887e30ed601c40c9818b0dda1b9c374871707ee16e4412844f02e64aac2ce471798da0244373836306e64a3c70885ad02024ae224bc00518da3204048806505160c8c92c80c30e9220c43f18193099647d2180cc81012201941458323000a31b492c80c30e9220c43c3876b0dca0bf4180849709a21a0c96d85f524ca3a6a24bc2fd00e2064c04886e70dca0eac4a8819b001e0a3c15384d124b61a0c06b929b0bea03b496d92a91bcd0c0617e8c6d0dca134434192db0bea499473c400599020a2c0c9809100ca1b9c3728c5b249e030c3a387490e9620bc418881f0e5e1e643b587870fc61dfc3c4800506023a6c7328ea122423a748ed84970bea100487a8e988603064c9278c8101221b9c37283ab1956066c007828f054e467418087171cdd0c06640809103260eac0cd800101f61b9c4a68caf00ca45cc8ed807906c6458c0ad8151250d00163c48c810122019462d924f01861d2441887e303261b9c37280051d3639948908e9d060243d474c840109210c06061874910621f8c2fa91c9230100163c48c5b0646064c37486eb000a39bc96092631cd900163c48c810122019462d924f01861d1c417879905160c8c0c986e70dd21bac37283011cce46bc06880d50bea00148b18d690cba1a4c6b651638cc20c2a002c09100ca030c3a3882f0e5e458c756800500fa11ac921846686031e2462d832303261bb437386e9060239fc8dd8e791d22122c03992bb1c8e) (ReplayFast.packedGroup 6 0x1b9c0d2802f01f604143a9844122fa019418887170fea024c92b47538dca0354150895a8e6f11048be80050dce38e471a8e27144617fc04a80051c56038c9324713800a1b9c26887530e2601c417e92db1c6602648cf81a501ae04146eb47138ea6134403b8d6523d232bc389807725b11c4e03b84d10ea6359404c91e9233e316c37381a5004604146f382f92566019439b8e5f239e383c6fb8e6d0126057c389916a8e6f01dc26887531aca02648f4919f18b61b9c0d28023020a379c17c80312566368c5c58df50e6e33326fac47d08c51cde106809300ca17d494b91db09821e0c70f8e050fee0d9c0af87369bcf375c06b4b8b9c362e2c7004dd78dda375a6d1cdf9171638426b2d2b3000a1b9c71a8e331c4e4afc00292a71c52083404a8e2b01c6003c71b91d51b451d4e26886ed0dce1d4c04c919f034a008c0828d6505fa035c6ebc0f701da07426b2c4d10ea647a4657807718b61b9c04c81a5020a4acc97a82f90622349e7358ccd9c3a380c5c5c36702be2e2a657c0050dce07840eb800f23c2382a62dc0e101c647b49524311880612fc04a92b30dce02640d2810501f647a403280c30e8e1d243a5882f1062207c39787150eba1dfc1888c5b03d7383c6fb81eb24ed316e3738099034a041407d91e900ca083400a803b1bde0d9c8b943118dce02640d2810523d237e470883111cbd1d4e2688077000a1b9c3728e2b1c6a0b7404a875305fa1a0c2fa92a91447075c00785b91c451d4e03b80051c561bb437386e90ea616a42db83f68ea70014713809505ba003c9508e368b27481c92c8e708623057c3904077800a047437386e503260c447178ea10132069401880770c560c6e8c28e9c80ef0c4403b82ed1ce90c460c98593062231b417780eb18b50c462c980050dce1b945118311013a44842538e3300620692188ca230326493c2c98005023a019437386ad0d420c6c04c91e9233e06940758389034e03ec08282ed062216b428e8c81195e18ac7358e1d1c060d9c01d815f028e1d644178753023d32be8f48e7b1c22078451a4c8180ca388473f8e6f03c20d9c8c689c286230bb43738099034a041407d91e9000a0474032800f0fea28d48dd859d1cd63874701820d0df20d9c0af8c3502860a243af8b5f10220c443c08c850cba094251ac6e70132069408280fb23d2001408e8065012a130c3158e5f1bf238440af836702861d7c408874d0186038406d8e3f232e37723fac005001e1b9c04c81a5020a03ec8f480651cfe3acc4e1809322ca1d7c408874d0fea030a18dc0050dca38cc4e4807301360bb414e831b01ad288e2c986e725161a840c986a9088218449278593000a019437386e5001e288c245809d094e00c41fe840922aa38c471c8e37241211bc26386f9089a28943ea881f0e96030c06d84ad1ba9288e35081930d521104308924f0b26001408e86ad0d5645f451191e901d60e2429f82ed0e2e024c640862b22023abc70e86f9146932063738099034a03ec8f48005001e38849488e6f06ce11ec3fac0e101b61fd2511c6a10d52110430880051c72389c71b89c901f21be42ff809b05da288c06b40eb8dda1b9c07549c9800a49ca2c9c005023a03544e48c6d0b263204693459381aa034c0c98c6d18b647a437380cf034a00bc2c986a90d4211043034c9b9c22497c71f4c5b800a047471c927f2415272600284cf01aa033c08e86e70dca27246938c5b034a00bc1508c81999a18ac93f84cd1d51316e2668e329393035493f89c8946b148c6a049c9800a003c0c9924f01aa033c08e86e70d5a1a8437289c923d206941c4802f01f60414150895b01c2036c38b87f50c5639248cb8de88e2f1a8435484410c2239f43f78716939312f406a80cf000a04743728e391c4e38d490580951ba20a846ea820701b648024adc4bd000a0474032895b0126030c3a5881f0eba270c3158e6b1c3a209470149c380ca388470388251cdd256e25e80d5019e019403a80d91cbe384404a83670186471c71e494d83c2388470e883f8c563842412c3671c311fd672691971bd91fbe73f85ff1cbd1c5e73f8e5f1c221be41b38c7a8b33148c93b45938d5a1a8412f826707050c8e1738e5e81d702648cf81a50046041407580d685bf00ec07ac15f00f103ae07580f503a1079638f872e832713443f74077800a1b9c3728e2f1cea026403b40d9800a1b9c3728e351cf601de8fb81a4801f07840f28e1f23d238da002c00501b20384071800f00ee4a947208097000e030617f84d107b64b9203bc00f000a03846fa400f800a038c0708193001e01dc06091eb05be3a2a060c0770326003c37386a90d421b94060807105de49fc1918ea123a63a742668e150c56181c2fb8d5c864701dc1d58193000a003c06c80c10dce254497084cd0d521a8437486eb04c2099c2f686070dc6329c65486151959030603b8193000a036c00780d90dce1aa435086e50182378c7508097095a3a743158d6913920c2c26680d7062a359433091c08617399475086e70d521a8437286111d3617fc6ae40c18dce001406c819300ee0eac4a8894d001e0a04060828b8626035a060c6e7195e1b9465586a90d42133474886111952198c05ec5fb1cdd01de0c9800501c6003c07086e700ee4a948f58e831d1a39c404b8e8b107e1be473080bd0bf2358a05ec00501c6))))) (q (q (q (ReplayFast.packedGroup 6 0x4b7447141eb80ee03040d080af05f60f441bc836318da027437383df03d6467c0d2849701d6069c07d84d719360b940c641eb818201dc0d083a9015d068603b831125da316a057c0c1013a1b9c37280f50342069401884a701aa12f426b80af05bd068606080d981ea01dc0028e271c560b6c0f58006818301dc002811d0dce093c63682fb07a20d8c1bc80c1253a0c4404c919f034a316c0d380fb07be064c64d862b0319030603b824f05f60f441bc836f18da1bb437480d9078e02648cf81a111c60fec0fe80c083431b9c1e38099034a03ec8cf81a700ee486c1e88363000a047403a86ed07be06844b08c9b03a20a3414280b714ad0f1e00289c91c520b640c98e2a81b301dc12782fb07a20dbc03880650dda1b9c37484450132467c0d2921b01f6125c1fd81fd01ae12f41e380c30126025406c43c780ee0bec1e8836f06c601943a5881f0eba0f1c5d48142878f01dc17d83d106de00141e344978dce02640d280fb233e069c03b921b05f60f441bc836318da01c403283df01d6068464d80cb097a024c8d180c31be600ec8b8444580ee093c1d4c2fb07a20dbc0028e2c849f01dc35686a1049e0c448f48c5b063743ec1ec83848623038c0708077000a235c711424f80ee1b9c35686a10dca093c16b83d106c60c4404c91e9233e069488d8385034e00bc07d83d90542199c64d431180ee001471382db172e38aa127c0f500ee001c18884bd0dce093c04c81a50046467c03b921b05fe379a188c077049e48c416fc6e70132069407d802f233e069c8f4807700ca1b941e8911b05420d8c0d08c9b0126030c3a3874b105e207c3b8875d03e2050c705424f81ea01dc1e180051c5638d4713824f0982130c8d68e36849f001471a809500ee019406191510e962724714881f05fe1dfc90683d081eb01dc00286ad0d420bc41e883d907520e1203bc0050dce1b9407a8e2f01320694018831b000a03d42228e2f0dce02640d281051bfe057c03b8c5b2476047404a824f1cca31b473a85930c563a8416f921503c607549798e9e85bf12f425f92db1d35093e04a800501ea111471786e7013206940828dff02be467c0d3807718b648ec390873110621cf412781d51c8a465c0528de2849f01dc07a8e83000a111471786e7013206940828dff02be316c390872f105e1d643a382db012a03ec03280c3028a12f4260851d0b5a3a7a07ac077000a1b9c07a824f00e231b42c992dd05be1b943739121013a001418891871c650c4637286e7013a0c448c3800500ca1b9c7158e09237e38e407184c701861d2c40f87d509964ba41fe84091c6211bc225851d0a4616b471b4311800a01948f48e2b237e38e407184c701861d1c3a5882f103e1cbc3ea84cb25d200c41fe84091c6200fc237921c849f1b9c07a8005049e0b7e00784d50b5a14d4657424f80ee4acc37286e701ea448404e848b000a093c8f78e331cd2038c8f481a5020a2e2a127c07701ea1b94373809d230e4acc0f5848b000a019471c8e2b1c4e482426380e309964ba42048e3108de4c148e1800b049907ae37286e72242001403284d725324ba4018840922aa38c47158e331c4e38a401f846f01c601f4397882f0ef64b3207ac005023a1c4c07a8c6d139247a44a6871301ea31b44e486e701320694082807718b647a48d081eb00ca093c7548e1d1c0639ec01d815f012645c406184bd22ca4afc757424f8e2603d463689c90dce02640d2810500ee316c8f491a100ca025412780c3097a45f426084c3257e3aca127c005023a31b438b80650e8e20bc397824f0c560b7c6fc424f8e8e20bc397806505be381a07ac1eb0e2601dc00286e7249e0c448f480f503c2075c00785b91c1503d603b871303d6493c18886e7013206940828c5b23d2349c389924f00ee07ac188809923d2316c37381a5005e03ec08287530b3203d426084c3092d03d65df80950dce02640d2810501f6316c8f4806501861d1c3a5882f103e1cbc3ae89c30e6e093c8e78e0f01ea37da127c09500ca030c3a5881f0efe1d1c41787990e760a8c002811d060e19748c0824f000608241b380a71c1a0afc6e9473780ca384c6fd88251cc116663738099034a041407d91e9146a3202188c0051c7227247158e351c66389c04a84c306220784007853d1c110c46071809b000a047403286e501861d1c3a5882f103e1cbc3cc877f062238241b3880f049619741038b668623038c04d86e5062200bc73b431180e6026c0028065062248bc03c8e25006e00fc1088035080e38c2188c07302b64c220f5c71300ee001408e81eb18da27248f48c5b129a1b9c8d092b513921b9c04c81a5020a03ec8f4844122fa001408e806506220254061874b103e1d7438b85990c564a4493b8e068b3301946fc85991cf91c5e41f8e208623019473d8e1d1c063abc049815f0a464be20f5c71300ee0014927873723d207ac00784cf195d07ae03b8713249e1cdc3738099034a041407d802f23d2316c3a9928b0e26493c03b8737013247a462d86e7034a00bc07d81050ea611048be80650fea030c3a5881f0eba07ac3898077249e1cdc8f487f50dce02640d280fb0d5a1a841c48c5b088245f41888717177e0a8c90f47f58d561a84220853f0d52184404a8eb11c3a3abc880852313451c5e74491331c262e9404a847a86231cdc04c91e918b6) (ReplayFast.packedGroup 6 0x1aa435086e90dd61a4c30486870cd107ae73292b71c8a074c0488e9f0982134495384d11d06039403482db01861d2c40f877f1cea45b416d80690dca1a1433c85f523b5000637381a10b7200020b9c4d90c21000600080370d521a8437486eb02e639ac7448eb11d5e1be434986090d0e17e46d341738dd200dc37683f30342000435486a10dd605cc0f58e6d0d26182414741eb82e607ac35486a10dd21bac1c886930c121a1c2fc8bcf241d0a4e15580df22dd0a3e37386e50ae61be43348d69051b19746b1417383d64acc0ee8091000a373c759827122ca05cc6f6804d000a44146e741739cba037c155817283d73a3474585730df23a3473086e70d521a842fc8de083370a945b241738e2239ba07dc62b1d650366034824c800300dc37686eb0dca000404d82f9053a0a84012821105aa06840749226800300dc95981dd012200047358e7b00d208341d5819101b200146e5804d000a44146e540d99cf63a2437686e70dd60b446f482a701be2d941478b6b0f0e20c43a480c30b2e16e47574001806e1b9c0d085b900020a340f5919501b103d6888851a81b31b9c2dc80372566077404880051b7a036487c8dcd041a28e426080f502e620c43e2806f0756077404880050d521bac1e6836302a200bc00d80fb03361dbc408878b051e0a8c1528dbb096a0e6c2f5824483d70eac01b92b303ba024437686e70dd61b94168829303d60a9c06f8b6511722da42b9848d1cda030c106878c8527001437390f90f1236c2146c3ab0dce16e400286ed0dd637047458573147209c41668e5316ca0aa48ca8dde800303dc37385b909a24acc0ee80050d521a843728dbf1ce2397c73e806d00d213042b98a3903060004026808b08fe18342758678800300146df818301ee02446ee80df01861d1c3a4882f10621cec3b58001050b16f4102400181be02440d3819704e200045d180a2849f13748f041eb8dda1bac16886e71bbe37ac2b98b65174609c451c41a1806e064637686e907ed02f606e9218806f00dc372809b05da0c6414e40af81f24662050cd8b014d00de35486a10dca00dc050927303ba076c24a8e9d1cca39d47508e170a7a18ac3088e9b061617fc0c88cc6814302bc71781e1001e028470440af83ba076c24a8e17014314f40604037a37e0014057819324e6068405e80eb0d5a1a841c480bf0dce1b941d580371cd638747588069041a04041b38c35185e1be43318eaf04a213642d687830a3a1fdc3b08148806f0eac22086ad0d420e2405f86e70dca07ac07880370ade32ac38b862b06ce39ba01bc3ab0dce1b9448d891d184e30bc24685730e2e18ac24781011cde3acc968820d0b5a14743a781490ebe1d74408881f0e3a1e2c3b68015051e065401b80a10546069c05c8dec817b001405e80eb81d6371205ec6a103261aa430881a124e61ab40578389075602f47358e1d1d6244041b38c2c817b06840c9927307561ab435080af071202f40f584cf0dda1b9c37485a90b6e09cc1fa41eb800a1b946de8db525c6373a0d0c19324e61ab435080af071202fc00286e71b7e39d473d8e5f1c2239fc034810106ce068422081eb09b216b428e81490ebe20443c0826f1ca2082412541eb8dce39f493c86f918c1068637386a90d4239e430887ef0ade3162075c2731d1d036635686a1071200143738dbd1b6a371487c9252815f03ac057927303d6093c14280d90a72068206cc0eb015e49cc12782850a7a11040f580f100de1b9c372828d1d3a391493d8ea122d218ac06b847f02da036458c81ab1bc50a3629e844124e60a3414992450b390a4e1d586e70dca499a146c3ab0a7a1104078806f0dce393493e895101ae11fc0b680d915de06ac6f6428583d603c4373828d1d3a3a6c5c48573050a3a7a146c6a10d521844078806f07560a347358ea91d6217fc907895f062d0a3637380bd050b14d42d640bd87561b9405e862b19a61be495840bd8d421aa43088ead1d6615cc05e424f81d602bc26784cd049e3a747578eb107561be491a424f849e3a7c75983ab0c564ac2127c6a10d5218442b98e91017a0c2c3158ea0817b1b9c1d58d2b017a32a20f5c0050dce1aa435086e51b7a37146e58dcf075618ac65590f90a7a18449578dc8834305c403786ad0d42055c139838081eb1f8c3c3876b0ae600141498dc481d700146df82731ce50366078816d061a484205fc0bf05c60b8473240bf864639d2057c2f30dca0c9c03bc33b0cf5001603b80af017e0bec1e8836306f2001406c83df23ca068426a80ea81b3001405f824f00ed001603b80d923ae02fc03b800511c6036404c82fb00e2467c37486ed07a20dbc1fd81fd01ae13741bc80af1c26078c745400581b201dc05f82fb07a20de41b18c6d07be03ac00281a109ba063206cc077075202fe03b86e70dca02fc04e80d923d2069401884a701aa13541e8911b06c6068206cc0d9017f02fc07a807703d6001a002c0af000a04748ef862b23e507ae03b91e901ea0f0c32d82ff07a2446c1b191ad03431b9c04c81a501f6467c0d391e9015e068492f81e31c95068670581d91c3d02fe07a80af017602fc03b800500ca1b947138e2b0342026c8c782f705420a8c1e8820722f1068600280af017602fc03b86e5139238a417f83d106c60c0433240c189ba4b2a057c0770182068405781eb049f)) (q (ReplayFast.packedGroup 6 0xe1c0a947538e624884052474f87220dfa3a6c73f01490e1e36b838086ff0dfc353838680130254004474b811e4742050c08f01411d2603491808e8f0254954474380d6470a39ec4c122ed06860ea81a08e6f075493a4723800a43e203ec06500f901e6032807880ff019403f407b80ca01ea0cac0910329029e04780a68153023c05441978122065a226c06b0899124e04a8492889701ac225445180d61142128c06904a105260338148828b019c0a2414780ce051a0a1c0670285124604a8490814b023c0524721904e1da238ec8270f651c6e41387fe8e3320cc3c84581903e160238bc81f10051c5640f87568e2720bc92e4711905e1f8237bc7c90f851a7e3e487ac8cd31f243cb46678ff61fe2332c7fb0fe119163fd87ec8c8720544054641902a1f7a2c9c8370b2518fe41b88048c7b1f1c3e745b98fee204a2cec8110eed15fe418857e8b3320c43e64597903a1a7a2c9c8170d3d005639180148b031c6400a457f8e2a00522bec09b224915ee02d9122857b026c15e457980e643ba29ec0f321d9129e372863e84bf01c412f42a181360a8214cc09b05310a6e04d829a853b026c14e44978136439214fc09b053d1256373857a891f1b94321448d8dce15f2234c6e70afd119e373857888c701cc231415780de055a0acc06f02b1022e036808a8173025c05c415580de05520a9c06f02a51196372864088c31b9432244458dca18f20cfc099033d068e04c81a287f31b9c2c043f180e611921e6c07308cd0f1e0398460801f122c00743a9881e442219dc05321e10c8e03890d4863700146e64317800a372a188c0051b910c2e0028dc6860300146e042e5800a36fa171c0051b790b7e0028dba852700146dc428d800a36d2133c0051b6d093e25b86f4849b0bfc913424b8caa1bd2113c06f02d6466a0a8c06f02a107c62ed803483d70acc0ebc7a9034b20543ca4193896e16fa0c8c3ed0dea19541cd824483071c3c88b416d877a196416640fb81f606ac0d48f5a81f73dec0d78fce81871c3c1dc84f481830ee416640bf8b6e0812057c07308d1028e37b86dc80ef16a42d5850b0afd00de1fc86f107e1003e00086ad0d42003c8f4831a801f000417883d10002003c18c918e801f00dc00086a10d5a003c1c283df0dda1aa405781cd0146047403b853d018218440c683270dce1b9406180bf0dca063c59d8b31166d02fe3728cce80ef047417886e70d521a84372832704de01dc304818d017e15cc061cd690cd219846ae40bf9cda39f46f58e5b05c20aa42fc91fa815f03c400086a10d5a0e143cf82f1012e035c18c921109be05b2051c0010d421ab400783850f3e0f7c17886ed0d520734051853d018218440c692730c56397c71f8ddd1cf206ac2ff889d015d028e051819324e5028e00082f10d421b9c35480a3064e01dc304818d0cd2197c14640a38ae6064c07d40378336003e1ec8001801e28e4007800123d2001401b8dcb1d3a3a2470e826b04e24acc0338e6b1cb20d9c104824b0f061fdc3a180bf232e467c6f481a7011e037c1558043014502fe0078190806f062c08e91e901321bb435686a10dd60254061826b04e20e2401b8191232e060c8cf82d5034e06d45df80bf034a075c5d181ff0e36025437381e103d645bc25e84c1091a16a4736836716a507ae35486eb0bda037c6ed8dd906ce0a3c5aa85e51bc9075e05f8037012a39846fd8ddf1ca639c489980470552082412587830fee1d0c05441a5806e383c7098e0d1ba637bc5d1820901be0104051873f0e7a207c41887790efe1e6c113824d0c260c1a061c0051b8a370406182dd0349030e04a919f036a069c8cb91e9000a1b9c6e08db51b3e36c46d982dd00ce078402081d701461cf44188749018613042dc8dcc83af001415182a7177e36fa0d2d1e9000a37045658db51b72078490d8db301fa057400291e91b6a019c04a86e7233e069c0f887750eee207c408875d0e9a0514061851d097a13042d68dcc834303f40ae8142801f0014007826704d2370a07dc0fb1cf903ae04c80ae801f000400780990dce069401781a10036062c08e80eb220a066a075c27301d506863728962833700146e140eb800a372c6df862b0326373a007c00501d6000400782730dda1ba41fa40778dca01da01bc06700d2383a007c18b023a00146de8dcb1b7201a4173809503ae064c6e784c30c5636fc5df8c1b1ba20a8c6dd8db101ba010c0504001800a00040078db704d638b2007c001000a00dc00086ed0dd20684007826b07e5003e0f583ab0342003c0008c6d000a093c0cd82631b85066e0028dc10dda1b9c3758dbb059a066a127c00521fd07ae0008c6d000a36fc1358e7283430004134800504ce370a01bcdc504d63a3a007c6e90dda0fdc0008005006e0004002800f032600041348c6d000a1b9c3728dcf1b7e18ac1d59260806f09a46e2400f84d2372a000c6e7034216e40d080011c6a025401b8e271c5638dc8ea8e2f001e00146db806925661bb437483f304e2389414991951ba9000601b86e700023a740f585b905be1b9c1278e9f0ae63a3c0028dc501de01b435486eb0dca060c138828f1d3217c4171809b05f24a54150847f003a022a171ce571d061bb437386eb1cea0b3415285e5170d0a3e02990f283d7000401b8e9d03d615bc14742df9d3e15cc147cea11d06) (q (ReplayFast.packedGroup 6 0x27404c8d6503fe27d42c18dc69b83025c04c8dc1115a0eec1cd89151b9237144708dc3013a025c04d80991b960894507878d14660a247b782ab207d372e04b809b01323db481882a7206537261cd891512820ccc04e8019013600ac11187e90f461c941d98dbf11c20914144878d1465371e3f089d69b8b0eec04b809b01320b2c6e1c3e9039937066e08dc3034e025c0148019013602641d1839b10de04ec48a811b1e9e3eec1548fbc9b87069c04b80290032026c04c83a304da0e6c437813b122a046c7a78fbf054e3ef26e0c8e1012e026c6e088e10772025c04d826d0cb20b426e0c319059536fe32c83b9012e026c4164dbd8ca60b426ddc289076618bc6dcc6430f7d36de04b809b01323dbc81581b31f7936d64ed83c9124936ce01c880f897e203a6d8c18f139920b618c82d08e4f1c9c41d472b86d61cac4164da384de0fea6cfc09d0132142c2344d8b877607ec0e6475d8eba0daa6b4c1fb07e9359604b8099039935760148d2b82a2151c0ac4d278e4220ea468c3b911a1344610e821f0d6934262db85aa99a702542608712999f1b0437e4ccd89b60f32663c211053132be028808a9957188c30f8d109953186430e86151a11326e2e285e6990315cc2484c618ea601f262dd1930e82029262cc75f0e7d30d63b5873e985f19542f54bbf8afe1cc25d4c06725f1065607e81af03b6065475181449473017c01a4a2581de06140454a1f8bae286636a86b49427032c064867e93ff131c2fb844c93cf042c0ac496389a6258a4e2c33d077e0d724d1c6950df5240e1e4914a91af02dc0e848d186320fea44dc23306b520ce098839d06b9209e28584948f73197c37e46698cd2226c3dc8a1f0b0e154c4f346698cd227144d188d68cd31ee450f88330dce19a4412c7090de919a65d48a191066289404780930dde20944ff865714721924468880d0c86284c334883d0cbe0ac451287b9143e0c0c1d283f30dc60f0c35b86fc904b196446888270dde20cc3dc8a1f011e024c406866905660ac441282250606279c48181ff073e0fea5d4c8330dce1ee450f895d8e0a1e7a419c091012a023c04986f307820efc468890312ba0cc41d987bf034a190c1598223044a27fc41985ed1426170431949a38f72154c50f49878c8e1bd24b1c40f08c524be38286f48d3f1a7c1a648318946167a3dcca250f72208c89d47b98f7224bc4ff883112c6146c2178623130d258e5128091012a13f42828503138a268c2bac5950ae924be418896310461eec5df89e7125e226c2c28ba89837141428d492f925e257251cca25012a024c3278649147228625dfc831177d2f3e1ce836096d71ae42e784a308ce2dac2224bbf8b062ea64e28ba58a0a2e8e21c851a972f1b5c29f4b8b8e1a0c9c3494b89876e08ec1b0470b8e161bd25b5c65b0b121bea5b2c3b70de92d4e1db835c966f128c2344831944a1ae45a986dd11362cdc4e285050dce0254047809310461c643dd8807104e2d9437a883111a20acc1118b6b0946284c40b863313fe17045c3c4390be12dae59b89c516d311a45b3c105033d2d962c3870f13cd2d4e09b8903022e258c41187a50522257259bc117144a024404a85830b0a279c44d81371206258c41187a50f720d3c34e85750b2a15044d14b318f7a1e9c1484a578b12125251cca13146b197c3184a238b9e1112497ca250122024c1d9922d07620cc449783c312060e2c1df870f139307fc1fa49c38946119a4b1d13b14492586386832707f5256e41186dc929b1c3437a491b826a146a471c5d30ba200d246bc58313cd22e6251883f8a0a119a418c09101260ef4418435f826e0d7a41bc669056520ce2e785ec90632574481882f86620eca413c64b0caa284c4ff8817812a024c40b48258de6025404780930b0e226c32c864b0caa234450989ff0b8a18cc40686690566088c1128903026e207e1cd8360903b0c641f947858f0a1b7240bc5c50c650ed619983c9076901a617b83d0801701a43ec91ff2316481400580d8902b02542618712902744b41dd80d7012e0732408c40708f20f1a407c40308e2202e226880583ca01f2401c0670a461cf488781488fff175422247fb807e11bc22681e500f5168e2d187f98a16119a3fbc10b033d1fd632c84ba8fe3175433f47ef8222067a3f6c1e106ce050a2cfc50b0b3e119a3c6c6490f19044e0cf91910226119a3f1c0b703991e2e340878b0cfd07c62ee81f08fc3141423447df8bbe1ad23eac41308221ad2163d167058e0f9a3e7c3bf06b50f9e1f783e70de91f3626684628f93054c3e3c54301151f1635186e28f870cf41ad44818902022a1f1c3e30de91ece325848e8f13173c2f5469180721e22347c6910d1e1bd23d6c0db007201e23cfc6510de91e6e340867f0baa123a3ccc3ff08951e5e0a98031078d1e560f9837d814a48843b9437786fa0ddc35a479185fe440a3c6c5cf091d1e2e2ea860c8f131d4c03c478786620eb23c1c5fb1f491e0626683c688431664210477f805e09123bdc123045600d23bcc48f0b9e1774122447b86c611ea1eec3dd0de91dde1098244859f136c203846285970b3c37982ca8ee3192c37a476f85fe035a2cbc6450b2d1dae39980788ed31934168475f8e2a047a206c0f70409102e206840b0d691d763d787a28eb30eec0e6475781be010c155874a870f) (ReplayFast.packedGroup 6 0x167a45bc4a3097522ce2e685ea915f04940e844378782196405b82d0884f109c21b80349143430c79a846f218d222e786908508de421a442d07d211218ac84648018d9a167a34fc69f100122064408190847f025c04d8657047e0b4a440c09701360c6443bc23305950f1611983608323064443b89550b7222142c283c490ef160c1e2c7e112a106461e285530321118606780cd013a026c35186cd08c106461e2819110e737142dc858511590f160c883c510cf27d43f0858313ad21261558f8c878b010c1e2886710920eec0678097013602643f08545039a230c2d28f9f209a429c1d582a721760f7c85a484990ce0f1402187e10a8a222c0678099132a16944244867813a02642c4848d00861c241e286e30d9e26544cd858d13650f161e2858910ba027404c848c878b219c1e283bb0a3a010c3848d5d019e03341e885ab07ea07ec04d8099209a42ec1e483ab10e6050480848678a3a0f1402180cf019a02643f085a507a2217482690bb079236d40c788ae90bb21744dc859113b521762c5859513f521460a0901c9093063c826459f8e121b8a1e2c3c5032225040218dd510921c242dc8881031e167c45b48498fc224922cfc09d012e006404d809920823dcc14482a9126e40d43258b650ef106462cf819110921f84428885d0b0a26e43f0809d012e12ec277843910c7273c30f89c090bb167c0c8884910a216140c887e1137216f437986ef008603341e883f490a31f84448888f10a2010c04e809b0132192c4508289208215bc8524851813a025c27784bb114e10e430f8896909b08041fd48498b7224a435f85b90776025c04c81cf022e04dc8a488fa8323161c0c887e11092160c44748498fc2025c04c83bb039e045c09b858310ce23e2407c0970132362a230c48f08c2191c34047c7847617b22cfc7e1119216142c188770b722332021c3a51b82010c3e38dbf116e1f84464859f0b72160c466459f873622cc1d188490666167c43b47c780860e946e08097013622f4335896b0c3e0c644ac8765846e0b2a335c3b9012e026c1908dbc8c0b0cbc08d834e817f025c04c81ce80870e946e08043017e24722dcc3bb012e02646e940bf87460e6c42a88ed065e02fc442859f823648fc1a740bf91da0cbc04b80990776436441187a51b9a0d3a021c3a51b8237546ae8097013602641cd80bf077635941f483db03fe1f1c1e280430b3d0f1649481918fc2160c492404387360eec6b283e907b61f1c066809d012e023404d802b03220f1402185b905563d841b38f828b73402c1b3907a8087097c1358042878b025c04d909905563e3a021c5f503ba0f141e480431f263d847c58ebb00ce1d1c0718f910c0a3e5434385b8808717d4155804320163c6484e806701b6203c84d8605213e20542dc872f0c4a01f22dcc4c30cd616e43b2419187360eec6b283e907b61f1c066809d012e026c015819120de373c8008f7d20e641ac0ee83c504be09ac03380df0bea3c143a390710c0a41d4343881524250646151801900560eec0c88d648f8f0a8c04e80970032026c0158289109a0eac6f087c71bb1213614482a3013a006404d802b1bb6372c3e3c2450f1a24dc6d88908817f0e6c1d182a31baa357400c802b0f8e0fa41ed83e5017e21344288ddb0322372a428c029003204ec04b818f075621747ab82a71fbd21361f283db07d200a400c813b0546025c04d802b109a23a4428811b1ea63f6c15581911fa5213601480190276025c04d80990b3e063c6f1885d1ea60aac426485d8fc2217408d88f8909b371c7ee8fd306ce098c7ea459f9ede3fbc81f904306ce0aac81c8263206102fe04b809b0132220443e8333017e167c1d98f6f207e1ef415588478f4e1fa22cfc2a3013a006404d802b0512376c4508dcb0f1a091205fc847018a081404e809b0b3e222c0a080bf05120eac450878d109902fe062809d0136026480780bf091a40442b9888e8b3f027404d859f115e223c1e4884d0f1a2284144856f2155213643e82a3012e006404d802b048a225c1128dd920dd1f1e01483a300320e6c09d83a51b82357404e809b109a220443e884710c61f1c14488a10f1a225c1128db1a47e1fa23e3c87d0f8e219e91f82908f8f211c06780c5013a006404d87e1111e219c7fa814102be222c3e38ef490cf05740b1900f1db215cc04590110a8615442d24863813a026c04c88630f1a22841448fef1f7a0574815486390fa0a8c00c802b0132091444b82251f7640a40ae8fec909b00a41d18019073604ec1518d5d013a025c04d802b013236dc1448db11bca379c7ae8f6b02ba219c426878d048a218c1128f6c9b630e8c1cd818f0fc223e40c78029003204ec6db82890546027404b809b005636c442e878d023609144e082251f8606ac7a84de7854e0aa40d9902d04da40a26f2c09701323d3c15382a91f7e09b47dd4de3812e026c7c581af1fb5378615482a51f31377e41187a50fd1376e04b809905520a947b84dd99f020a9c83c4dd7851236de04d8db71bae06ac0d78fc49baf36dc04b809b1ea606a47bb4dd5819a02741e880009b6336c44504dd383fe07326e7d06f20020d9c8334dcd822e073a6e3cdc71b920f6c7d94dc99f523d340d58faa9b8f3ebc1d58fa89b871b2c40d4dc192e237046e188ad031e37164eb87e1813a02643f04dc38776)))) (q (q (ReplayFast.packedGroup 6 0x43da391c58901a601cc037806d004e008c35586a10dce0a3497491550a7e148c39189929c3f01bc0368df588da3b7a4e9c06d08da3b241abc3570776274a6dac005022601cc038806d1e2211b4787400588e600124e9c023002e155409d49bd8b7a372a002c073022611c485e8fe5030201bc811800508d6034c06389bd09f6372c4e981611c6241824e9c18110c236d443649bd80e6044c23890bd1fca060403790230b7a41840b088610aa621b2430c61d0c4a188c432886910c226d632788b282271464089485b80de01b40ec81e31da5044e299811308e2216a1f1c3eb07c5216e03684c500e201bc0318ec11d8a12a476684030bf61cf43e9930f0922159c2b98df71d851a464f58541134d044e299885b0a3201cc2de8fcd00da01cc765806f1f6a058407081e30b5e162425484b51eb200e43488fc10226069c3ca469182c21a4242dc46b096614cc2c480d3018e13ec25485190a2a119c42d8547137a265c4da859513ed26f623585330b12387c06980c70a3212a425984fb0a2a119c25a8df510b6151c21c8e47137a188c4e94e478b1a39162c589b090b701cc0378fb500da3b2c1888e311f9a058442d885f0b1a21c26fac07300de3ed40368ecb06221b842ad86f51bee373c6fa8e4382c23f3270fc06d00e6146470f8ec68d2303843484e3f81a6009c97483db000138f60118017077a0f0409d4e2d85c22e4270dc19f1dd9385606380171c2937ce0368e070601277e1dc82d48a6714cc6f9807300da277c2da8f4708da14647a04e0781a601c4036802725d23756007831693bf11cc6f985330b6a01cc2388519219914ce6ea884f13e214cc30e89e48a6737546f98e070a66213c4f8846b00da14644ef8e1988da3cb2299c0730a663862703ce1b1baa213c4f88df300e6381c30e8e170a662792703cdf31baa213c4f8846b00e601b479789df8302159430e862313ca381c4ef4e1b8a3237ca706c8230f4a44c26fac0731f823f340e48df51eb137ce6ea8df300e63f9c06985b5109e27c430e862313ca277c70385aa9be711c46f9469183561a426fac1ab108937ce6f98df50a82213a6fac06d1d9e37cc2a385411c5937ce0368ecf08d637cc2da8e0c9be715540368df31d9d3756069806d0b5e386c4278dd51d9e38b42a385a50a0a146c25484391be938b6235806d0aca3824281851b095237d6766806d00e23b140398ecb1bf617ec7168a1c9bab16bc6fa8e1b08d6034c063807300da375479784fb1b9606046e3c023002e1c3437a8b651b8d375670d846b01a6031c71f8e3d1baa13ec6e5860e9bab11ac06980c709f611ac03685191c8237d46e58dd49c8311b47a14dd58046005c3458dd50de938fe0c08e3d80da386c23685191e5905ee0bd8e309c6f17342f64e2d8c3a188c4fe4e25902a1cba70dce251c3638dc299c07308d6213c037847308e238f428c81810aca4334811853302c226cc7164e379c4a386c235847108e638dc71ecdf501a6031c03985190302418427d8dcb1c6138de239884f00e601bc28c818120460584436861d10c938c66e7894c9c4b11c47124e2f8f4a0d4a6fdc403097e034c2fa85ab0b5214742b38dfb08a138962358df5109e034c063807300de3ed47f384fb1b9611cc7f2860f1fd21a2c37a8e251c4616ac70385471b9e3f340b08e2d90da38ae31188609c4b185c30e84391415388e50e8623087227f2307c65b1715182e30786a30c1538860c38dce9c3701cc70d8e1f88e23f8270ed01702c2416270dc0731c33146470bc47308e242f270ac1c70171384e347827c9c23428c15390b298b306cc62c4e0f9c1e40bc0d78f789c1f06cc0d48f749c1b213c2b24e0b80e601bc7fe815f1f9938262818ba29c0f1b4c4d94e058d721bea701c4a3088938062bb85a89bff08243a44dfba62212426fcc403092137de01191529beb034c03686e70b520c6a46ec8dd122208945054df381a616aa62ccc590149202e0098003101537be32785ea883f107c2cc87309bdb0ee419083fa9bc301bc0368de09bd71b441ca859e9bcf195c37a47fb87fe1fea6f2c3c307111fc630687f10c1d213e0698dbf109d37866ed8de11d8e01bc0368de382ba3b726f0c06f1bb601b477c4ddb9bb605840b18fb09bb73f240af8ff898b7316c0cb484f874a213a6eccdcb0de937561ab8dc7877604ea427c06d0636155c427815b01a6031c03784fb1b961c1437a8dcf1b8e40746e9c16120b9373e0638dcd877608126e5c0d3018e194427d4dc780da3cca6e0c06f00da3b94781815d1d9d36f62fd85f921a5213e2ad884e90a701cc862484f81a603444388db51b7a213c2cf86cf0b560f4485d83c910a536fe2a285aa9b7b1b442cf4db58dbe22f26d8c017004a195432c824491af0f0446b4d8b90ca26cc43046458c8a1ed24fdc07300de01b480c8f2f02c2416a4edc07100de0cf41c249b380e601c44cdc5cd0c19165e363859722851d2616d87488e871d0c06c49958a7205dc0a940e7809a039c045446389b6118a4acc2fb25dd255606580c90d05254607f81af032d05260ed8101029124de07481b7017124a620b86b482d705ac0a9492585c2094248ec1bb16cd168e24d85a2837b06f45b349098316122c24648ed8c7e1e8a474c503119b1b5c35a48c9871e2712461c62d23061bea0c6c6e5031a0bfc33d48bd874a) (ReplayFast.packedGroup 6 0xba60d0800b05d2154c2a281bf837e213a183c1a1000a045c235815d060e16bc1b2856510da38247154365860e16bc2d8884e860f00140ae81a110be154c002815d05d3068443681a1087238aa15ec72d0df50aee160829884930244047809301a201b4011802504923adc75d82990782067a124c091012a01b408984ad1ddd06861d180a682f7381c1f1414388da3bf2053c06d014e0014235819b02b6045c6f080d3018e0682053c06d0572002c70c800500da01bc15c8edd01fa01c4786819b001611ac06980c700c612d475e804109523cc425f8403057613ec0a18ef9014e1d6c12481db1dd605ec70940a7811e01c40368f0d01a2018c012930f244215fc2b0849304123c6c3148f0705360a8c15b80a701be3c9a124c2b900da018c00280711e1a01bc76e84b51d7a002c2548f31097e100c0a18ef901fa034c0a2851d0a46342479941438082023c07e81d50a4a037439f873b23961604389824902850aee002806d057212d475e804100de3b7407e85bd1df20aec0ea85250a3a1cfc8e58144857701b403782b91dba002c00281170312216429185b51e650ae6238800a837f148c42c40a383c6148c0a2400b80e6002c0518e17001600140378073014640640af803b004612d47ce80db00f21cc491080a5034e06bc0cf9048814711ac051807300da0c440c341a1937a16f471884fa8147002c00280a3034201cc01d8f7901b606fc3a680731ef2036c08b8e0b057906fe03981a71c1e008c0cf41a180e611cc25a90608227008c0df819e8147028c0ea800b000a01bc039816301c200ec239902300f212d43988f6724421492051c00b000a11ac06980c70226372c27d80a303420ae415d42bd80761daa15dc16301c200ec039806d0622018c37a868f0d1611cc03c872f0e6248842928f9b1f4e3e8c16d84a9102a3e9215cc0d3018e11ac27d8dcb096a12b40b180e1007601cc036831100c61bd434582bb05d211cc8658e2500f106860058073000a01c40d08f87096a11cc84741a180de01cc038900701fa058c070803b18b1028e00584730146002c002816301c200ec039807103423e1c61a85248343028c005800502c6038401d807300f21cc4910852505723e8c25481a085730344038806d004a0a6415e82b904f106860b180e1007601cc037806300f21cbc39891b5236248842928f671f4a3e4407e873703420b842b08b9106ca334c28084050b2d028e005800502c6038401d807300de12d425680a300f21cc44628473204603f408f42bb88e6433a089c00b000a058c070803b02261dac3ba41138b5e002c002816301c201cc01181f3034e044c0cf8e0e822712d425680a300e601b4188824e8147031c0d38017017206a40b180e1007601cc038806f00c6008c16082c9033e414481b9045209e40f47f98401245e03f42b08730801701cc0368311000a01bc7978ee101fa002c23a8eff02ba07540a291cb0eea044c05180dd01ca3afc79584b707c5028e2d7806d00e601bc77081d502ba0c440f980a30366093c75f411380da01cc0378ee1000a3cbc00584751dfe075407e815d028a1d843d0875b08d601b40398eff01a6031c27d868502260aec02080491d7e12d479f42bba44201b4039806f1dc203f40388f1100c6149475f84b51e7e12b415d8f451e3e10042b042bb818e005c05c82a300e201cc0368f1105763cac16d80e5060d14960d9852482274884036807300de3b8477f80fd00e23c4408b80d100c600940d388d70a663afc25a84ad1e7e3d14024840102261586049820d0afd14ce020852581ba029223ac07300da0c440dcc46b030f061c0dc8dcf07da37620dcc1ff03710d5e2e686510bd906e60c380c70509060638a876c82f7008c0dc819e82270a6478f40a380da01cc0378ee103aa03f40388f11014607cc3ba91cb0fda044a051c07300da008c0d381a91c35002e005806d00e601bc7708f2f000a16f477f815d0b6a16ec7a3852501461584277807300da01c4788806f1dc20c440c086230c4a28141cb824b02f624e20c0c07300da01c4788806f1dc20c4451d862114160e5c32a893d0dea05ee1b38112814701b403985b51e8e3cbc051886d0dbe13bc434861b0c42362a051c07300e2218430e841b10ca11d430587dd0c82196c43890dd1052028c37e411387a63cda050c4390bd60036357851a801701b40398f2f001601cc03683a31e5d002e28e846b074a1592002c46b01a6031c039806d0a66044c00280a109f6372c1ab800b1d9601cc03681810622371a005c46b1b96034c06384fb00e201bc03684c50e4611b47648f0f1dbe05ec0f185231dfa002c794868d0c1e3902005c5fb05b603940058451001a004c3a449d38aca1d46281851a86af0014089807300da0d5a050c005022601cc03680a10ea216f477f475180da11b42de8efc8d23023c16d80df0ea10286002811300e601b405083579c323cba050cdb5000a044c299807300da1a4479f80a11d95093e2dd824e81430604039806d062216ec0508ebf096e1bd471e8e14814301b403985bb0622076406e804501420d5c37a40a181a201cc0368063004a196432584ab05363d1478f84c105c2028415382a91e5609b47844691822600142998db50b5e01cc03889d30aa6150470f85fb0a4626844d5860b0c4a1a2434849d38a661c8c089800513a6)) (q (ReplayFast.packedGroup 6 0x305c3128bdc972f2e5c25d429b85da0a6a72ec23d0bdd312635e86bf1891396e89a834e9cb31ae48a34e578cbe3812729c2630dc5385e0968e169ca31b5412d85cd0c11364e27e869d1b25393e12e8e4d8c1a182426d83c69c9719544814e49822e451a6c9d13f0a3522ce32a84391165341e6c9861f0c4a341a6c9cd930c46345a723c05501712c6672385871631391e6a685851641390632d86929c7f161c59c4b918b1a2e4271ec5911c3138e609685649c6b1b542ec86b49c6735642c18d769c6316542c68d3297e32fbc6a8858516492fbe2c1858716392b4e5f8858317f52b465688ad30b0a2fba568c5830b0e2b42717cc630b06315a715c11710c1388e2ca8d2c86a31e9c38d83511c46179a714c5d3045a17b2713c6d30d69389612a85d90441388e20d81170a352b76601858715b938862828e1f80be386e02d851a9c3337cc8c18e149c2f07ec0e84b198b062c6270ac6630d821bea4adc32f1032256a074c0e9017138362c886fa9c170c9c1f94e078daa0e126ecc5cd0daa3762700c2251b17362c86c4dff8e0a37ee368915c9bef0894494c32f0699105620a89289beb088c71b4df38b8e198c3164ded863a0b326ecc25b0c19372e20b85de9b8f1b4c3034db5846e0b326cbc00512f9362e1978d969a13132c27d4cd385220d3c1978c2a999f160c5504837877220da65ec18f15fd218643086dc9957049401a4ca98c3e188c5ef4c598e36326a61ac61f0c462c0a5cbc4cb25cd2e462c88d249713187c3108d18923710ec48d47858d721e125b5c10502752b2e002898c944700bc01882a101aa4b9a276c4ed01ad26f638386f4932b086c3c347ed8b8e1b043f64925a26a1bf2481c4311165232611185f0913f03dc27d489989ae19fa3b0c3190ec1225636086610df521d63d3835290c338bc411485f8a1e1ad242dc50f029e2e5a417c82f04361fa23f6c7ed0c6b171c3318634906f0c6416a4833827a14a2414ce0d21b1205651a865f1017190c41e86fc900710f412085f08fdb1c8440447dd8cc2333a3d0c61d1ae11dee00288ee8eeb08dc2f9476d846e17b23b5c319006d1d8611b82d48e9b001444342f5842e0bd4150474b88fa182a3a4c3c9245a1d0e49986fc8e7b009c6e3472d8d8a240a391c64b16d51c5611c877a8dc3037c3a546df8c2a32aa2bac4ff0ae9149602085248d8f1c346f64691821626522d6c3b7106514ce1cd8b8888f7024437286e7012a38d48908e33012638a46368e27253238e435486a10a65009e01286e501a20a840119155237e01bc036828d04ce04040398311004e1b9c06992e7062e12fc6f9807105c60b6c391831b0b5a14740ed800122362b2c23d83d08cf71924511423f877a08fa33cc12b1191125e17a84968c83023c049889f10ea0f8c44a460f80ae09122ddc57d12ad16062ff82e88afb0244049882e8ac3137417c80d68a6717fc308866888eb13642988810880b089415943e587ca233c32488d487cb195c3268a0287c7205c112883710190e661cc88f10ca2243432a862111f90e66328890d0aae244c32a861f11f90d96358860c860f173c32485ec85d3202c3a1420d841a2492170c61f0c3232f215dc6c70d7a1b0c6d442b98c42186c3128d8e85270a4c68a865d1a350a4e330865f1a1d092654a8619151d07de30986210c3e344a0dfcd0b195234120dcc1770912039a0d0c5050929061e2ec803482f7101c3c04143842e15f2089c4d51c0102f632585db09421112053c20f04bd002e33c80d50cf50016037806d02860a34053800b08d6001423881871da500160058471000a050c037806d02f63ad40d981e7017a044c005811708d6034c06381d11b9613ec036806f00e23b5c14680730dea1a2c30585fb113105ee0a1800b00da01bc25a8df4817b002c23680a702263884037806d0286002c00280d100e2018c01284711dae3b4c0bd8edf096a12a475a8ee3008212fc20185250e761c4424884930ace18a46fb8ed1017a0b841508ed88227002c23885b50b7a01bc0368143051a002c0028ed31dca216c0d090f7022609240dc8eb482271314037806d096a044c76f84ad1da20ffc77180ff035215cc24891a5032d06e6037806d0286002c0d085bd0b6a3b9442d8ed30b5e001406e81b300da050c03780711dae002c2fd84c5051a029c0dc8ed51bfe0f8c76d41b980da050c03780711dae002c26280a700c609b476d82db03ed06862598e1e82f70344037806d004a024c0478ed905763ad20a1c2b9000a002c053817b03420574149846b00da061c0a141a182f60684005800508d606e40df81170ea106fe0df8564837305ec0d0800b00da06e4436854910b216d4291846d1e8106e60d0886102f70684053800b000a01c4036830705d2057c149836502f606e477985fb1c4505ee235807300e2182c1cc84b302f50e6606980c70b761a2c27d417b88d6057c14986f50bea0d9428a80fd022e01cc037806d073205ec2a0853f1b9e12a46fd8f0082f711ac0af82930dea0d9408b807100da018c2b283e51de612d425485b51d723c046e0817b097e1cf40f18ef70fb61a421ccc5f50da615941e983e500e201b47798efb095216d40f083671e02200c6e0429380da38fc14943658dc201c403685530a8a213c39185230872267431089a70ca238c41cc86f51de6248c1e983671df5) (q (ReplayFast.packedGroup 6 0x40c4813903310960504429839111c940ce0388073212601bc8138835218a0d9c1c988e4a063249c4cb88f5122e164406985ab0e3a01c4037806d20623c5480488f5122e164423888ef0ab2212c0a088e5057a1b542fb8900a06301cc03885fb1202182c32d82bca05f01bc1b3901c8e3b265c493871d122223d4816c84f0b22245a815c18b2459276649389d90b2216344c95029800a403a42cc8710b22216238ec997124e001438e9023909e40462ab900f92ee16444c8498d80da0c9c0388279002e00945c5900b0c9e091238ec997131a0e4449e83a310da0cbc4d5893d0282249c35b807300e2290c4fb86d90c16196c37d883b0e3a0dac803c3c912d92636002898d132e26ac49380d301a201bc7248a3b0b56290c4fb901d0ab221b40a0893d0daa2874340866121913926038806d064e09f26cbc4331bdd27de5218591135527c649185911285265e4cb86cf0a862b2a4cbc6d3000a265c2a18984932f1b5c4cb80050d6e150c48f832f13e239243a849f18a86001421c86151301265e2a1877a92fb1c343cf4927800a25f44938543132d27ae35886a3070927963d283311b26164a4a9c03f177d249e6cb89f10d7a01cc03886dd104243744f589e50c16196c4a98927200e0f0c807495380e201cc4f589e50c16196c6cb895313e127ae6cb89f1000a25f430c84eb13d5254e4fb8e8f0792254a807c6fd13ed2efe5df807c9b2f155c6cb500b8ca61c341908692a00f01cc038806f0daa3e7c358838893b71b544ed50019a220a823b0c3b90ec13fe60ae8ff89f33191c7cc4ffd816e1fd2770c3b71dc13c3e3278e76900719644014b878cae1dd245bc655170d201632588b682d7195c7874013820605aa001c003002612fc238880508953fe60ea8bd09feb014489c431f863e0c3c06b48afa2a602b44574ff382360a427f7c04f0115226e1de889a9fdb17ac71484269fd303dc9134fe5878213d27efc3311fbb046c8a34e5d85e64c2a3e3c5cd0f8d26ce1a283430daa26cc2e68eb9084e39747a14fdb8b1a44da7eac097013a12ea7e9c099013a11a27e7c6d504b63f260a783849f8b0e0c13183889f87160c680414b82960e127dfc64f0e1a449c8ac4fbd8b9a3eee36a825b1c993ed62e891b69f670eec0ff89609b67036c6d94faf8c9e10fc73b4fab87be00027d3c6b10d460e0a7d2d1ab0e613e8e1dd81ff03a13e7e36a860c9f271dec56580051b16247a7a0c5050a12454a787c5d3045e17b277cc34522a538c67188f411aa13b1e286841885770aec7874123877e07440e681231f25287e19e8a1e855f0a241574de39bb63be46f18ec691db23b43174a2994520c027cdc42d0a0e146a7ccc66d094d217e369885e9f27026401a4f91892e3c1a424d097109241b27bbc09d1eed3e3e3788692919b1b9c7a188cc9f17133c2d54e878d4a3a1a783c60b1e0e0ea27c3c2ed0539233628588cc9f070bb417984a69f030a241d64f7d84220a7a7bdc10b02a13de60e6921b03a13dde20480349eeb0bfc1e84bd181fa051217bc2f705412d365e88b4c9ee34ba4000420f8a36150435286b30a12435c2aa820f1edb054c1c24e6d9cda11a27b5c2ff0d053d4e7a98bae8cf7173c327867b091e08447a84387870e0dfa395c6b90e5644ea7b3c6d51e861ad23a3c2d90e8d3d8665c859119453d7631f862e9eb70e147abc10f0d692f465e8828918313d4e6d6828919b13d46247866f05313d3e09180349e9b0cfc1a080349e870d0c1a280349d1f1ae474742bd8d720af27a0c5911a5139160ce846893b327dc72289d89e7f1b5c28783450d693cae36b914c9e5305341bf41098d660e02083c10702121ad2793c34507013c664a98591129502ae05581cc9e1f1aec6a04f098c9a1b940c14f078da61822782c6b90d7a351a780c6b90d7e321277fc6150c3e304a45fc005117d3bee5d0822518293bde60e862117c13bd62e2862c9de709f465782769ddf185c6d24de58d86379276ac5951da93b861cd89609db71b543044ed79d760d6a76ac4ff22513b4e5d5822518393b3e1cf83f49d53185c75444e189e2138406b4ecd8a0e3932765c6d30d6a061e2eb81869d0b17647424ec98a0e3af26f2c7eb21ba13fc2ca85290dfe04f46f24ec5867214a2705c70d1c151e163aa878510751a7e34f8c9a8e371c6c3d38353069a045c34d85e78bce146a73ac32f1ce93afe86b8ebd8852146a75dc22b047200d275cc6d504b6175c22a860c9d6f0bfc17d860a9d670e8c4b04eb186060aba741c6d71d053abe2868a1e8e771c4439d4ead8ca212ea4adc6bf12b53aae05981d09d533a946af4ea78316072a752c3a510013a8e74d91830e01268e4d1862e8bcf106c2f34e9f8b0635b274ec22506a139d61128e749017202c74dc5c50c5d3a662c18d569d27364c40c47678f4a1d9a229c453083113b626f84ec9d23032c2d54e8fa1c21b72746c10f02a93a2e1d289609d1313fc2c5912a8d831b046704e878a163932742c2550c193a0e1cb914c9d03084414d4e7f8b9a17ba6e3c4591b8d39ee36a8e7a9cfb193c2f94e7b88b2183273cc05304f128662e68a189cef08f42f94e7583d60d32738c6c50df939be2e386630c5d39b626a85aa9cd7031406784fa90af001442b4e698b062a9a733c5d3045a17c2732c5c70cba18ba71cce390a3539863128bda9cbf) (ReplayFast.packedGroup 6 0x33c066802b08c21b44341825f1e9217e4788469994420e9479745e789fa1a642f350598ca624ba006c439001a22da828c0310a22067e0cf84688feb07ec09688d68b4310a424f87f48937126c2d084668f1b026c04e878ca09f03bc657504d8cd606420a2c0fd03c605122d2c5770b49051e07e814683cb01fc0f2871c83c307845e8504594d6089455a4315862a095c13e50438ce63fa281fc6730d2540f636a838888c714fc2a18462a0730cc414483b2a0630e6c705502f8a620ea2816c107006940a61c28f5b11d2054a811c65522b1277e11b865713bd404611b86570bd939760778204979b137472e4b4b96962f341448c10a0131bcc0e650078c3e2c9a7ffc6e70de93b162c68e048dff1b0c76286fe9fcf0f2419983ac9fb3197c3174f998baa3e627e8c6550be53f3633687fe9f83026c17c8fe89f6f127c20c41098d4a04222c0c6d31d0a250c01a44c7898e160220fc03f0802107c7d4c0db00f93dde17c82a09eb30e447a8c25b04ed3c6634e852a9d873b0c84885f721293b0e2fd85f921a1396e7ac8fcd03563f026e7ca0f11c2089448a4359876e0d641fd46e180721b8217fc2ff0cfd3706017813a9b7b04040a24d279a220a6257ecf470ae63d12182c2a705b20c1257dd19f04cd05ee23b817a94db00e403d4a618916119a1d7c333075d290e7d481611d8517a62f487c48e8b18f43a24a2f878219344de49f79602188459949f194c629842c88a6c93b32c1c57e858d15f5134e0858152815f134c20780ae9363193c5c5499781ce09d2060c6530181264e55b85551af126460818154931b04c41b0497385fa029a4b6c1fb07763aca4a5c9431e863caa3e2c05f04890e861d0823b12960d6c37986f10f8a17b24a5c6a70d621b8c37785ec9287175c22e860c925b1aec33186fa8fe7349c37f459b8dce24ba0cbc59b032e46ac3f948258dca192c412491799620f24631490b8bd612a47a8490784b61b54480c5d50c1123d61db885091cb0edc43cc23b10a11216193870d06ae1a4c2f685f309a2173c341895505fa09dc13c83a300a61214045487185fe3fa2191cea5074a37ac191827690d30e4c0fd803690cb0e2c8a0485187161f0a427c6e716c9212e02f8f768e4f1b1439391368edb026407b91bc802b1f6c00a473d9872160c61d471d897e100c225429d81fe074c0cb421f853a0a6410f84448ccf0f841eb86f48bfb19342e7876c8b67091413c45218d7a4522257c11718350f2e38e8927004e01cc038806f095e1cf486d882121ba148448b85910eaa0af41e1865b0b0e21e41e588e507121ac43088901112a385448589070776265a1e5c521124e12bc39e89172062212c2c890db10421fac1e5869d22551486257873d0e3a213c2fe85b3124e436c41090dd01a616ac3338591112a148415e89390cb62632333c391128516ce493839113e2250c49682bd0cb616ca290d0db1042437435e807300e201bc2c88755057a0f0c32d8389065a36f429045fd8e3a12bc39e884f065e21441d183ca8a4301cc038806f212640242fe85210b250f2e25789270e7a164415e865b21b6208486e800501a616ac039806f00da0f2c2d98865112a263443445b380e601c430543cba1b6208486e87550796164415e882b0cce1ebc35e814106da3b9481385fb098e0ba40f785b290a312bc39e8005132221442ac887090a300144c890db10421fac35e8141207a13f428289d90a51213e49390db1042437400280d30b5601bc428884f132215644388141203a2764282903c90a3249c00286bd01a616ac038806f10a2250c4c8838512e61acc81b4851a1b6208486e807300e201bc2c88755057a431484583c30cb617ec1bf860b1259213e0388591205e1d5239ec4af11ea1cf408b89b10d7245244a5473d800a25dc4938583132617fe2829034895f12bc4d58563909e404449344af924e12bc8168910895f249c00290230ac612bc4938e5b148512be39e856301a616ac38e892700de12bc4fb893d0bfe21441c8901c90a301b40af83911e6517fe4b68a430d8601cc038806f1fce3f6442883db0bfe0e224b6c06f1b8225b47e881611f6d25b60af81631ffd12be06985ab124e213c4ec89f102b6009c038806f072a37841c28dcf0d66119c25788248e7b249c39e901113ed1cf62b1815b022e1c74493807300e201bc4278a4312221b0c72d893d12da0a443d190dd0eaa1bec1e1865b07121ac43088a1d112a385451d8a2f0c8e1cf22ffc07300e21ac44b682910f46437437d865b0bfe184450e4e5b92220cbc0a0900710b31b0c393875490a301bc42c8851127921664888a4300e201bc1bf838507860cb472d87548ac7216478c8927109e158c8144859924e21b442c884ea05f40bc84550338b0e249a808c00520213c662ac8aca9ba740746e98f32932f1c344c34853800a25da38ec99710a61c743528f191362436c00288232066264278cc71d20723c6415e865b00e21c7436d89970db201cc30550399e321c74038806f0e9e0f0c41a44af895e146a807c331075d3c6642989270e3a265c35b86a5207226c4002900f1e3240de1989037228d40e649385910e3a265c42986a5000a436c81c900ea07b436c81cc82320671e948199037822e40d6217851aa0670a444b950318ab21dea429c71d124e265c47a80d300e601bc2d589170b22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x161444b9009085e3f522a5d0090a9310e47ea43d985561f844e78097013216144539009039214647ea42ab80060f642a582ab0a92262c30e88b314350aae3f083d90a96273c0018a090c46262c27482aa8a970f643f080030c3e189430c854b083e260c274858313c5152e2a488b31311152632a854a891b000c487861f0c4a186447f88f31c96241220fc86300050f6606284ef040a1c341dd80c5013a006432884eb0dea022c0008fab145104fe00c802b027d02fe1df8137017d0aae2c189ee82b3000c3118615131101962c28896800701940018866827f0c741224003819e00b400185570a8a0f1a032c003019e00b443985490aba0f1a001c6c9000604fc0328a2111ca123209fc88100050196364806480ef1a9c358860680cb01dc03a8003110225c41c6833d04b6226c3058f9f04fa09ec470865b0b821754181822314660abc1448f5d0f1d000e03b8075019e0334001813f02b21b5412d80650c160c9c3c5415980ee04fc001839100ea033c066801900560564193827f048a1e343f8415980ee1b24510813f11c2026c4b880cf019a027404b8a3f0c26186c507898f0f1a28cc33e865d051242c47ca841f086242b209fc00300ee1b241c88075012e0c6433589df04fa28fc507825b0c262882032c01900561b5412d899b0b65000e00186c9101e019445640fb87720642032c5851b89000e03b86c9122a25041978065013a025c0468029003221bc0a886e1115a04ec08d91310f461ebc0ac80fb07b604fc7d88fe11eaa3f8c080800281f70f0c04e80970132376c383856f1b6e372415583d901f6076c0b087471f8d1b860d380770d922504014815100ea033404b809b005605641dd8d6507b60f7c13e825f0bea1d8485190b31f3a0b6415386e08ec301dc364809d012e11c44c78761203636cc7b2476190de05042a189ae827f019404e8097011a02647f8904b1ee6412409f80038282100c06d803908e2000c5df470780ea1c1c0af81631fd51c1e5218fb88d9303346f583d102b10aae364836906d617ec72140778ec201dc1558dfb1bfe1bbc3838e6b0a9710c47ea42ab80ee1f9c2a588e10f1a28cc3b0809b072225c41448f1b00ee1f9c2a588e10f1a28cc4b882890eca288406780cd012e026c3ec8265090a19f451f865d213e3e541559074890b193c24247d980ee1f9c2a588e10f1a28cc4b882890eca033c06687d90fe31a0c4d847d98eca288403b878d1466033c066809b0cfa28fc32e87d9215d1f9e3b2876100ee1e3406780cd013637ac1938319146628844b8867d147e2384144865d1e4a42bc13487d98bf641fa3cdc4390be51d963b08dd900ed1d8603b80970322195c3b046998d6217ba315ce111f3915be7078e5a8a9f1734366860d1ca638da2a5c09701361d920acc0430f3501de03b81590a96153c139879a8a9f152c04b809b03220b2c138879a8a9703341e843658d4e0d921b3c1411f59056603b81591bfe37ec383836687f3278c2c189c086cf12247354159941e056451f861314421b5412d83f882b301dc507809b02b23e6451086170912263a188c70d16c905665198a47019e033400c809b00560c9c335897111c20a240ac8dcf048a3d6451086830cc641d20acc077076e3b8443284eb222101de03b8159062237ac510431180ee0d9c30b86131bd60c421b3cdeb141d01de0ac80770a9e17ec2b7854b142a03341e883668a97027404d854a8adf0334067856e8a9f0334067854f0adf4134340454f819a00ac12f809d1e26026c2a78f170bee28542a5c64b08c90d9e6ae80cd0056097c067809b0c521a0c1b3854b0a9e17ec4988a270792257a2a7cf0b0c563c5a2a5cf1d0c563cf21b3c0cd0056097c04e8f391dc63c4c761836712610566066869902b21b541e8415982b2152c1fcc0cf019a1fc20acc54f07f2056409e869900ee03343ec86af0a7e0f446ff809d0132275c4d785231e9615bc77847d98c1a152e34c80cd0a95153e34c80cd013a026423486a50d5e18342a5c25b07a105660ac87e107f3033c945420d835607ca0acc699013a026c04c81591dd23c8476c8f230ae60fe20acc7e70d320fe404e8029041a3d2c3ec815102b2153c523858d0a9627d23ecc09d06e23cc21fcc0cd07a2033c066809d01321b541b883790c163e7c3c586af07f244f44eb420d80ee17d440e85670d3217d403b8029013221743ec918b041a34aa42ec403097e17d406780cd0052114428e81590daa0dc41bc860b0f1613bc42e8f32841b0d8c1bc820d1dce15cc78a481d880612fc01484910fca47fc228851d02a61f842ad89d68fcf17d403b809d012e02647688eb51dca3b8c2b984c503be100c24887e50fce47fc8c9844d12a211b476085191dbd1a66021879b0daa1a623cdc097013606441dc83190da21bbc16846d18772207234cc25b0c1a1ac41c040438722010a230c8db145a0a244b5407788c23a9479786991fa6275c04c8eed0da201da34cc0cd0d4a1abc30691d901323bb404d8f1f0d323cda368c971031e16e44564699875625c2230c699091a0e94230448d941e185c3098311931e13ac51f4077948e0c44067809d013227d403b80991dda02747a38afd0b22275c4d7850b07f1118604c8eed01363c7c04e8f450622033c06684610dc61bbc38387050f3601dc2468f4908ca2bf431589cc88c3) (ReplayFast.packedGroup 6 0xd0c71a43d9880e0f62230c46104f9306602d9138841b037410641db83b636f211fc46d047d305e09a8125030d302632990ea97bb195421c8fb51bde1abc2e9851b123632aa56cc439170d1a6e56c869b15b2305c2ab8c0917b91a6e34d8c1895872b0c8a94e778a0614fa72fc3bb064a07f41fd4d659aca402a72dc14117fd394e1088f769c87069415a483389fa20cc1c14e0f87761c347ff4bff87920ccc42c4bf5878241624e3c3bb138d2b663868e0f17fe161c5fa83bb15b12fd67078bff0b062fd4713c6511ffd0e561ca88a69c230ccc6e14e0f9c1e154c60c4e0f89de1a6e34d8c169c07137433f4ddf822e3a9a6edc391114d37662e688b68eeb10c43ba4dd784b61d3a608c6cd0b9a38dc7298e4c9813186c7528c108d37397c34d861f1c9630226e7c50711f63af26e4c439136936d632b83b9063236d244ec3b90e1a22726e2d0a91f420a9c85b4dbf9b7e36943318daa9b7f197c3308da09b6f36a46d7865d1b5936ce32a849f085612ea346c4d10d1935a67bb82ca9acb13441dc8e0b12c203dc3b74d5d891e111417c86809a571c3c5b24c8182821d9a62dd055200a05847864bcf85f6097a2f8c6490be12efe19988188e8b011420e874501492cc643386af166d2bf635c8860948f0894521cddf227528e64238808945b203c3044a2786561c3436f4a1b8c42187c6904a15864a0fea504c70d126107ce0ea81f2940323ec2ef912f003a04ea4ffc50509462da428d49ef8b9e219c32a85f1100a015c15f80ec93c71c241db8ece93bf10c47e8440989aa10224e7c09f054e21224e6c7d5078d272632f8e9a938f0e4c6b449c182e20dfa4dcc4c1190126be1298f2a93170a247324989872e095c1e78f28930f18bc6dc83ac93070ee43298ffe92f704140d14767823605943b39130857338c46c441bf837e0ae44bd86230c3a36324bdc2b912f636624bfc64b1c0525ee2f082b91ddd25c60198299053e0be405e496b808a03740d58c5a92bf05fc095494d8ca21c2a4a4c5030a0e3eea498c6e5130d109e7f68e2911c6109c73b46998d32455a48ac43b0a3524161db8bce90cb0edc47a805b10c924061e081ca88b3116447fc25b0c15181e2eb845d0c0d0e3e19e838f1e55102620492e691f700c400f813a91f32cf408d8c1c91e71bbc37983f291c30e0c81a48db87760742469d1150b550e0e35286b3070522b614484472145229e38783bb1391227619083f28613023c16c82a706111a6e6088619182d0ab61978fdc83af0ab40eb834c86971a6c2e08439116e0d2c28d4897822e45221afc3bf06bd22461e483330e570504395488fa45a0f240c58a57106922261448fe690fb0f0c7474873893e115420c486789461eca431cebf00692176377881d897603b607680b8902302cc21d84ba8df738c437d480f8d621a8c1c047f18cae08dc71b47e78776253236fc3bb07ed1206027848083ef0edc43241bf837e1b7c0fb8d1c8fb3002c34084d7091d1d8624e87608b4b16dc2d247c78a72054a3b2c0c309f517c62e785f08e8f05d40a9473581f21d1a2d2c4d50b4918ee17c863a80ff443439a807e8ec3192c3ff474785e6489a383c01f01151a3634684fa8dc311f41d4463b8c760a82364c81107b20f1a128c25123120522086c10d1ead1b0626885b50b5515e620785788cfb05d471d466f881628e2335c1770a6a134a2d9c01b144915be0bb828e891b2cc48074329865203cc13f44638a06118a230c0a704fd112e86c8c72883f142c4e143f99c3a3cb21ecc4110a3508fe1ff89fe839319b448041598022112a095c0f31fdd019626780648247191c7c1866f0d2503ee36186c080cb154c6df40038a92000a010c5031c4d000e00181230392008431184eb0cf9008603281c900420064015866b07460c9c122827f0112056407d820103f6278c2c3889680cb048c01085b3025601920e4c549047e07242ac80208557096c13e41238fc2048a0acc00302b2260c30e8a00847f000c311862514110726001898b0c3e260a091c1230006152427589c10c4625ea091c003083e273c312861912f6392c4e340fb803200ac3358eb3064e09147ac80fa80430f6401081230fc223e2091c0210ade0fe400187e10e0e273c312861912f61b244e34021804215bc1fc800312d6189430c89491c96257a010c02107f20f642464021804215bc155823f00060fe43c684610c32048c32a87c68247025c04c81c9113a28546eb88d280430fe41ec82ab0042025c016801900561614370890f0246229a370c5850ade0f6415580030c4a18643704707847615ba370c09701321b8443e890511e6402448146e1826e222444e823b0d9310cc73f45498caa15222b7c3f90add118604b80990392229c2308db687f30aac1ec83f88b670edc432888087f3008404b802d003200ac3f085b307f2048c44785830d910fe647c858309de23ea1ecc3d909d60fe2364c4ef11210fe61ec83f90cfa1f844bd467d8b0613bc4bf43f987b20d241558003012e00a400c80990c4619f43f0813b201213bc2a483f88cfb025c04c81c90cfa225c32785488cfb1f842d9c5870b0a13bc4dc454b812e02643ac43d98556000c1ec86250c3215bc2d980970132152a2d9c5b30b0a161c3f089b90aa225ea2d9c8891c9622722b7c00307b2189430f82ab13061f8420f80970132)) (q (ReplayFast.packedGroup 6 0x142764715800a3aea2b1c00510251396002871487f300143c840eb800a03aa195c0050655035e00280d6879700142724035800a00d21d0c00521ad0d9e00280b711ae3ff43b681ce866f0eec4ae43358ca2439a12ec3bb1049085618c8f76818f0e6c1db83190466031a0f8cc8f0c3e3252086c659016e0b4a069cc430c3e3112068c0b7039d031e1de827f22220fea05cc6d30ac901ce35a8071800a07c2037c0051dad01b61d1803680c7193437a4027800a04cc7a7402584ba3b6a011c10302a5005e0868152800b00141d28023002e00142a288528047005c0028f5d000a153440089a11c920e844d386131339005e28e80050aa6158a002c005002e008c0128f731e890096002839b1e89008e2178005802e0eec01380230e1e07fc37a8025000a04dc78f8f72800b009400b802303fe2b2c002894511dd00961cd877b000a0e4448f8acb1d820c6445f8027002e0eec011870f0dea38044c040239d820c9c0698f1a802f005c2a089270a861d3200bc025017201bc19a80711d82005c011890500c604ec19b8de107be0dfc49183cb064e031c49c4025920a018c19a8017004604ec0368ec100e20c6401286af0a36085413d402581720cd40388ec1002e008c482806302760cdc6f0806d004e01cc7a283e7004a1a9406886491ea90346760832701a6034403980710cfe1844312861913090096031806f066a01c476080170046241409d83371bc20f7c1bf802707ce0c9c06980d100e60094325867f068e1ad430586d8866f2414031833707950cd6482806307960cd419bc55110ad0cd605c83911246001403183cb018e154448f40c7800a0cd41568f450ef502e600b8023120a018c09d8ec1063201bc43688a91356244408d80b9018e0e4456589df127a23741b340c7920a21b4760807100de37840f383df06fe320449e40b99d82009c1368db107ce3782031cec1064e01cc038839b00c614cc5a9836501723b041cd83b700c60d84038807316a60d944fe406387363b0403188e511ea276c4fe8ec1064e02e651d8a1d1415018e48280170736031c7608319017201cc037806d000a018c43689ab127a2b2c0a090191dba3d9401c8eb30e621664217901703db0ffc20e40639246001436e882110561ebc3948063123e3d2c43f4063920a018c4228f4b10ad018e002811707360edc44981ed00c60cd62a8888683db00140f38165028215444bb40638e1e001408b806313f60fd42a885190786210c4bb83f91b8605041ff8337066a05940b381ed12a5224e49385190d32161c76083271146187c44949fd84760c9c50b8a0513fa285e30a861f142d241674d813112092816193823b14093b067bf8ec100e201b413c827d04460e447c94d2b8c9634aa7c1c2231eed3dfe7a28ec180e201b41cd827c920b241411d8ec08fa31c3c1dd87d083f304dc7bf41f58ca20c4205dc1f9017607d24c0c65513013dfe1af86b30a353de608b800c93fb18644fe4a1d8c2628727bbc3c1016e196416a49bd8782195c4de4f5f817601ea7a2c5431e891d362c3874c928b3d7c08b80050a8225dc29089449ee704dc1df8f638a361acc1ae43f980de01b41fc4f5f80de01b40c48de310ad3d762ae854d07953d6e21987889eaf25fc35789c29e9715448194f458aa20f2a055c1fd01553b062d68e9b8aaa151c1e545ad874616b44828f450d661ab435386b1068215642ad8f4b1d763a6c76080711ea9248e35e86bf12453d5613e860d064e06fa7a5c5ad0d663af27a4cd010c4236127a2c3b702620e748a088809a4f111424782f91a4d028632a80a09e7b122c70c4f398062008c4e2871510a10b3617a82cc9a0f33543108c969713341c6ca8b891b553cde04c80d6854b0a947bf4c538d7a314a796d0d70a35108621087d29e573cac7fb80df1ebd3cae07280dd1ec53c96289851100693c8e6ba8d350b22366a790c29d1f4a01e21e2c64d0bba0a5c25343bd877a0f1278fc4b903a1125e24b917f0701158604d85609c47388c6bc4f1d80da013c8164079807603840b180789e3703e427d4db79b7e36da4e2c38d13893c5e1cd8fb29e2b1acc28385091d760d7a789c6a70d621822788c0b70cb22e5a785c2230fd1165e27f858b0b2d08862ee82209def10e421781be9de316145fb4eef8b0e2ff2776c58714c53ba658f85851a9539f67a180350bba23a26b4c237063a39f4349816b060e12d46b44ee78b0a295208ac14f02291ffe33b87fe9dc708a411a80349dbf32dc30c8cb29db332e42c38af691f323e45624ed5a006179480b4ca999523bda413cbfd0b0e2b5a3fbc5350fee209a768c6a70d5a1acc8004c35986a2caa767c3c90ea93b0e1e4913698a71afc35c8c529d83151c2ac87809d7f38c46b74eb5824204bc01a420d83a6083234cc23b0d3138363618e0c9bf3127c828430581be0c12040c0e3010137be3578dee945f12fc6fc468d81f21a323bac6590ee9260e38689828c0f1b4c303448182fe12022f4c6e5145d085610a85e894db036c53640c186420302759c0391f51250e3698942853b06a414e42bb8db60aea4afc48912bd1e2632487889d53191c7e64ea78dca1a84354800b0c1a136c373912105fe0002126c0f7004e000c1264e9b80da3fd2743c3451eb538d63108ea89bdf144474346ed8dda3de26dec6c31da90aee35c82ba9957) (q (ReplayFast.packedGroup 6 0x146a1efceb900060f7c56986e7085e276a4fec6d513f90f7e12d86d507220f7c66289fd8b220af441a865b078628b24edc5051956146c4d5c91b024a00d21efc3310d7a3ae412d86d50776000c1c886dd228e208c08b87a50fd2088c7ac827b010a1d341c0838507be134c0e5414d8b1a1b6c4d581fb072605344ed49278dce38843bb408984b61b541dd81fb07260224155827b0632249c35786a90bb21ddc307812903a1249e1c9808905560c4c12d875d124d276e31289db0ab22f620a6c25b0daa000c0a688870252020c0c449db84b61b5436d89fd044609ec0448a1b13b6337a4fec9fd1a72290c64f49fd84b61b5486d88230f4a1fa466289db8f0a21341e1865b1e26113a4ecc6db0a8606fa4d5c559037d25de477851a90fb161c595458d92ee2cac30c8b2704b6189457f858d16522c7c1c88b2f0cbe2134585884f10fa203a4bbc9770b0e35d430c8d7092ef25dc2c3881e92ef0e4412d86d500063ae44988587196235e45fd83310ab22aac08d8e5892630cf40fb87fd02060e12493c6d50c123e7c22b867e911f3a1c7b6484f84b639ea3aec6d504b60aac30483130cea000c13e832501ad163636d875d037e207c2c686251475163636a85d504b6182432d8d9b057a16242c68d571bde270a40fccf90c4a35d23aec75d103d21362c882bc903f2c7c2c2842f13fe352a3fec71511e91d762c38583085e27fc58a473d8a1a224a101c203142916b618185ac8e5b161c67d45e7874621322d6c3c318710ebe471851a81a7034c0608c45075e2c1450b8b05192e0ccc69083c90d8a342c2c28cf50aaa260c2a08a9516ee339c0a085ad17c21d746fb45ad960a161467a86e70b590ebe069870d01820eec1d78d010b06389c67a43af8776034c38680c1188a325c69083c91a163c5c5f089311a320c9c61c83af16ee37dc1448994875f194c87580b7234d0da63288b8a86bf19b45c54247a2be0812060c24701a6179c1af913b104620843dd873d0ffa0f2439683af0b1232040c78bcd018204c4545889119b615042c383688ffb323c4fe89ab0dce260c2d689768e7b44ec4108aed0e5a1cf464089d88e7b155452688910a822be21afc0d3048e2c1c277835e84030edc818406d840201b22f3c247140a034c1238c472276208c3d28adf18461c344ed85551596194442743698316063c0d08cea86bf161c681424781a62dc438683bb12622de489d882121ba1cf440f83c9111e179c7ed8247190203061e4913b10461eec5ea8a431c021e1c11180c116dd091e1e4913b104243747ed83330f5e1ae41b482471d1e208c38683bb1262320432d87fd0d7233c42e28663177e0d7c67745e7866644ec41087af0d720f241b482471d1e196c41187fd19fa17143318bbf19f60d7c4938bd686bf04dc2f382231e260d7a40fcb79191e323440f89771306160c645481f8e1a0eec4988c932276208c3fe81370b06322c282851b0836207c64d473d8e1a389c39e4b798e1a0eec4988c991a1a311c6818d1b0d7e171436e88230ffa2efc65e8be31c022de42c1898319ed32f61dd8137103e179a447c3c9111d2dc627780d281830a0406049278f4a1eec6fb87e91fce2dc411182810ca60f046f647e387821f8a069c0d31a42311464b8927160a161467a85871a0215542a08a9519ce1c9e0a0833307921c9c6e1492781a6325c6228d0b1a4235945f0892701a6325c6228333197a34826b2c3bb131e04dc471839b16a6146c1b08341067e017c431492799ea32043d187e9044608544934c81879243743928c81226d21660a088588e4f1ec439387bb1903162464083ae997b0f242c18d010a8215546738a95028216543934c8183160682322c3c91b7a191470840d383e2286c0698c810c3e32f467f913b0e5a160c411858919e61eec81581a0997b155454988910a823392640c3c91902223e67c878519be140c89d88230b061eec4478cec9903155454688910a82337a62cc2891391265e18c8997106d30ee18c8c398e1e07fc36f4c1987360ef240fc223103d2136387884c982f20e43dc4bdd8ad61cb25e6ccbd19d9034e0698c3c9437343450d8d1e978b344414f45ad876e2532098c1310b592d862818892959729c47f98bb29477161c57f4a278b0a33ca50ec1a11515285e2c38d0094172bfc2c38cf8940b2b7c2c38c3a93fb2bb42c38c8c93f7245401a49db95be161461c49ab95da161464549a781920bf404582789343454c0e7499d885200d24c2c4991e35260648d886292ef308c5b08e011789254e62c87bc92970a0421b4927924e2f82086c3c10219251613d894504ed252613d827700a62516078808a83e307c464b493d826e271249cc6af1291249e1128b7685170c9414549238b0e2c12002c0051e5915860028560923f001479b4911800a3c92482c0051cf923be0028c1891c7001478a48dd800a3b8a466c0051d6922fe0028c1690e3001443848a9800a2f72451c0051ac9061e0028186912700147654887800a252a43fc005144d21b600291cc8cdf0014337484b800a212a39ac0050e691dbe002876e90c700144314857800a3d9a429c00511c50a2e002828a8b0300142c04845800a410a421c0051f810c7e002831e902700147f44791800a2f32213c005084d083e002820e8ef70014466476d800a3d32270c00509c11d360028f4289db) (ReplayFast.packedGroup 6 0x17442e988cd0a3520d62a1857b0a8e20ce55c861d152518c62bd80590b9a017c00b89391e0a3eec1ee842d044638ac28d444f851240e44848630802f394436a825b1336136c17f8ea7000626cc22780168fe71c3c87347a187220c643e8467f8cae060a02fc6d70006173412d8e51109e266c4a18ea708be3cfc3d087f3101e192402f867e901f08f4116803480bf0bcc73f805f134d1fce0018e371c5208f401a47a18dae096c4cd845f1ca2000c1cb8f29110e0bfc11e83068c1337cc22bc58914c1005e2e686d51336182422b80168bdb0f3c1bf40178daa0bfc00b903c87bb173436a80030bda39fc375843f085a393c22c43d387a60f723aecfb5000617ac35786a90d4625da2bdc4ef0af511d623a80008af713ac2bd46ff8dca173c79f457b8eba1bfc36d80591f7e193c00185651f6a10e40508fd10bd61e243e6805b0af6214c42d814f0dae3f144d8895507f11d7602c864f09e51b1e3638003201621c444e44f380063ed421c80a10bd6174c46644e389e6138c06b46ff9b9201622c6d12f020d157e31187a08653161c585405980b213bc19441f18de62e2c26881f0865301642af832900060f3c26884f301ad0ca6194805907220c9c705803707761032194c55f00b2000c1c981310b1a0f3c45183270006134443880d701e60ca413e837904a6062409782448bff0eec70b458d8abe01641938393006e163418a82fd138116360018813006d157e1b480588a77388c6a5452780260dfa27fc70d11e61a4a10fc21f08c913de2828b6886cb0d941c244e78e1a000c195903f01ad11e637385050d6911d66ea8a2888b30e8442b43df89ce13dc06b43cb8de63e3a1b8c3b905a50d9619e837102a6040c1ae433982721fca170c6af0a763e7a02fc05f1cf107c627c80d6827b04b44c040898a0a249a041c58715f101b626689cc80b301644ec806c80b301b436b80590c461b6c001825b0722250c4988089143607c465486b9010644ec52188231042088c2f1894913c9020e1c8825b0dae000c4c48e83110e1ac4789836501061d7422f8a1301ad02261c8845880db01b41ef82e080db016430f82e10c46149c036825b0daa016430f86230db6000c1c883cb143632a4498813d08ea33ca036c08900b2187c78286230db601b41e58a931fbe07c209ec4ff0daa04f42ca86b1067101b61c882e10112069c12d86d500b2187c311814b00da157c2c686ff144d0f2e2a882e08113096c36a82e100b2187c36d8003072211e40448c3515b63ae44984089800602241e58ca888f3016430f82e108f20e4402c861f0c461b6c00183cb0fa2286c0f88319148e2dd2293c55119c911e62a88c3485c3016430f861505c235ec2c380590c2a187c1708b3300b2185430f82e11a7a11e46bd45218a36225c664447980b211e449e8efe88f3016430a861f0b06357c35e86db037e141481b8cc885c31b6c170856500b2187c31182e119fe1b6c12d8ce514360e5c4fe42e180b2187c2ac82e10daa000c12d8eb908f234c455786bd072224c465b8fdf180111e62c382e180b2187c12d855905c20e4423c8b2313fa2c3a19cc6b90daa3e7c30484410cb6149c19c8e0488f30e4436a825b08f2196c7538e8f078613966eb880f002d11e612d86d5000623fc30486af117e11e428d42e180b2187c59f80590c3e02246c38d47183e335c29081170bfe3a7a0a6c6e51209016602c8541029a0b821efc6db0aa206fa0a6c4e51b36139469a83df15661b5435e814d16560164001855104b60e446608fdf18160cf4498813d08ea355a3f9c12700691bfe6f7819e8b1b0ea430584d70f15139627282e080db0f3c189806c89cb189402c84e50aa2337a272c6bd0daa18940a680590db6000c12d839107be154450d8aff03e22a347ef8bd9067a24c423a813d19d911d63738def143d0f7e2aa8058827b165427f8381070a0f0c09e86fe82970d140a5414d829a0b8636d82e1037d05361ef8d9b1a6a1af402c800304b6022460583bb07221c3c0ff83cb07ea0fec66083c3079e0c9419880d7029a355c27f85950fe617047dd845b1f3d0f7e12d862500b21b6c00183bb07221c3c0ff83f507f60f0c1e7832501ae0f2c50d8cdf029a33b42ca883487970eec0ff83910e1e0fd41e783ca85c3154402c414d9bde126a02cc059103e150c02c858d1aea18646b8808917f6207c75c86d504b6000c69686bd072235e4658833121b6451c5218821022e088c2ff827b1a9602143a68de480b3016449e858c81131b5433c83bf067a000c4e28f39071a214412d84e5070a250c0a94059829a302c02c89d9029a363435d86db037e156455986dd10421fac69a8cc12292045c1c88d9b1e461e1442683c30bee20cc296851b02be11e42438f2e80b3096c0a68c0b0b1a0e446cd8cc10662016472c89fd1486045c69a82230a06150c4a4851a80b30eec12d81fb011204b449c81cb03a2146c02c84b11d32000c0ce883f030e11d47cf414d8b1a24f430c86db029a06fc1708c071b220cc472c8583022e17fc6a9414d8722053431286db04b60f7c22c81f114362f641988e591486160c08b822319da25246f7851a88b3096c42784590baa203c26882fe87bf096c1c8814d0c4a163436d83df143627f466f43df84b60e441ef8d3917ca327c35c91491486160c08b82231a4a09ec28289db890e)))) (q (q (ReplayFast.packedGroup 6 0x3832174c5871ae635e448b87b885cf0ca469642bb95e6161c65840d98f5e05046e1836d04120b9c06c877d0afe17242808592849b175c22a84230a223eda121c0c70d32109c15d42318ab2031a0f7c0c70ab209340638059046207bc63e8c6f0b8a150c35e824317821b744118821085e279461841ef818e150c063842f0d7e09343e786dd10561ca441087eb0f5e208c40387a5048608c40f788291b16364c08b895b1836178c74c8d7483df093435f80c708d61a6c5348c0118162fa42c186150b8a05045fb8c1b022e05940b381ef0b6214b4294869d1b860db417384c705d212fc31642438006031c1df863084631d7431841f9826e07e428d82430461209e5158817140d18c631882bb0d33031c21986988eeb150c0634631818e15441268059104e2ba4529863116560aec1cd80c700062c8c2c18543085e2c6c5878c1b0a0a050409c8991024e1dd476a4827818e15441268059104e161c6344827904e093406385870a86361c6988891196d209e1268587155d1dd638a818710e518c647f8619200d0aee3e78775049a031c02c88330c32187c45182bb1c96209a15dc54300b2392c15d8630906710bc41988e518022e4c111822513be35d247fcb330c2a2caa472c8e51066362c60048e5906631a22f3c3b90632179a3bac7750f9f13a40634775818e1dd406380590f9e187c451c42f0a86228c5fd8c63163e312415685591555228e2c18587162a2b5440f8ae28f9f0934063842f0a86016435e87ce910f2c8c2c28d4e90fb161c58747cf849a016436e88230f4a1f3c4198c691afe300419785c51d2520ce2c1858716362ba456d881f9836045c41447cf90fa35d235ec6bd0d7e3142396c0030d4a3a141d0453b972214ea35dc5731e410b36166827885771aec15d457b99021e8a1dfc39b077d13fe193827f04fa029c17e82fb09fd157e3f78b6706b90efe09b83bf1ee60d74279c435084a1db21d7c137075d093627580c68267193c3f34027826608e4115802682670efc3e7836102661db2013c3bf004e1db41ae42498192032c0fe83d110fd031e12680c70db606fc2998248862310e47e8424d8492194477082011716093418842bb8d7a1afc62642498abe016436d80d30eba157c063857b103e0aec39586bf00b21b6c069865509e60ab4124457b818e15ec2af8bdb0c2a2f647df857b0abe2b3c2c384ef17ad15ee39680031152157c2bd472d90660af42af80c709de282c30a872d160120ce45188870d7620ca451c8870c2a157c2778a0a910f0164063855f110e227461f488796e630fc7008d048abf031c311861d0abe0aec6038fbf0c3a2b5c2778eee8abf18743128623018e157c6c688870ebb10e43ae48878abe031c312861d1666016463b86bf0c46363432a84f3055a2ae22afc4ef110e000c454861d0c46031c2af85831aa6225e3288e0e857b194c15e488789de221c0638897113b1afc419c4390142045c41948978c3a0164572858718c9221e06386230c3a2c9c2c384ef0abd21163298d68903f2c0430c8b028e57016461f8619188508c611883a0818f22cc063857b80b2030636d80c0818f15ec3f8857b103e2114312862300b231bc780870f0632221c0638c0b065e0ab45958c390786150469a872b1b35221e2aa8ab28af722cc2bd481f9166207a299c0030d3214cc8ab842d067e0ce2430c23b1319207e4228623103e211431286231b361894311805918de43644108cc121ba0f247ed8c811aad214651280368af7211431286231b36188c312805918de1afc36e88230f7615ea426cae30b0e318a422c3270e1a000c32886930ce6138a41ac18b013e1d623cbc4b50dda1fca2e8c0c904b23bca2bdc6250c46016436d8b8918de2e644448cc087bb211401b432d84ca09c41c242bd846e1e6a116c5d1045909261248a92845b10ac617405f8b9a266c2038e4c80b3016400bc57b045a017c21987890d32150c00b82bd0c3215445fe8587084e2b5a15ec05900be10cc34c857b045a0af42138ada857b15442c38c0080bf08b42bd80590db6239415d86d504b6394402f89391f7a266c7da842d08b61924426885b05fe1e5c6eb42bb8576186473042bb97be1874609422d8af6016441a822d08661e2400b82bb0c6108b602c8439106a08b4312861900b21e241968ce10576345414982bd0b2a33bc60d811722923242196c059106a08b4312857b04b6394449c83dd1d4e286428d8223065a045c72c88610d7a33a2426c78900061b542e6825b1ca224e47dd83dd13363a9c5098cab0062007c22d80d7000a0bcc9198481055520d611686250c3215ec02c805f0a86345421c80590ea23f4408b822315f908b602c822d0a4310e43c4422d80b208b42bd85211e0a18c64ef80a1044638aa116c22d08720162116c5210af608b430e8d1719ca347c331913b057a208c2c48595100e33cc41f848b1be508b62bd85211e0a08b43188059106a2ccc3aec65501423f44092875c8a43150c02c85210c3a1aec21c857b0a06146c08b91491929148602c84390af618c46d386b90a06148241ac11b106721841118fd0845b18c42bd8835045a15645638abf15722a6c331884d0aa22aba213c0030caa02840928426845b18c441a857b1066016421c857b1e0a01640018851044608f41168861022e001242dc5551c71214600185ef0d5e) (ReplayFast.packedGroup 6 0xd8402780f102fe022a010c1ef004205462a0808280430e6c0cd8020801f000418b8a2904c2003a010c0830a8a0edc4be815100420edc43c81be82cb39ac0384151804223d419e81f701060e1404e84f70476142209cce0306c900860a880830a0604c41cd83b711020a4c29b89d3024e008409c88ef06aa1f5209cc13107360edc88e833f02720c4c204402188ba00820a8c1f502620e6c04183b711020a4c4e981270b7e0594115871502720c4c19290fd02a221b473b86a31d8d05961db839b11020a4c041850302624474358833f02ca10644c281388b7f0e6c44083b70526020c2818021106614466fc84190942142600a8bf08813447413d833f04bd0086419802106820cfc11843658da6061c308435b98720c047ba91f885e3217c39e803484771b942ea80208407413c2df40ad815a13ea100c6a1066d020e0f7839b010505b66608d9b156631bc4488d34810704c41db808308120c9407782031136159209cc27d10a611845e7870f1191020e0418139026214242b2413981060edc4124083876e05b410088f5223a0d840c8833f02720ce42148201010609ea0aac2fb07a1020e0418201223a154c356833f11ea04c40aa870f076e16f42da83fb07ea1a3c3f78bcf1cfe068400a8510840308ec1008327076e020c514894c847708ec0b6835a84770d941db80831ec6145c2a9870f0b7a16d41fd8261047606fc1db80830e1e0fec1fa82f1110204c40aa8f63024e005441981991e0e067c288c0d3073a19746e9439d958a188455a4365810608ec2a9813106ca096c0df436586ca06fa041c1310aca020c400839c82db04c40b640838262159436d80830a21232643b803686731db419c48a58c9a20da2fcc8a50bf217ec86348a5a10e17dc84644a78fb2129a451c2f9053122862538465013a01c244dc3b7073e1c241fd45bfa2220d821cecdeb09fd0da62df840c82f30e7438683b704de05e41fd83f322822204438836890fb333420c487781920812439c5d70c16226420c4861856e3a021b2c3b7067a1b541c0833d0daa0d92429c27d179e0fca123c3fb048e0fca415c2631c9919762d886211a6e35642ca8d9c8b6335146b585951b5d1026657808b02720d82101c70f04050d6e1db851922820644149c519085216c2041c55306b6154c752800b026237ac20482930cba020c66e465d873e055480f882b13c64454469865c90571f74299865da1920f342afc523218d102667f8d1f1526310c6728e5b19290d6e2048ea5001604c41cf8deb02aa3a941db855f13c644541e6859f0d4e0d6c1ae904f0a3219722afcea50e120e7c09883b702aa14cc1e6859f0d4e0d6c1ae82390a3219745128da28813102443e8d30881304c4384839f076e10244f1930307e51026098816d1d4a0e7c6f5917f076e157c09881550fba14cc0d083cd10561022419c6b10bae176419cc33906b920ae4198141201a4064223882a906730c463b88ad16b520ae8f88b9e903f30fc3098c3c8cbb228440f865d0cbe350455e814118f5207e80b846d20311f762d5853381aa0f42288c5110aae2ce42a887dc8a2304c4288417982f2368a288c5110a662e223eec5871b011f3e71f8d808a2337ac2a2855316321f3c288858715ce2944586872716751f3e5908aad18ce360c65a8d2f0b0a1c9c6a6477d8dce379a3bac8530e9a23a202bc00d0a9210e432a8f9b172e015c002816b01d91af67bb810d05da400222bcdf308ae38522e0c5c111911a7611182b28243152400688b7024204bc42946998fd2309a318c3c90fb9178e006843902d6090400245cb8b0e2b6a169c09b012e0b4a2e4cef115b516c60b2835c8b1f27b42c388a48a5704d409288528a53049446e451195ea161c65a42ef85de097a1dfc2231ef105963598164817f02fc1df450b8dce1dc2055c3b9015504c61db813083f302fc0fc45098dca34aa012c5d90049141e327890a8613037c184419783be065a156c6bf0559140618189ce877b29cc08d8ae282630e6c430813083df04dc05f839b03dd05564c8815506822d4a0b6c39b077a04e418c816c898f007c05a805d172d12be20c86a50c190c3616a82d3061a0a820b6c23302da0bd444d823304ea039c045887701923b42213cf8704ed10265528583155d0ebe62e858318d10e363738d9f0a16224a1c2c33d0daa0e3412d8385029e3abc38a42e980024484204853e85cf160c121c587162907be47181ee84630ce438a836083df3af40134165867e0ce448a876c8233050478c8dc280df0e6c1db86b30a12141c03740d9846e0c6413f40c7825a240200ac24300b2031c0f7861f002a03645dd85510a86312c86d88231c5e1e94282842f0a36045c66940d9818e154406381ef002a000c21783af0c3e0164426401584621f3c12181ef0c3e031c173842f002a2aac5328583105212bc5504015818e07bc30f861904861f3c1738775085e1afc36e882b0e5220843f590dd08d603642c182e90282005408b882902ca1a6c2d88e57181d00560a085830d7e146c60d84fd15a635544df89bb0a52256c2958d8b1052163c2e585c9089a011c08c801485d32f9440f8d2481b31afc36e882117f627744f08d731a5a0cbc6c58829008e046406c42e7818e150c0638003077e1f3c0f7861f04860b9c35f805921b2208486e82e9163e2ca459783298cbe)) (q (ReplayFast.packedGroup 6 0xdc064819d117e0ddc09c41278c960e74093887291031c3c43ec3bb04550886372834304a6084c688822090f30f3c2764455826a11521cec64b073a049e59b819d024d129e35786b3111d128660d8505123604942538034886b12847fe421f84b61b5400d8085086a3db413d86b31c3504a61dd81fb025104e60cc803505e2117409c40ad900a087c056471589461c52439c9c312fe219c748856090bf14140134203840636b220bc64b1386128c20b485d80b60912287c343135d045628781148fbf026c04b82d080c71b9403147d585ee0bd41c042bf878604220f7c6e70a0a37e465588cd13f502f621480bd094221f2058c1ef0852128415f84ba80c302c411a8085086a04d4030402f805e0d0c1298f6c8ef31e943dd87de8e9f0a5c0864529848a08443bc44458d5e01c40ce8b36882f105c22243af894200d21b3c00f066b005437284f30776192c87b80150c46000c27985e1066a030405b864b063220dc21b8295085e3ff41b384a10a510cd61d780150dca1c3419a84f2875f188c2f080c110ba005430f8f010dba20843f585430efe0ebc5348c0117822fa47448bf6875f3c0436e88210fd61d3c3ea8e01075d217631185e10ab2030210fc64b01aa1274268821e90b7168c1454853a2c20fd23cbc4b30f2d0e76325839c90a303cc0454843826a3aaa419cf410a351ff6421900a8fdf1a8437a412982523aaa2edc3bb0746176a3efc2911bbe403a3eaca5b16b62e346de8b808eff15443da44f38efe187c2f08623002a1f5406087b509e51f5627580c08eff188c2f0877e8f6b128c2a18f8b107d1dfe2a880c08efb016c3bf813a8eef096c2ef4771831e2bea3b6c64706bd1d3e5d68e0119091cf61938f588d0f151c343436787820d9a0fac6e703e9046636581188e2b1b9469346a7801e1dda343c55b10b513260e9896a832f13240cb468187763ffa336c3c10ef9197637387e10a0a215a31bcc1b119a15922edc1fb07f514ae357852b0a350e1e17a8ed1054200bc1c3442d887e10b43ba45bf803604d44d042f185e200d4359845d0a7d162e1c9803702e21d3a003c319000d03c607882d48a7b390c3d4453b894625fc2688d5c8a6f1c3c7ff4533860e0052039c6e500e5102e20582130fbd015e5d280568a4f1ca43da45118f120052173c2e71dd114260a984d30a26009a27cc687055d13ce44385870b062c6a257cacd0b0e2e52253c911093e3e2c23344998aa22fc2240c25304ae064219fc33f1b290e6e1cd8b3c84bf007412f4455886a306a076cb9700aa03b20e4c6d504b6072220cc2610d2506660388198833f128c0cf441789ba3572209c3031c8110262ea8dc6832f04040cb43b78502062c598439d8b46128c6ae439b8b0e3612167c963059e11121c7d1211ff90e1632c830c86cb35245648141190d0d865608ac50cbe2b221aecacd0b0a2e3a1acd13d0d4a146a1aac4f9195d0d067f782ca824f17740934199833200d219fccc305122e6a19ccf8b13850c5e68484ba824f01c4093809b11410bbe2ed819992e20662093c00b00e218e431b80cd024d0b2e13f82ef04f50ae632587b31146111214ccac51576184c55a42938a76356c2c18d7884ef161c59a424d8456005211cc2390739091e0a08d44847318943118ab2846729542c38ab081731b3405c42319f321754754866d1f2108ae3728770840736042c88d42826336dc864400f8262003a0f7c5db0331064614c84a6801f003c03bc5510041003e1cd800f00ee08cc01083b706ba07dc0c886b309e6146a007c137001d05e62938036824f176c450910b0d01003e093800f0042155c0bc805917e1066625087b282f31f846fc87fc801f0084275800e80df070425d400f83de003a013ce6d0929003e01381790042155c36c8127076e220403b822b073608c4212806f001e0d541198239076e091c37486b5082e21720bcc127076e220403b822b073608c4010880102f209345f84179824e0edc440807704560e6c118802108aa01bc2128239030e1064250801482ab35dc2c38b2c801f07bc00740af87de1d62007c077110208ac11c839b076e0ce403b82390042150c2ab888100de0d54137800f07360552007c455015e104c36c800f0d6905562128261062609bc0aa86d902f210642ed84f70a1105e620b819b0d690556018818710e6128425741518932106205fce3105723afc2c58d4880ef008405f8076810f160c6b0407780420e6c88e86a70b3e23d44408077076e0d8427986ad0d620cfc78e80870d6612042884077873601dc193827e80ef0e6c13f839b11ea0c4c204911d067e0d0435886b3110200841db823109e6115403b841909420662013c543004300840a8802680431ab43748021076e0e6c88f835d04de44441ac40278736009a041c2cb05aa193480040278042020c1db8179004e23d40fb886504de0994888889b071e022c43c80c5070a06fa013c17902aa04c44408027003e00841db82030116032419283d1006d05e67708021076e4444101817906c105560aa8021076e08cc18c8c1922220fec37782d502fe039a0aac02102aa09bc028819101060edc13b835d0d661a9c3b6829310a214f429981770a7e37e42d44293804209bc02883b70406022c8af803684ef00840bf812b0041055601083b706c24444149827702aa00da149c021076e) (q (ReplayFast.packedGroup 6 0x37fc7458e0b070613fc61b80ef0786453c779438799120cc40e48ce901f633842e186f307722db411286130fd233943d190dd0e4a164c27e8dff171630dc32d83c9245a1c0c0c585710b12125466d43839d16061427f4377801e2f4a0e4c37719be07241b383828393003c0e4897904b601646738dff1d4e156c03943778d7a0dda1c1cea519cd090644483c90e850726120838319ca3aa40e484a9136907267528ce719be0d9c1c18ce5039209021c1cea519ce0e0c30f8cde870739441bbc00f17a630dc197837710461e941a6837f844637621bbcea519ce44ec67442419d4a0054673422f848208bc01a437595920f24543436980b20d9a188cf311e6615cc77542578422003c12240ad86d202b4641821f8e1a21f2056c2570d0a0c44575821f09463ff43da80ac843f0c4410f436995d60c463258587062231ac62f84a30a0a126c1b4837509de320a1bacc790d0a184c6ae85cf18e10da62c38c6b0622317c251864b12821ffc27041f9886607e21aac0b71b6614142f1816b13550d46387824a8623160c6358585043f087c5754257885e10e412b8c448533089419885c503163d0481c83510f79087e10f875d18e1087e277821e84af1884638421f8aa2320c3108c44841f29741448a8683e30ee416a868f1e3505668da871f0a4613140ac80a2835b0f341f880cb0e0d060e1ec83f0810b38740b0846f203101ce03080730aa210cc5c3808481b33df4213407380b20184229807301b20d5424240d987220184229818301b101ce1c8806100e6114c0c1827d064e036617f820f035901ce030807304ca0c42039c06100e60e4406c8551010b13ac02c8deb07220ddc343407380b2096c030839108a601cc7df820e80e70184229825700e6193c0f8870a80e70e44229818303590186002855108b5001622d8005062613b2002c0730722116c0308deb000a0e740bc407388b6095c2764005810a0014129807313b50016243800480c3116c1c880610daa096c155802f063209ec10f824480c3018418984ed08b504c68228a5c80c30e44030827c80e71a94253406186d20dec1ba825308b637ac1c885ed06fe018409a8125074200d403984151f1620fc02c813080c30e44030837f06d2116c2f689591bd62d9c42f80590b4e02fc6e9829886ff0da422d839100c217b44ac8deb1bc6016414c406186d2094c1c883e107ae018427a837e8263002c2d380bf02610dfe42e827e80c30da41eb83e106f60dd4129845b081a439c1bf80610c9a0e8400286b5084a177a1bfc253072209fc04484a486d30e4413e845b0a1a0ee41c884e51f4e0e0c12b825311e600dc13f82350a3e0da40fe81250382035c88582d106fe0e1a28fc39109ca2382286c39109ca0e0c12985a104fd13961c8803702a6043c009903488b7116c22984d5879e13820b9c4dd02e5120684384c52115116e1c8845b0daa096c272445b88a637ac27781be88a737ac2b2435d8a1a3b1c29f84d50b51054622d8150847b1b5c22941838cae08dc6da899718da060a08ac3450229083e38783bb114e37ec4408720837b19542e7853a835b155417f870f1bf6195421c8dcf041e399c3e680571b6e002c14f8517037a06b42df41bd960a2ce459a8af7162208f456641ad801636dc0de8beb1706350c69f8ca30512171c1988dbb0b7a06b482b41bd8b0a36dc0058dcf0f9a12041ae853716d2122c2de81bd0a3e344c5d08ccb1b420a2423690ac8a3f174c2238be1192e346419882891c32147c3f641bda0ca06b40de905286bb359c1ae8d6119ea08f4656480f8dca19243f947219b6e063412545bf9a4235246d48f53088e42ba240cd1d175635146d28cd51b5608f622385be841f195421c8e670b9e17c4240823d0046083a2e9cb770c362e82283c5d30a0d1bee275805e8d0f362469986c31b0a300c5ca8f5b1b0232e419886871c9635f2343c65f0b8e262c6dd88090c86062c390883d09fa225452b86fa8bdb0f3c1ef458b8b06162a240c4810bda06421bbc4330f121a1c2c18587101e142460d8879106a0ddc588487986ee2cd241ac3770b0e2d043e784f70b223cf2407c75d16391a1e36a89b31206096c2e686eb2051162e0978cf480bf017c2c545d38ba60d5a31bc64f1c520c1c37f867b10961e222e9c23d0c6d162e3278e29064e26c426884db0d0625547b58257062a162c77941218242174c811463784b6250c3a68fcf101d141e24289b109a208b411e86d7101e1d3437f814f1ed63f1202fc6d500be26d226dc5cf0a0d017e12d805e825f141432a84390aca399c60d86870c6e04bc26d4121845a233405040bd8b9e10e40908e67047a0e8400280bd11991af62e6822d1f75136e24f881c887b0bbc01a880f087a17c217fc5cd1ca2096c7cf84db0516096c2e686d51ca23a9c7438f9f09b63d4440784070f1217ac17f88f28c1f173c4bf45bf851242ba2d0c2450f8a386a252c2450c1e16fa250c8410ea90f6647d83d8856b1ea43d181a50e4a0ad441a900e88a70d147e441398272150c284837687f71bbc37983fa873b0f3c276856486ff12942128452804f134c0134377885e150c250825310f20dfa09cc5050dce246c2b286d710b604e405b86bd086e1684114874d0fa904e636b8897001e02240df885b0dae141448d88970dce096c655827501ce2894045875911b6) (ReplayFast.packedGroup 6 0x13e03e8f0d02b6013c0a9810f01f2014c28d415388ca3f5c07c8053195e41a471d90850bca054c024851d0a72421c24083ff08da10843cc4053890e014c4a2826f1de5013e03e8f0d02b603e402781030f9111962a1815280fb079c0ad807502c6316c7eb81030f8e058c7eb80750a3242144459087007e0384229873100f9114e2cc81ec889f109484444418a32421221ad191207510b681d866b200910ae7868471210d03e607c80f304f90f160ec81d52116401429a86c0820f041c47742118946192c1e482110cb63d5c2328589050244dc4998fe685ff0e4417f43b783fa247a1bfc37f1b150e7e144865f075a261c37b869510821ee21aac2af108e1e4a075c6b10d46177431c866f0219020e05b880504e6128c373865912fe0f1423286af0d621a8c14a8b3701d619bc04142f78c1e196c1084299873e200213bc9111c8a00d2139c19d0a262cda120c5c510161a5c4c3422f8e6a086e7bb8e53086d084636283c90dfa20e43dd8fe7076e48b20fcc2230a6505ae304892c827312c4234412f8d524042075c0eb08cd049e093812f024a04e42e788030f1a08bc3a78034827310ac21a412f824e1e342f14127816e0f0432b816b046e0c32063c70d1811021e665812f024e195c1dc808705ee2cd2043cda9025e049c7df80c7101e35f45108086818f031c63c83c9025e049c32b8a211b7e002c75087f31afa021e1aa8086824f04bc09c81271ac2160c7848d7c824f04bc09c8f091afa09dc0978983027219342828f090946204409341399b1e04e46d085c5018e31e41998da91b6e1b141e486fd10721eec40388191dea13f4245856d1ac240ac2344139827213bc6be4139825e260c043412f825e2cd422981391ac204bc2424139827220c4665800f182a04bc0638c791a7e07e42aa8aba83f32cd430287a30f5e38441e48da88273003c60a812f166a2e840638c791b42332c2aa8abb0c0a1e8c39288891b5104be220812f174204e43d18725110204bc5d08da104e6332a09cc1f91b1e031c6fb8c78825f35f42c18d61112e04bc282891b024d04be6be85831ac2225c5d080c718f236846658da91b6e1b1412040c7944204e410d870d0e1e35f406385831ac215642a3812f037d031e6658211027219e460a81fb0632031c434818b07863e0c8dc421b827208444e3821b1afa04b42ff842d010d086e1088139138e0f3c51084e082730a6410d8139174236a42278d7d1996084449e8c1505221ea432183bb0b06358411586e7112e36841258da518b2363a227cd7d1996084449e8c1505221e8c39290dd0f52190c3868da90b063584282891b024e36846db8289089e16244d14139843635f41088a21094a1c342c18d610a0a0d5448d8127072204e2252c2991996084449e8c1505221e8c392833107220c6436883c312960eb210dc211127a305414c870f03fe0f5c6d0821b1742126e1c888d0843708446658291043609ca14cc2991afa021c08b8c1b0422225c77b442d9b520f0c60d86e71afa084466581f7182a0eec51084b90cce072c0c5819d201e46e437b88410eaa34fc2168d8f016e3bea14cc11704220eec0ff81cb1f461c3c0fb8c15199602dc1158ba11b4207e414c8d8e8423003c10844858b0a2cd222dc3910a0e1bea1e6c00b21510bde2c385851afa14dc6b04211879a30520bcc2f5067a07dc1c588f5042221843ea82f70dae05e21e6cb35079a2aec2aa84538b0e35f21e6cb35069228840ad85870b0a35f46b086e7079911060078c1483f3110460a81f90041110638783bb0456368466582890caa14dc6b08da904e61efc37b8643108213bc6d28db7146a15a44d1427386620a2481c83ad03160f0c61c88a703fe0eec0e58273022e073404f83030e1e30ec5d084411b1e089429e83528883092c66582671ba20eac172443d8a9a0082213d0c90abe407a212c40113721cec052440d899e035a0f4c1e90ead0fc6600861317f50f8600e8dc087b307ec18980eb099e158a19ac0151b6d09a6220833504d217e219ac5f71e690646641833518dd02f62b385a680bf17f47ad878d001e1b9402f80730dfe10f43c6800f0dca017c03986ff003a00cc3ba405f8f1a0e440c8805f05fe19243c680bc832319242e7878d072218dc4c4850f05fe06421ebc00f0dca155400183cd8a8201ca1c3c87f03fa035a12ec3871a3a01640608015060e088c62186bf0dba208c3d2892904b90e56144899505210e1e1c3855b15250e1e12e8c950aa633fc1988d1f1bd61514621818d079221621bbc5cd0d9a20aa12ec00f17bd06361bb80ef81de337c674818d0c9e09744d884851c52088c1c38c3712521e8c3928b6d1912222426d8ce2870f06346ff805919cd09760c6870d079907261e48986831b07246748ce119ca19841c383d7031a2db412e8ce30b8e32241988289130e0f246f58c36831b0f5c1c381c919c233a4672866101de337c1ec89bd0bd206340058c89072a3a841e48c3687b30f5c38480ef19be0e1c3368cdb0b0633721ebcce519ce072430c8ce0870f2be40e48ce119ca0e1c30c8ce6870f154c1c343cd81de211466f439d851223b414843878b0e3372077c1c919c203bc30a8ce681df072467080ef0c263392077c0ef044a0e72077c38719120cc43f487a30f5e03ba1cecb6d01f70e9436340ef839233a407d83a5064e))))) (q (q (q (ReplayFast.packedGroup 6 0x447eb8009075606547c2804d01d21b1c005408189ba3daa03dc03920aa07fc9114079a10e009c8448403097e401402285f908a1014e0139089210e40140228403097e11440088fd701fa002407c80a303b60784845903b210602641fc85f8808b00447eb80fd004e422420184bf001203e43e987d7261e443424981470146076c0f08363211640ec841809907f201a4442403fa00a421c013908900223f5c0048f0d00760114215803f0e39011680290870072415428e8523211616dc7c5403f8fae1f6c88687391ebe2f4201cc0111fae00fc84280490072009c844800900a640ec07f81a90ae6011408f4053807e0044419404583020a7201fc0450ade00fc81d80530ace45d2029c04f210e15bc78680111fae009c84480790e5e1c44517404f8a7205ea01fcf0d00223f5c01390890d7600e601c908b007e421c027846d2109013e84580f9007200fc84384b51f0a013c06e8052809f11c47864039a11600447eb8009009e0204786803b01c201ec3989221096a00e2040c0f9009e014c0bb8045896a01147c2404f809e009c844803f210e100c25f80bd089a16d404080e101ca420434682688103133c0139089007e421c25f8403010242142da809f0e6200447eb804900d6025400480f900f63c340718cbf05ae040c04b80d6820703e42678027009e16d475684fa81c7074c0ea842c817b02040139089007e421c20184bf0fa616d404fd30f004e422405e8490810300fc8438027211200440408fd6809f120c02740818a3a14d438e80812009013e0139089007e421c25f806b012a002407c9085099e122478680e10ff646cc00185f90e5e0f1404f8712807f004401ec53109b211f43644027804e11f401e902f2115009e2568f85004e41540088fd7036612a48428049001200fc0278f0c807b009c82a86e100fa1d6c910803c813f0b5c06b4081a21e3fe2013c027095a3e12013c4a900221d44013404f9116013a013c09f0952004407c801b004e11ac1d4888a804f03e400884a9013e3f5c071903b035e006c78690850092020200dc5bd220a0614244801b0aca009c14240e3895242140088fd70012038c80280fd0b4a422c37090870902028c29187630fb611b43cc40e382161d1a06ec17700890206004804e80fb00447eb80090a3a14e40a2900480df023c0088fd7001203e407e81e317520b5c48f404580223f5c0d980410012401407e875f00223f5c39f8524807f00447eb84a9095a00f48428f850e7e1d04910808f01ba472c2ce8045207600fc3488579200a14747fc404580223f5c00480ff041a160c264403f80223f5c01f8577257a147429a8ff9200900fe843806b01f2422c24081d9197e0b5c436403d80223f5c25680398a4a3e12011c57312a1004e007813a8023110407c801100263c3401e8f850072036c00485bd0b6a4154845802321121304200803f2076011403787e4808b041484480450922159c0d1406f8e661eb201fc1ab0849008e008802300de15041d4403d81f2004402280131e1a00247318e470cb200fc834803d0b7a16d425690f720aa422c84482c5058203840ec84c1012a420483e82d9242900fe00880f9008a391c32c8e63059243da011c441002216f482a85b5211603e40098f0d01c21204843800908de00fc03d872f0e3e05643cc90050a3a05bc011406f8aa20042022c0451f0a071c0088e63049d01162208011008a036c06e8f0d20aa13a48884045802201f48028045034e16bc00485bd00dd01f60228011034e16bc004810302de38ec84585bd20aa07643ca40138aa2004a037d05506fa07ca027ca6d01b61d4a009c17f1fdd0046009800901f2398c4af85191e1a421401f804f002201bc843888b03da18f439c8a6d00f63e1407182c7210101be23e84cd113e37343cf4011a10a257c786801120a9004e009804f82fa013a009c013009f41544af85191e1a4214008c47301c2013c01f800900f61cbc39891b50b3207b420e908707fa004426683c70a3a14e439b9004809f00fc004846b08fa01ec84384530e61004e3778009009e11ac2178543210a3f540099005091211f47869087007e07b43e5863d0e3e056439c823f2116020484687912101013e28c812b0de21bbc731804f1c26227a027c4cb00de4452004c04f20aa056c07c85bd040a069c02790550b7a00247c2807d1e1a00e406d8e63021e06d40e1903b0a324214709819308d631820c9c0091f0a01f4786803901b603e487e84fb2116132c227410f809e41542de8e630776043c241819312fa227a0c9c3bb00fa3c347eb815f200a00240ad8e63019e133c26581530ff245d40e74153801e01cc0ab410f809e415403e8f0d1fae057c80280091f0a056c07c9085016611ac23e8eb304fa421c39780030e6a0a2c1ff871f0bf212f422640b3877616f44e980270216073a03ec009009e41540ad80f9051e12244af85bd220a006c14289d3004f16f41ac90fd09f60eec26581cf107e454a004c04f20aa043c0598009220a3c32004c4ad211212dc0a9804f20aa043c0db903b03823f5c07f81a702b6398c0af900500fa009c33383e72116420c84084c10ae60b74071800882a7013c82a810f038a398c0c9410f809e41540ad80f9050901f6027905502b6077c84580278cfa14d408780270b4d013e03e8f0d009e40140ae895f1fad) (ReplayFast.packedGroup 6 0x21a085c017131e34040938e090b15040e077810304ba1d742778a04820703bc3ae81030d0a3114459872a8207154c50240ef820630f408580ee821f1554030410b820637ac61e410386c6030468581031a1a323c1e483630182342c0108bd9065e34342a2818d10b2156c54641038aa633e2077c0591a1503a61c886d081cb0f5c06940e381be038c60140df81be300407d80e481bf03a4077869b1806037c1b38bfb0b9e404407240ef8206300c074c0ef01d1040e314801481df03943f880ef17f903e618c8db5046e0c8a074c68507e23a945fe40818d9a1c14371808106ad039607c80e5180203a45fe861b17ad03960728103020b0c1c3c484a90cf5040e0748bfd02062f5c30b8bfa8207038c60180e91bfe0e9407fc48909fd03e60718557180503960718c031d4a2ff40728c0101df038c601861b0aae2f5a072c0e517fa03a60718ea518050396067869b01c6300c5a48dff1772004460240e381c62ff401f861517f5038e459836917f503861e4839e81bf016460140dd8a0a306c40289ff03762cda024c2250b8a0cc414487e9105e1a7c3d487a3009206943218725080a0abc31786330f0e037c0d782eb0986077490b40db98b2089451c40cf81b6021406e8f5b1962033c07040dd810a00542ab8cb881b701640678cb8810b021465c80db191a037461480e30c3a32ca071c00f06fe2f2a06ec08500b232e2042c0db1166021406e8cb6810b036c382864f0a8a3ed4608808481b732c40678cb90c463232067cea5019e02160428cb101b632ca042c545010a038a067ccb3196e3b7c30d80cf1971038e2ad8a7c81c30d9c65c40dd8aae323430d8cb2810b32742ab8c8d0c9e1c146ff8fb5185230446598447001e2f2c04287a30c0a1d745784085801e2f2c64e8c290f5e1fac08c83c3074a3e2c3848c9d185205040ad83490aae32340708af10c0a046c3b387ab01ba079c39489910a3223ec0b387810109038665d8c9d01c232942ca81572039038628481a1107e405480e83a90df2109c1dd84d707e60fd417983b681bb29f46148c9d0282055c7d840db8c2e033e2ab8c8c819b2f8469080ef05221b0c49240bd817a27dc59340bd8c2e186c59540b399462a1c0a08c32815b005404340a7844608944ef8d58814b2fe458e860518bd027e2ac8557013e02942a885590aae027c0538ab10153160c44b8aa6814f029c04f85590aae21bc21780a9156a14ac61740a98ab2155c2a18551014e10bc00780a9013e2ac454e8e69156201fc56085c5158a2b241b086c30652230c41c848b100e3ff410789c88153027c2ac85570a862a742a88ab10b222b22053c09f0ab2155c052c5510465027e2ac809f014a01f41b48ab2814b02942a1855900b201f405484f3014d02a610f8014814f29cc54c90db21be29fc7678ab6814b027c2a88559155e00540528369155502962e78d96813f00542ac8551013e3d6c30f8aaa8147161c527409f8ab2005430f807d0efe333a03ec4330a2101ee2828495183638845b54027804e29a403d8a5f00fa299c459862114c901f603d8a5f004e186c534407b804e29a42ab807b14d5009e051807d0aae1d7452f8a65013e009a03eca6b00fa00fc53240a3949213bc776402788d613bc4f88651014a028c34d875d14ca009c4ae859b0d56169c48d831b144a039c37640a594d63efc03e8a6481471b942358bf504621d745328a5f0c2e299a04fc07d0a8a29aa040c22d06ed01f636d807c80ff20142828c1b00722cda03ec36914d501ee31286190c3e297c5338e4b14c9006e6fd801a80f33f44147827e80df0334067868280a7151c6e7404f90ee3974230404d815a317a022c59f00831a8c811403d8786376a01dc03b007900fe21c8510807b307c89d88231042172440390dd0a0a00fc60587230d3605ac01e403f8b9630042e485410aaa1b9c48785e100c213ca01ec8b3182500ee02c875d06ce302a01cc055020a06ec09d40278c5200545358039004e298a01cc0390aba297a01cc62109de29a2014c2890481009e2c383bb1491008e015809b00320274122864d091d007e019801f048900462e386630021006e05382fd08310046144833303910026004847d0051002600d8f0d0046421423980392116009c0088fd700363c3401d8029001201fc03e4039804e14c401440278052009c1e384110046004428d4027899a00a2011c029004614740bd402380363c340148027211200447eb84cd02f600e480284b51f0a036c01e908b0982078c03e806f0eb640ec8d580228073013c014401b805200e482a801101f211fc0c2833b01ce1d4400d40298072415400880f9007e01040148171051e12240dc80b28053421c786847100223f5c01d8029004e4224843800903c9010601c90550b7a00e482a803f01f205d410240298a3a00e482a803f1cc61d1c0ba802902a500fe01c9055007e010428e91950072415419d801101f2006a020c03f00223f5c80280fd004e42248438403097e01ac01c9055012a011438e80530eb64c3c9108a2f0926159c314804d211615cc81d8079034e06dc7c28041014a037c054857f21020a8c1038287053641f203cc03920aa11ac2d981a2809b421c0139089080612fc802804508a2014c3ad930f092618a451785670bea00fc07c80790ac241f403d8081210610d42fa803920aa)) (q (ReplayFast.packedGroup 6 0x111c2fb8c2302062484024839c80231a6c0088bb317622ef45a188ad1769004634d80110282404c80c900d1eca2d2c1538447168901564008dff01fd014e0a180d880232f9c5f68b4700222f1a025c58710f500b600b8be080470ee4011802d01a100ce18f801c805b19642a18541005a031c28c8023015600c605b8316805b008c00985410a321b9c35486a10dca00b43f18f11044e0d72016c6e70dca0e3a011c319086e004c01181bb063200cc01881b5077201a41fb86ef0dd200742a182a1019200b2019c023026e06ec092813501320ee4326806300e2150401983eb003a026a019c023024a026409a80710772193437280310376151c0098f7b0a86140c0198769091e0dc4450830f02261f6405c8213021500ce01181b5002601a43b54031804604944c1915280473b2418c88d70a86140c48d8a25016e196404c8013077210dc00e8069006a067408887fd00461b9451180008047150c1dc80b70cb2007421b81fd09ea0fb401182a1005b03543b2402380260a5411d8460803b37f416a40138a86151c0098ad90a8a0074011802d018e06fa016c6e90722126c827819a804700742a380210a82008c3748391093639740cd40238a8e004c56c805300461b5c28188e9081628043a8401d802608d412d8053003a1b5c32c802d029e08f41e98388805b00741dc865900a62d843ef868f0a8239aa00ec0130a8e140c70f801d004600cc01680310096066c13180130a8e007401189430065012e13285808067140c02580550a8200ca02ac6e70d521b5c0658caf033618341b7837305d1012e35486d70a06150428d803301963fbc0cd82630c1900ce37386a90dae3dc42d492a31ced0076373801300a6008c36b845d08be44847b88539065a066c1b784748027151c2a185030026146c00e825b0722252200ec0130a06245456c854500460ee402d40138cb2004c00e802307720154186401395b2014c01186d70a0600cc474804b002608643bb401380261b5c0298389006623a41e989ea809700cc02986d7082a14640078ffd11f500ce00983b9016214642a0802306c6147416f830b051a012c033809700660ff4186923908f6099c0a481010eb615fc104820b05c631b4172409783361b9c2818097016a441c1418000816b066c37386d70a0614fc2319121000247e41b78dd50601025e146819b0dce1b5c1b1851d0bea025c29f912100020dbc90d82e31baa099c104830105b6094204bc6e70d521b5c298910700020dbc91186108027004c09a8535012e02d202dc05b037d02d61dc80b1016e008c36b83b90a060dc416a82ed22ea40040e683e90335025e09a814f15b2014c01186d70a061b9c23c838d08ce06846e5891d1a220dc2009c0230fee131c0a7801280b7194c18e80b10599014e011833d06860d1404b80530cb23f5402d85470ea200d409d840f1ff9014e2a3809700a60d141a1833d0d62008c32c8fd500b61d4401a813b1d8e1f8c24f8ef8812f02d41a1834501e2025c4ce40f18a820d0c05a833d00460ee42a18519070a19647048ec90e9a39ac09f87de816b0d0c011805a80a7008c1a1805300b70ee42818659016a245402d830c80a71ab41dc805309e901761a183450c0e00d2029c5410dde0ee4029874d07de1f7a029c33d00a63b2437786ad07ce150c38680230dae0ee428181c105a2400406a889e8047003c0bf86b106860d14011805d01371934078848f013600d42a388fb08523ff2078c09d075d0176011864d0dca017402d80550a82150c25d849d03e1008e281891502fe0d0c1a283b90c9a008c16988628163039c078808a804705fc358800f01621e3401140b182fe0d0c1a280b1006905fe11d86e511d2173c2a2854307221b1c0df417d8472036a0b4c14102d2149c1b64177970a198c5bf4175877241620b8c6130c2e0972017c245072200ba09cc5050272306a0b7cb770c2e2e6a0b5c61f010d057e7fd8efd02be3f2a091ca8902ce05ac53f855701b605bc540861b150a003c0138dff14de048c541832f0a8a29e427780cf0b8e165c53d864f1f6a38a47d788550b223864245858704ee292a0b7c16b116629fa0b5c16702d6036c30b8ea5150105ae2ab81668247048c0b3ca8700b2059c1b38a7e82cf00fc54341598f4e07e449440f98cb6054a06dc0db152203e429080ee824737ac3c485cf0e0a048c3b68327074a0a3c23040f982ce056452c8021004e2a5c06d8a9101f2097432386e51bd601945388df70f461c9449783bb14ee29349168585031628720acc15902cf0da454a415981f203ec12e40f981f22a540ac861f01dd056607c803f152903e638480f91bf629c207cca971d4a2a3c010802701b62a4430980ef060e088c49487a321ba18c453b40db82b2036c75280f91bd62a3c52c8a7102ce2a5a06dc15901de036c75280fb151e184c12e40db94b2003c01380ef152e05ac12e80db14ed05ae54b81591d4a2a3c6ff8a7102cf004453b41598c52005454a4153879239c20a8c291004d051e2eb81508163196405841458a92178a090c549024100ee01d8c1c823319d43b0410b8da60bc2062c0c50491005e07781031bd6005c02c810b0eba2c12085c98f0692161467a85410aaa1b9c0394017802e3404491805f002e346464b8d211a02042c08b82910f521e8c2c1864321ba33d4459850508ae) (q (ReplayFast.packedGroup 6 0xd9c3dd802b125628444ab806b8122024c1da402b80d6208c3dd8075005619fc0384075801e024404988e712320ed4475407190461eec2be80cf024e016a035c00d06ce208c4038095012601ac51a8a11100e024c73286690caa392c0108df50f4a1c640388075116901c60478093056501ae006836710461e9438c808f012601ac49a8a0311aa003c34d9131077e0aca035c091023a00341b3806b119e0f9445a85cf116e208c3d2822300e2231c03b870f0b06232a03bcb6500eb24a445840718b9e183c43382f9198d01ae038800f00d501c641187190126023c15982230f7615f40068367060e255a035c00d06ce208c38c808f012623f434e830680d30164006406780260182017c69b0afa2592015c6e5005600ba032c5e10122023c04988bb0afa22c4432838b11ea07dc12b8f8d123a4102031c5bb11f901560f5892880a323dc2c2887a8097088c41740458dee1282015c095011e024c373847b016e37740228de8801b00342a9802a808b288c8aa402fa33e11ea015c02b11be0154518800d008a28340318091012a023c0498077122625bc81c87bf034a190c01782b30b8218ca015c063005622ac00683b90a6e16144ea404580c601545188817101a1bdc02588df008a25ba025c04b00a1018e02a8a31001a1c3c37586f3001e244c27a824b11be012c506405580a2015446f808f012625bc2be87bf034a1014506802f0d3a17c202acf09001901161dc802b001a1c3c048808f012615f41d883b312260f0c199893f0a6e0e2c3e181f712f60fcc16182b71edd00ae015800d008a3c245184045801e244c0228a0d102e203437b857d12dd0116093802b91be0114518802b0786003404a808f012613bc51e80550f1e0ac418187d1072224fc2a089ad0d9620545224055801a13bc51e8095012618fc51a8a448097023c04983e2808b237c006808f0126203c506800f07ae244c73a893e805701440068c390632237c522800d114e30e41818095011e024c1c88327127e28f419781d7056208943c78a0d0c7e203c51a8a30801b0114015800d0b062752006c00f0b0623dc0488093129e15f441787bd0f7e088c3d386430522161c08b888d0776209400689cb102e26fa022c02b13e6003c4db85451332024404a80df019e15f43e086650aea27e2015c04b001e01140158557128e186c75286688057011402a802b0a0a151419c402b80c600ac2be87bf0dee210432187bd0f4e025404985450a0a019451b88170c660d2c5084065812a024c51a89351d9e2692015c7090055018e04a809301be27e44f4857d1b7228d202ac55b0a8a1b9c0468072808b011403288b880a7025404787831f1101160298055001e0254049804501be27e406789e90afa1efc3218635102e19a44f085570a8a020202dc5871105011637380450b0e05d4320887a808b0e9402240558b1e014e384809507763ffc0298a4113da25a45158055087a0a644d48e3d0cd101561cc857d0f7e1954321882680a71b9c19b404b8dce02540498a45009622ac007891300a628c44b7857d0f7e190c51a8817147a04cc506405380a628340078913009622ac1dd808f012625bc2be87bf034a101446f86e7011a141401180dd04e6020c075887280a7291402f893f05ee25ba028c00f1225012e2c389f2805f023c049840508722832015c399004b1a04025401989de0024193815b003200ac02f86c709d6159401286d70a0609fc11085a08057056c00480190eda13fc012c28f0912257c4e940198eda37fc89e80550d4a13fc095828f0a3500461e780d68013056c363800900a6016c008802b00324134122873c8023056c004805300b61b1c008873d00a200943388673005d016e14789b4805f014412d86d5003e0914017874d0bb2381c06b915b05c21ad2012ce51004a0912008c00900a60c9c386815b00b61a4c47980110ba211fc75b405b8012014c338867301e6035a029c009064e09fc13e82ab04b241340088b8b0c0618041ee819b02b6256443889611bc60eec47d8517020d00461e888f280131b1c193800904fe13fc13e82530022006403789b104890046193800904fa13fc18a805306f20dec0ad8011033609fc363870d00e6016c4d88693003e0fec07b840d0f9a39da02dc00909fe0c543db4053864e382c01b800310260f2a008c4ff062a1b1c1938011171601bc1ef401184fa094c18a827f0c9e091400c83de801313ac004815b015a018c0ad80e70d8e014c004832700f200540b78849067e185c64b82891a310026193868502b61b6c6ff8801227a03ec35b86cf09fe014c03a8055035a039c0ab801100b60cbc0338141202640648068f6505b201ac182879d23521c5c03485fb089200240b4830904ca07a48014069854e01ac16c832f1c5a2dcc5ce862702d211b4221869f03d20c22033c15b01ce06b4029818d00ce2df46508d3b0c560a24236828f2141019e0c6815b035a014c0338b8516c605dc1e48069218e3dd485c406982b6185c2fd8b7b0012099403c406781ce18ac2fb85fb1b8a00244aa82fd04be022a02dc0e7035a014c033805b16a23094627862b051217ec42482650011019e0738c2d18ea2d5c144884900c703cc657405b81ce014c02d8c4116b2111c315405b81ce014c02d8b4f16be111c33190c70c2e25545aa8caf00f1016e2e3862b00d6) (ReplayFast.packedGroup 6 0x22e12e805b8042005c75283a500320e0c06d40579bd6005a01ec7f500ad00b60738fef03a1005e01680ef002e0d9c02c8016805b00fc00bcc970042005c58285850b0e33d468085411a42063401e85e10aaa036c393802c807b005c582858519ea3484282802117c2325c045825d007a2ddc07780d3044a184c38d808710121b5462c8d190baa192c38a403d992e022c12e808d1a3200845f0803d1a021c3c00b8b051a42197c02d80d3002603a42f383c301b6046c066405b807a016c680408d807a3c24680403d9246005e64b808b04ba00f40108be1066202345bb808f0bc2024468c801701c23482048c02117c200f4046808f1a02017c6228d210b06084467a408f96ee022c12e8d01131e03bc0698d21044a184c3f480870f52160c3218cf50a0a3164373891b195634641398198811b00f46808021131e160c67a80230dce049c3fa800501a500f601e880f01c900f60108be1192e07fc387808b1a320234690803d09362dda01ec33104ba00f41cf408d9a3200845f08c9703fe022c12e83bb188a348436283c90ef2305a045c08b19ea13bc7e1408b912e2c142778a16809b013463f4065909201941528f9681070eec0fe88af225902061dd8ac30eb101be615860515e5010e1dd86df07ea010c145401b803613bc2a28f8a80833d1c813816120c5006e327801b008209b43cd40418e0a0104371401b8036257c050401b803611f411688b30f99006e037809d0c9e1c142a7801b074e12a43278e29001e2b647d783a10056146a037c64f0e0a153c21c8f0f0bd61a4c56c806f0a56207200dc70504fa006c13f406f8f1a01ba00cc3a5003101fe6f18189001901ee009856480f31764726407789de04842758564808b01143c340758b0e2c22038c9290d3101ae2c38d4a80d301ac6b780690aae33da035c06919ee0da403e8d5a80d301ac6b7855b00d235bc035c625002a18746b6876d1ac501a60078aa9074a3a9400c8d630c3635b2033c52f1d1901964248501055241da031c2470321015e007806680a7161459c404b99aa15542a08daf03fe0eec38784f109d2008401d88430116014c0e88759022e062c025848d0792320a029c4ad096e20fc87385b10635012e6ed8a3f09a900963628748801b012c0068ab101520092025c04b013e05f2025c05306c22b145648ac1001e009c4378439004a049c2958a5d116e048c1078f7d06620e7c1ba8a7511660e441e6402584660036006802500a62b04007802710d6015c10a8a5d00ca2ad4025806280cb009402b83bb0e1e092c35488b680c7003c0138053004a015c10a8a5d158204c41a98123041e1ea43d18331034a1c9415785ad0759015e0b38a55004a014c560800f004e018c52e820f1592015c3d487a3034a190c3928e6f2072021c0d88dd9080a2ad202bc057001e0542031c6590772015c52a80250e1e014c2a884f51ffe467c553818f1be2099c26380b080af2954012870f00a62b04007802710d6045c02b809f156a048c0248a5d0772196487184f51ffe245455380b10ee1014605b8fa2804b00942778ac4805f13e41ce4025804a1a140174049801a0122025c04902450096111804b00a21ea43d181a50e4a059c012800f004e0cc40298ac114ba083c15790391f020acc18183c3035e30e452a40518446003c02880268097088c007802710ea012c02dc3b9025e0d42025c16714ba20240298ac109de2b144c5804a80a7016c0298ab5087227bc553805b1dcd014e02d8a5500a617842c28aa70efe05f202ac64b0dca015202dc64b00a61b94007886f0fe62ac42c18aa700ab128c3bf807f04e61414408842902ca105c4398b6104ee087443340538e1a13bc32386e521ce08ca028c7e90245012e4598086805f15440be402b887219542f987890eba08b403d80ec804b045c0a2400d80960034034836714220094025802b001e00bc41c8069001a0d9c4df80150c8e1db4334861d01de2e2c274865b1d8a2782012c025001a012c1b48a0680970094025800f121a003402c85331276088c11b805111b1012e00689b10096005402c85110eda12a487a84b50cd225cc029404b8a660032012c00d004a01641b386250096030400690db0a86267a028c08f01260152025c685001a01641b386250c3219a4007804b002a023c049830704461fc4028801700b62302028c00d0c32392c334404b80a223f2015c00d00d20d9c015800f009623f447388eb1232003436d803b011e024c03587bf0dee069442086310cd21fc46ec869d1161014600686db00761894288843111e1012e0158069001a0d9c012800d0122024c0288669002a1864503896900960c1a028c00d2276014202dc1590f260aca028c091012628444ba804b1bb100ae034802b09d626c4006864f002a14cc28885cf0eda25cc16784b50cd2128c029402b801a0d9c27580ef002a1874323835f0cd10096411802b004a003c3dd806306d20032017c8070f7600340318817005e0d9c323870d0dca439c11587bb0e32023c04983b900ca101402840259046016c01289690e1a193c27780cf00e20ee42c18fff129d01c6046845a804b003c41187bb0afa003436d803b09de208c3dd857d01c61c341cc8583004a23da02dc7bb00e225a4386864f09de033c2c1894f0d02016a038c00f0afa0244473922d123100ae0348823001a)))) (q (q (ReplayFast.packedGroup 6 0x3da481283ff0e89018e03180b306ca0f240174095a042417c0b08f3a809b15442a1885e805f2d740268c71005e2f0a049cc211b3a2ebc0178dac80b736bc0c88d851cb63512015c02b0eba150c02386d9001e016c044842f1836049422a85510a0a1f84373854309be12247c5828b107e09e424f82190069016e019802b8a86011c36c877f001e15442178c1b0ab21f843738dcf00b600ac5c386590b1a237441b402b8a8610bc2ac877f008e1b640078c1b07c21414373802b0b1a28041a386b48057150c21785590aa2003c60d8f8b0055016e0078c1b0072217a019c0b7077219642178fd509be306c02d8455024a00cc01a409186360fac1f380af09a6374a023c059008d02165f5811b1621011e2ac80470a86155c2178fd50aa201c6007839100e61b9c2d380bf1d29011e00780470ab2150c37587e100e500be2e282910f520694112802e808f011c2ab800b001e154437585430b0627d42ac8072808f192c00a403f807e011a02fce1f0d4d011e0428367008e38bc1b38047001601bc41185830f7635e40678bdd2459011e1b3805f00de208c3d28047052220a4615404786ce01bc023882280df44ec225404780be0d9c02380850fc200843d2806f112e015400a406f80e201bc410913a80df1b6c03783bd190201c2042c54106ce005c023862509de05b2037c06f02cd011e2aa8367008e056c0428b2f0b0e264a042c54718a60d9c023808501221b744108c81057502461b3884c810b15541b382e7008f056c02f8367034e0eec0fd85470aaa04b40e589e70746021400582930b4e024480e905d1b1620a402380fd023e23143b98583017502461b38090810b0e8c2ff812d0aaa151c0fd8c1b096220fc1ec87dd006d01c66398b2f055a2ada034c0230ac901460ff870f00a23f9490d87e280bf0d9c010801700be1894605405f80420d9c00b80150eda187460340278b06002e02f802700161d7404980270a8a156c034808500e2005c71a80268127080445e40859a9602146538c571542396c69240859bd6009a041c65f0d3501c62ab802680bf154c0134031810600c2013c05f00e2329c013806900160eec0428d4b012628246ab80590c4a315c00b83c90f0a150c69240858016009c1dd870f049901c61b4802680bf017c013800b1f7e021202fc0270126017c03486b90a66088c91b8070812700540134085801e2fdc30c88b317e5012636283c91d86006491686fd032e0daa013c00b004e35ac0248fbf1ab101260348cad0092317c19980271ad6194400583bb0e1a28248748d670b8a01ac5c788890f7a13ac0108e9d17f101ae1dd8a090642086c8054049804e35ac328800b07761c3437a8049171e02dc19091a701d1012600580271ad60eec5048d670e1a194437a8cad13a20a240248bf902f20e2c73940498b8a1c34112804906aa104c1ce4027804e356421c800b004e35644eb852b004e30bc6ac4027995a009c403806913ae002c0358d6718b2171432f8fd9171e18b414083c1016e1964117848b05a2043404686211ffa098400b84770c1501ae03580758c42005a035c0270f4a01ac5c7800f17f23c2c00580b7114901ae01387a5001e2fe419880a70699009e0348839011a1884007801717f2009c5c780a7195a01d46b3864b00d501d651c8c5880d7002c37285d50fe635440358d29109e371c07c8c5e80d73834767865b120e317a013c00b078202dc32c882d0c42005c0468839195a275c0058027045e0bd4305912108ee3ff2013c0690d0a002c08c8297052a009c32d863b02a63ff462f84770daa096c3c5402780d210244838d2918be3b3c2748d50801701ac0058059004d01ae6f58026801702140348bf10aa2005c34289d7001e009c1eb8d670cbe002c17f809480170f5c1c886850016150474b855500e5009e013806b00ea126400b407580ea01ac0138093012b18846ac409380ea01ac013800f18be024c00680a50f464374459808700d218c4656409380d6009c04985551aa1024e035802717dd01ae03580750c4a01f400b406b80ea13cc0358625002d01ae58a855100d501d60138075012635ac2798d56812701d404984f3012a090c6a54095812601d427980150aa21db400b861d1aa5024e277802717e101d60138075010b35ac2778bf080eb01d4042889d18b9021600a82bd020901d60078bf7001e13bc56840278aa6156c2a28075004e01a203ac0751a45009e007808501262edc013814117fe2f22049c0850b4e024c04a811b15c2396c57740958aae164400b800f1d4a0e94551844703064312049c0a30b221b0c2ab80170b0e2b840a091310f461fac2968447012502162ab800f01be2c4c62a8a9f065e18143d187af00320212049cea5162d02462c18c62811f186c3128086811b184c0b5408b99b2335432f8cd080b7196405b849f084612ea00cc6c30792206a00bc0170aa6006202bc00f00e5006602b80171d4a006467d8c3f1a2a005c02d818d0ab6036c72d8c9080b7151400b401980b603bc0b8800f002e156c00c80da80b7005c02d88bd0d46456202dc6f300ae016c12e80171d4a022c32a80ef104a184c687408b80ae1bcc045808d0caa03ba046c0570bc20234048881e811b19640468685012205c404740919d4a005a047c3331a2a03845b9408d80ae1bcc00b8ea500b6195407781711921) (q (ReplayFast.packedGroup 6 0x25b4004800c804b00540128016800b009c01c808309de001201cc0390056006201cc027000a13bc01c4027804e01bc00284ef0b0a002c3f086e700f6003402c802b00c6024c034872700ae014a03dc555000900e601c808280df22cc00c40598a820012013c015002e021c01386170031009e0138087000a13bc01c84390102018c0418585001606f460d80590022045c2e3800f073a00ea013c02700161614037806b010501be00a808f002d009e013800480b3196c30783348073005402c8016800b005400b8005007202a402cc8b3011d00e60028097087227bc00885051746045c0578dc9014213dc043848b1be620243d381f50522028a002c0a1003202bc00a8017012e14143f086e7001e028c02c803900de01ec04f82250e36185c404808704b61b5404480050e7a0e4411e80a9033e3164008407b8032016401c801500f501be00c80a100b200e404b8015002e1f8405880aa80b3003c05180af012e00ac02c80a9044a01ac04f4039807201ba059c587010500e62c3803881630e5c12d86d5029607ba030c331065e0182057c0650b0e0122035c4ef00d6260c04b40ad833a002a055c617010d0096310875d0033009400c4043804a010a038c02500e1022e012808a810b0094042404b804a012a03fc02500fd0036012800c815300941cd4087804a021a053c025169902960128ed28147009456e40a1804a3b6204fc025095d02760128f48813700946834099804a23e204bc02517e102560128a3e812700946a24091804a2c92041c025167902060128baa80fb00945ca4073804a3612037c02518d501a60128dae80cb00946c44063804a3352030c025186501560128c2080a700946414049804a2d0201cc02515d500460128039001600440294039807200460318010807300943e78011004f1b9c0614011804a36b45198ba719a2003c34d80550032089400880270fd21e8c01c800b0dce1504640810f18fd00e6012801100a5009e01287ce802300940088dab0e1a00e46c08651004d00e6012801109de36aa008c025001e2e9c02a8019146600441e180390c26021c36a839104b6229c1c08f270212360435683430b06017c5e2800b123604f4039885b00c9004601280550032184c0438025001e1a6c5d38055003208946688a33002207fc0fd8d8100c231fc8dc839104b601c42c1818b0a0608f4005891b08d2061c24f865c802300941dd800f0d362e9c02a8019044a334451980491b02018463f86d50722096c3f491b90b060ad40c5800b0606072c0d0912d006e22fc0b9801080c300946c0800f0d362e9c02a8019044a33446d68583001601662bd87e8809300941dd81a7001e1a6c5d380550032089466883311b5a16bc38787790fd246e43d888390f460ad439283030fa2176c1c8800d18fe01242b5913680ab1d7402a40278d02009a02ac055004a15543e74055804a2ce4668800f0d360cc46d68a33001a046c1a787a30b0a1f3c00585410dce32040398c7e809b185c00b4047804a2eac5d3865f175d01160128c21010600ea01ec221033100c6282800a8003000401e401d883e002a003c4670015000610a86e90dd60eec000826f0fbe09c41f98e5f000e13443b74001833601140008015095a1ba418c83bb07ee000437386eb0dca014400e82d11446212c3fe8030808b1b9c1ed80b7010100666618d9d008a013402c8c71079207fc1dd804706621de43d88555001a00642a08d36809b011c1a4804d19862cb4006811b05221e8c0228d9d141e161400586e70a8232040308c70809b1554022ce3302aa003c37383bb12fa36740318069008a0cfc6ca805500de31c41c981fb198630341988d771736366432f839f078600dc1ec83131f0e429c854889900990116034806300aa01bc6388393025230346618d77141e128c22282ef04e606643d9877b042e0a0469b8873057e0112037c063198630341988b9b00de1c346cc80e104223652037c063198630341988b9b07761a0428586511b2a03846cc406980c62e6c1dd86e700b21c3c6ce8c71001e3034197894d0a1636646ca80e11985018e028803f8fea00fa02accc30a0a2e6c3738c0d141e0cc444b891b1b32018c6ce80551b2a0e7c1e1800507221b5c2d1805f178a0a2c032c065006e459c49b813880c7225c6388d99181a0cc45cd8a0f1b3a01540708d9480b700542b240598f421c3c1dd80590fe61fbc372833f07221ab437284971ce5016637583bb00b225346cc4059801e2e6c38783bb181a08ac6ca8cc306620e446ce88a707860e7a026c5890b221fe469b4047801e303201fc01500d100e663f8cd1079236b2019d0c1217e15cc823402f817a005a015c01500e9009600a8059007d00562ab802500fa011c2a8802506ce00ac00a82e6804b00ac2a88024805715443ae809f008e150c00a800b0056160c0678c6b1a6619146c4402b86ce01bc41087eb0b0634b46318dbd1af100965f880158aa210bc60d8543002a2d9c42f401580661dfc00a804d03161544275809f085e306c09b802b1c961dfc08b8567008e150c01c820300863d8402d802f0cbe0092021cdaf0126336201cc02b008e00e41e88f7505f61d2a01cc5430aa201342178559183604dc01c84df0b5606d427581a70056392c08b809f008e055c2b3846b00861bbc244809108fa010404a80631e56) (ReplayFast.packedGroup 5 0x25f400280270a9600342a180090dae004c281819b00be013436b8503026a004c092803d033600aa013c0050a86140c0048013026a1b5c51283910336017c2a18135144a009a015c8bf1126096c42b805d04ea051c72a402784f6096c026400d8a3200262a28017001a087c00440178a8a0012006c00d0032150c03a400d8a82140c04a8073001a04542a180050b06246c431803919560132006c54100e6160c0c580130102025400c8503001e00ec052871b000a1ef4056891b1d92018c0a690390021000e015800d00061f441c883bb03fe154c38784ef009613c4274802d06b6092c01a4003804e0e442c4800d001e154c001870f00560eec028887d187200441e1828312fa092c00c8043002e011c02283950115005e0088ea30e02029c41c87a5002d009e00685530fa2001200bc061069d0036189855309c216e4002400b92a62222001c4ef022e154c0018551000a154c2a08fa303fe0eec2aa80e70396134c03f4003805e154c08b83a30722002c03380030a35002e2da8553022e0e8c0068551001e1504013851b0d4a1aac35786b3006201b402080990016005c138826b0bde183404680188083146c38786ab1f4612dc87340278aa6009c002400b810a165400540178082005c772815d1e05005e08b801702c6057a01ac075003100be0ff802b8aa60012005c05502360122003c0031d4a00ba001c43b087212a400c802b002a01ec007803b0032001c0178003083610a4259800b010202942aa828f006a1f1416f80830baa004434f83310135020e22c8053065e1a7c15c8010806b00642ec82550136003c00c83310fd21a7c3d48011034a1ecc29482811d6209e2005c4b50966002c11488368017001c25a84b300f6003c00c803b0836018c1988f0900221a7c111830d07820012003c00700f6005421d84a9085210e4041802f09f603cc78d8019013a01d42c186d30a06000c01c800b006a09541098278806b00d405680b2800f020c03d801509f610ec254843900320274017817b0e5a160c74880068107133c265807b087200642418515013a160c003407b800a00bc03d82590006138a03dc483005e01ec35286af0a063b3203dc0031152120c03d84cd080e05ec88980230a8e12a4147847500be0cac13c407b805e182c26886730d161a2491590e6805f00bc00a807a805f021c0418015087212a42598709117a14542a287ef1f160eec0038585005d021e6ff855b051e0e9427f4083802a154c03dc439009b021c026801880ef00c4003401788de005a037c473002d01662b39152801711a400540578946002a01cc6e70015006e00d8076804f07fc3cb40098722))) (q (ReplayFast.packedGroup 4 0x22f2000c0030002006c2c18073004a004a000c015000a00c40048e390836003c00e80010036005c21c8019001a0044012806900c6020402980a50015007601f8004801b046400e4001802e006c00a8e6b05fe006c00a8e6b001a0004002400d8722005c12d801b002a39ac36a800d0dca175408c89071d0e007433b805901ae44b4002400d8722005c12d86d50012003400283bb00e204a40fd812d02963b240e588630e9a3d048aa82131c49006e00b800f001201ac6e4801500361b5439e825b1272007c03c85a08037005c6e480190ca2008c826876d1716004432d86710ce6001400d838700ca033c1e18028804701ac03e8651003700142c180390fcd005e00b84eb0012006c02640178006005c2ac8121037d007600485ab00ae01da00bc00900b5004e2c28090801300742a28013002a013400480170ca21f9c062896709cd00762a280130046140c00c801500ea003c052803b0e3620ec3de80810a820274004805300d2160c04d8ec31112162400e8010804715042a280130032005404e8075004602ca001c5550005004e3ae801680131514004400d892e087414f4009801a002409a800480130034004843f0ea100360048e09001a0494002400d8a8e0024007875d027500260078545072200142a183bb001204d42a388510336) (q (ReplayFast.packedGroup 3 0x1a8c002800900160fec01b85eb0a36457c3be83e10681002e00088bd0d4a155c2ad832500163fbc28d400b800222f4352851b0002002c1ea88bd1bd6001435083a51d4a000c2ab80210ab61c241f082cb04961df2005c0010012001445e86a30d4a3a941d28deb0006155c010855b0e120fd4379851b0bd60f843be82ca80130004001855b0aa64c0c000855b0006154c43b88bd0d4a3a941d28deb0aae03d4230400580023a941d28deb0006156c2a987090632013c468400380020e94000800900061c2437186a50a36257c1dd87ef1bd6155c2a984ab1f16214c03b81b5006601bc188400380020eec38484b30fde) (ReplayFast.packedGroup 0 0x380010006155c010855b1bd60e9475288bd0d4a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36182 : (runProg 6 (evenMask 217) (s36182,get4 s36182 0) p36182).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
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
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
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
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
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
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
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
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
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
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h64 h79 h84 h93 h96 h102 h104 h106 h108 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s36182 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3783,Z7203,(R u1 Z5 1)⟩,⟨(R u96 Z803 96),Z4676,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u1 Z1666 1),Z5400,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2652,Z6144,Z2652,Z2652⟩⟩,⟨⟨(R Z166 u20 20),Z4064,(R Z7578 u28 28),(R Z166 u20 20)⟩,⟨Z1023,(R Z4821 u93 93),Z1023,Z1023⟩,⟨(R u108 Z1853 108),(R Z5505 u127 127),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2876 u127 127),(R Z6496 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u1 Z398 1),Z4294,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1177,Z4997,Z1177,Z1177⟩,⟨(R u57 Z2097 57),Z5691,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6787,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u108 Z588 108),Z4490,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1389,Z5282,Z1389,Z1389⟩,⟨Z2347,Z5848,Z2347,Z2347⟩,⟨Z3503,Z6950,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3858,Z7262,(R u65 Z24 65)⟩,⟨Z859,Z4704,Z859,Z859⟩,⟨(R Z1736 u42 42),(R Z5417 u127 127),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u52 Z2678 52),Z6232,(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨Z259,Z4108,(R Z7644 u28 28),Z259⟩,⟨(R Z1075 u93 93),Z4877,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u102 Z1903 102),(R Z5554 u93 93),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u121 Z2954 121),Z6600,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u106 Z470 106),Z4323,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u96 Z1223 96),Z5038,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2204,(R Z5707 u127 127),Z2204,Z2204⟩,⟨Z3326,Z6823,Z3326,Z3326⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),Z4602,(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨(R u84 Z1435 84),Z5305,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2429,Z5864,Z2429,Z2429⟩,⟨Z3550,(R Z7000 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3886,(R Z7333 u28 28),(R u1 Z40 1)⟩,⟨Z909,(R Z4727 u127 127),Z909,Z909⟩,⟨Z1765,Z5450,Z1765,Z1765⟩,⟨Z2769,Z6308,Z2769,Z2769⟩⟩,⟨⟨(R u7 Z316 7),Z4207,(R Z7745 u28 28),(R u7 Z316 7)⟩,⟨Z1110,Z4899,Z1110,Z1110⟩,⟨(R u7 Z1992 7),(R Z5574 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3029 57),Z6731,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z503,Z4364,Z503,Z503⟩,⟨(R u121 Z1271 121),(R Z5056 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z5810 u127 127),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3376,Z6860,Z3376,Z3376⟩⟩,⟨⟨Z689,Z4628,Z689,Z689⟩,⟨(R u126 Z1546 126),Z5324,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2507,Z5988,Z2507,Z2507⟩,⟨Z3595,Z7061,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z87,Z4026,Z7461,Z87⟩,⟨(R u84 Z997 84),Z4790,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1813,(R Z5487 u127 127),Z1813,Z1813⟩,⟨Z2830,Z6408,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z339 7),Z4248,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1141 7),Z4958,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5675,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u108 Z3116 108),Z6757,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z551,(R Z4405 u93 93),Z551,Z551⟩,⟨(R Z1340 u122 122),(R Z5223 u93 93),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u108 Z2287 108),Z5830,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3428,Z6905,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z722 7),Z4651,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u96 Z1642 96),Z5361,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2560,(R Z6064 u28 28),Z2560,Z2560⟩,⟨Z3661,(R Z7130 u28 28),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3805,Z7224,(R u1 Z11 1)⟩,⟨(R u1 Z814 1),Z4684,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1692 65),Z5404,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2661 u116 116),Z6172,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u84 Z187 84),Z4076,(R Z7591 u28 28),(R u84 Z187 84)⟩,⟨Z1032,(R (R Z4825 u93 93) u127 127),Z1032,Z1032⟩,⟨(R u108 (R u104 Z1862 104) 108),(R Z5523 u93 93),(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u104 Z2907 104),Z6512,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R u65 Z422 65),Z4300,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1206 u32 32),Z5021,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5695,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u126 (R u96 Z3303 96) 126),Z6799,(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩,⟨⟨Z593,Z4496,Z593,Z593⟩,⟨Z1393,Z5287,Z1393,Z1393⟩,⟨Z2401,(R Z5852 u127 127),Z2401,Z2401⟩,⟨Z3521,Z6965,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3862,Z7293,(R u65 Z28 65)⟩,⟨(R u84 Z891 84),Z4709,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u106 (R u102 Z1743 102) 106),(R Z5424 u93 93),(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨Z2719,Z6248,Z2719,Z2719⟩⟩,⟨⟨(R Z272 u38 38),Z4114,(R Z7651 u28 28),(R Z272 u38 38)⟩,⟨Z1082,(R Z4882 u127 127),Z1082,Z1082⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5561 u93 93),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u121 Z2958 121),Z6632,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z477,Z4344,Z477,Z477⟩,⟨(R u84 Z1227 84),Z5043,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2212 u44 44),Z5794,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3337,Z6831,Z3337,Z3337⟩⟩,⟨⟨Z653,Z4611,Z653,Z653⟩,⟨Z1458,(R Z5309 u127 127),Z1458,Z1458⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z5868 u127 127),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3568,Z7037,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3984,(R Z7355 u28 28),(R u1 Z44 1)⟩,⟨Z928,Z4735,Z928,Z928⟩,⟨Z1782,Z5474,Z1782,Z1782⟩,⟨(R u126 Z2803 126),Z6328,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4224,(R Z7767 u28 28),(R u71 Z321 71)⟩,⟨Z1119,(R Z4903 u127 127),Z1119,Z1119⟩,⟨(R u7 Z1997 7),(R Z5578 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3033 57),Z6740,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z519,(R Z4376 u93 93),Z519,Z519⟩,⟨Z1288,Z5201,Z1288,Z1288⟩,⟨(R u108 Z2274 108),(R Z5816 u127 127),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3384,Z6868,Z3384,Z3384⟩⟩,⟨⟨(R Z700 u110 110),Z4634,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1566,(R Z5332 u93 93),Z1566,Z1566⟩,⟨(R u57 Z2524 57),Z6004,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3620,(R Z7072 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4038,(R Z7491 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1002 84),Z4796,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1817,Z5491,Z1817,Z1817⟩,⟨Z2848,Z6424,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z362 71),Z4256,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1148 7),Z4963,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u104 (R u102 Z2067 102) 104),(R Z5679 u127 127),(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u126 Z3195 126),Z6767,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4411 u93 93),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R Z1363 u28 28),(R Z5231 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u46 Z2297 46),(R Z5834 u127 127),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3437,Z6914,Z3437,Z3437⟩⟩,⟨⟨Z759,Z4659,Z759,Z759⟩,⟨(R u96 Z1649 96),Z5387,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2596,Z6080,Z2596,Z2596⟩,⟨Z3668,Z7157,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3823,Z7235,(R u1 Z16 1)⟩,⟨(R u65 Z843 65),(R Z4691 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1700 65),Z5408,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2665,Z6188,Z2665,Z2665⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4096,Z7612,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1046,Z4845,Z1046,Z1046⟩,⟨(R Z1893 u38 38),(R Z5527 u93 93),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u104 Z2924 104),(R Z6544 u28 28),(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨(R u65 Z430 65),Z4306,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1212,Z5027,Z1212,Z1212⟩,⟨(R u121 Z2126 121),Z5699,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3317,Z6811,Z3317,Z3317⟩⟩,⟨⟨Z615,(R Z4510 u127 127),Z615,Z615⟩,⟨(R u96 (R u84 Z1425 84) 96),Z5293,(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨Z2407,(R Z5856 u127 127),Z2407,Z2407⟩,⟨Z3528,Z6975,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,Z7308,(R u65 Z32 65)⟩,⟨Z899,Z4715,Z899,Z899⟩,⟨(R u102 Z1750 102),(R Z5428 u93 93),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6264,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z290,Z4191,Z7677,Z290⟩,⟨(R (R Z1100 u30 30) u54 54),Z4887,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u102 Z1957 102),(R Z5566 u93 93),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2962 121),Z6672,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u106 Z482 106),Z4352,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u57 Z1242 57),Z5047,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 Z2220 108),Z5799,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3352,(R Z6842 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u46 Z661 46),(R Z4618 u127 127),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5313 u93 93),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u46 Z2458 46),Z5956,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3574,(R Z7043 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3992,Z7377,(R u65 Z64 65)⟩,⟨Z943,Z4747,Z943,Z943⟩,⟨Z1791,Z5478,Z1791,Z1791⟩,⟨(R u126 (R u102 Z2812 102) 126),Z6356,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4235,Z7822,(R u71 Z328 71)⟩,⟨Z1126,Z4944,Z1126,Z1126⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5582 u93 93),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u121 Z3048 121),Z6748,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4392 u93 93),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5213,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 (R u106 Z2279 106) 108),Z5821,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨Z3390,Z6887,Z3390,Z3390⟩⟩,⟨⟨(R Z704 u110 110),Z4641,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R Z5338 u93 93),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R u121 Z2541 121),Z6032,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3642,Z7079,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4046 u127 127),Z7505,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1010 84),Z4801,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u52 Z1828 52),Z5497,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2857,Z6452,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z366 71),Z4267,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1163 71),(R Z4972 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5683,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u126 Z3203 126),Z6776,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z577,(R Z4416 u93 93),Z577,Z577⟩,⟨Z1373,Z5251,Z1373,Z1373⟩,⟨Z2308,Z5838,Z2308,Z2308⟩,⟨Z3469,Z6921,Z3469,Z3469⟩⟩,⟨⟨(R Z779 u32 32),Z4666,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u96 Z1653 96),Z5391,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R Z2611 u122 122),Z6108,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3739,(R Z7178 u28 28),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3835,(R Z7250 u28 28),(R u65 Z20 65)⟩,⟨(R u65 Z851 65),Z4699,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1706,Z5413,Z1706,Z1706⟩,⟨(R u52 Z2671 52),Z6204,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4102,Z7634,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1070 u93 93),Z4870,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u102 Z1898 102),(R (R Z5531 u93 93) u127 127),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u57 Z2945 57),Z6572,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z443,(R Z4311 u127 127),Z443,Z443⟩,⟨(R u96 (R u84 Z1219 84) 96),Z5032,(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z5703,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3321,Z6818,Z3321,Z3321⟩⟩,⟨⟨Z623,Z4595,Z623,Z623⟩,⟨(R u84 Z1429 84),Z5300,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2418,Z5860,Z2418,Z2418⟩,⟨Z3545,Z6983,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3882,Z7320,(R u1 Z36 1)⟩,⟨(R u84 Z904 84),(R Z4720 u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5446,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2758,Z6292,Z2758,Z2758⟩⟩,⟨⟨Z294,(R Z4197 u93 93),(R Z7734 u28 28),Z294⟩,⟨Z1104,Z4895,Z1104,Z1104⟩,⟨(R u102 Z1969 102),(R Z5570 u93 93),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u57 Z3019 57),Z6716,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u106 Z486 106),Z4358,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u57 Z1253 57),Z5052,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u108 Z2224 108),(R Z5806 u127 127),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3359,Z6850,Z3359,Z3359⟩⟩,⟨⟨Z681,Z4624,Z681,Z681⟩,⟨(R u126 (R u96 Z1541 96) 126),Z5320,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R u104 Z2489 104),Z5972,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3589,Z7053,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4014,(R Z7445 u28 28),(R u65 Z68 65)⟩,⟨(R u84 Z950 84),Z4772,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1799,Z5483,Z1799,Z1799⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6380,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨Z334,Z4243,Z334,Z334⟩,⟨(R u7 Z1132 7),Z4948,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2021 71),(R (R Z5586 u93 93) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z3069 u127 127),Z6752,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4400 u93 93),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1328,Z5218,Z1328,Z1328⟩,⟨(R u108 (R u106 Z2283 106) 108),Z5826,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3422,Z6894,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z714 7),(R Z4646 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u96 Z1637 96),Z5357,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u121 Z2548 121),Z6048,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3649,Z7104,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4058,Z7513,(R Z162 u20 20)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4817 u93 93),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u108 Z1846 108),Z5501,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2872 u127 127),Z6468,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4284,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u71 Z1171 71),Z4993,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u104 Z2076 104),Z5687,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3231,(R Z6783 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z583,Z4480,Z583,Z583⟩,⟨Z1384,(R Z5257 u127 127),Z1384,Z1384⟩,⟨(R Z2342 u110 110),(R Z5842 u127 127),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3491,Z6939,Z3491,Z3491⟩⟩,⟨⟨(R Z784 u32 32),(R Z4671 u127 127),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u96 Z1657 96),Z5395,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u52 Z2620 52),Z6124,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3762,(R Z7192 u28 28),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3795,(R Z7205 u28 28),(R u1 Z6 1)⟩,⟨(R u96 Z804 96),Z4679,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u1 Z1672 1),Z5401,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2657,Z6148,Z2657,Z2657⟩⟩,⟨⟨(R u84 Z181 84),(R Z4067 u93 93),(R Z7588 u28 28),(R u84 Z181 84)⟩,⟨Z1025,(R Z4822 u93 93),Z1025,Z1025⟩,⟨(R u108 (R u104 Z1855 104) 108),Z5506,(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R Z2877 u127 127),Z6500,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u65 Z415 65),Z4295,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1182,Z4999,Z1182,Z1182⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5692 u127 127),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R Z3237 u61 61),Z6790,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z589,Z4492,Z589,Z589⟩,⟨Z1390,Z5283,Z1390,Z1390⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5849 u127 127),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3505,Z6959,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3859,Z7265,(R u65 Z25 65)⟩,⟨Z864,(R Z4706 u127 127),Z864,Z864⟩,⟨(R u102 Z1739 102),(R Z5419 u93 93),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u52 Z2680 52),Z6236,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨Z268,Z4110,(R Z7645 u28 28),Z268⟩,⟨Z1076,Z4878,Z1076,Z1076⟩,⟨(R u102 Z1905 102),(R Z5557 u93 93),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u121 Z2955 121),Z6608,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z472,Z4334,Z472,Z472⟩,⟨Z1224,Z5039,Z1224,Z1224⟩,⟨Z2207,Z5789,Z2207,Z2207⟩,⟨Z3327,Z6826,Z3327,Z3327⟩⟩,⟨⟨(R Z650 u93 93),Z4603,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u96 (R u84 Z1437 84) 96),(R Z5306 u127 127),(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨Z2438,(R Z5865 u127 127),Z2438,Z2438⟩,⟨Z3563,Z7009,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3927,Z7334,(R u1 Z41 1)⟩,⟨Z910,(R Z4730 u127 127),Z910,Z910⟩,⟨Z1770,Z5451,Z1770,Z1770⟩,⟨Z2770,(R Z6312 u28 28),Z2770,Z2770⟩⟩,⟨⟨(R u7 Z317 7),Z4220,(R Z7747 u28 28),(R u7 Z317 7)⟩,⟨Z1114,(R Z4900 u127 127),Z1114,Z1114⟩,⟨(R u7 Z1993 7),(R Z5575 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3030 57),Z6732,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z514,(R Z4366 u127 127),Z514,Z514⟩,⟨(R u121 Z1276 121),Z5193,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u106 Z2270 106) 108),Z5812,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3378,Z6862,Z3378,Z3378⟩⟩,⟨⟨Z690,Z4630,Z690,Z690⟩,⟨Z1553,Z5325,Z1553,Z1553⟩,⟨(R u57 Z2509 57),(R Z5992 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3596,Z7068,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z88,Z4028,Z7471,Z88⟩,⟨(R u84 Z998 84),Z4792,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1814,Z5488,Z1814,Z1814⟩,⟨Z2836,(R Z6412 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z340 7),(R Z4252 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1143 7),Z4960,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5676,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R (R Z3119 u116 116) u122 122),Z6758,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z557,(R Z4406 u93 93),Z557,Z557⟩,⟨Z1341,(R Z5226 u93 93),Z1341,Z1341⟩,⟨(R u108 Z2288 108),(R Z5831 u127 127),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3430,Z6906,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z723 7),Z4652,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u96 Z1643 96),(R Z5362 u127 127),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u52 Z2564 52),Z6068,(R u52 Z2564 52),(R u52 Z2564 52)⟩,⟨Z3663,(R Z7131 u28 28),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3806,Z7227,(R u1 Z13 1)⟩,⟨(R u1 Z817 1),Z4686,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1694 65),Z5405,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2662 u116 116),Z6176,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z189,Z4088,(R Z7594 u28 28),Z189⟩,⟨Z1034,Z4841,Z1034,Z1034⟩,⟨Z1871,(R Z5524 u93 93),Z1871,Z1871⟩,⟨(R u104 Z2912 104),Z6524,(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨(R u65 Z424 65),Z4302,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1207 u20 20) u32 32),Z5023,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u121 Z2121 121),Z5696,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3304 126),Z6806,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z599,Z4504,Z599,Z599⟩,⟨(R u96 Z1421 96),Z5288,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2402,Z5853,Z2402,Z2402⟩,⟨Z3522,Z6971,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3863,Z7295,(R u65 Z29 65)⟩,⟨(R u84 Z892 84),Z4711,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u102 Z1744 102),(R Z5425 u93 93),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2735,Z6252,Z2735,Z2735⟩⟩,⟨⟨Z287,Z4115,Z7654,Z287⟩,⟨Z1088,Z4883,Z1088,Z1088⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5562 u93 93),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u121 Z2959 121),Z6644,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z478,Z4347,Z478,Z478⟩,⟨(R u96 Z1228 96),Z5044,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2213 u44 44),(R Z5795 u127 127),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3339,Z6832,Z3339,Z3339⟩⟩,⟨⟨Z654,Z4614,Z654,Z654⟩,⟨Z1461,Z5310,Z1461,Z1461⟩,⟨(R (R Z2452 u79 79) u127 127),Z5869,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3569,Z7038,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3986,(R Z7356 u28 28),(R u1 Z45 1)⟩,⟨(R Z938 u20 20),(R Z4737 u93 93),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1787,Z5475,Z1787,Z1787⟩,⟨(R u126 (R u102 Z2806 102) 126),Z6340,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4227,Z7797,(R u71 Z322 71)⟩,⟨Z1123,Z4932,Z1123,Z1123⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5579 u93 93),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u57 Z3034 57),Z6741,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z522,(R Z4386 u93 93),Z522,Z522⟩,⟨(R (R Z1309 u28 28) u30 30),Z5203,(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨(R u108 Z2275 108),Z5817,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3385,Z6871,Z3385,Z3385⟩⟩,⟨⟨(R Z701 u110 110),Z4635,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1571,(R Z5333 u93 93),Z1571,Z1571⟩,⟨(R u57 Z2525 57),Z6008,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3632,Z7074,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4041,Z7501,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1004 84),Z4797,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1818,Z5492,Z1818,Z1818⟩,⟨Z2850,Z6428,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z363 71),(R Z4259 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1149 7),Z4964,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 (R u102 Z2068 102) 104),Z5680,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u126 Z3197 126),(R Z6769 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z573,(R Z4412 u93 93),Z573,Z573⟩,⟨(R Z1364 u28 28),(R (R Z5234 u93 93) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u46 Z2299 46),Z5835,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3443,Z6917,Z3443,Z3443⟩⟩,⟨⟨Z762,Z4662,Z762,Z762⟩,⟨(R u96 Z1650 96),Z5388,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R (R Z2607 u116 116) u122 122),Z6092,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3716,Z7173,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3824,(R Z7238 u28 28),(R u1 Z17 1)⟩,⟨(R u65 Z845 65),Z4695,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1701 65),Z5409,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u52 Z2667 52),Z6192,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4098,Z7615,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1049,Z4846,Z1049,Z1049⟩,⟨(R Z1894 u38 38),(R Z5528 u93 93),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2926 u116 116),(R Z6548 u28 28),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u65 Z431 65),Z4307,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 (R u84 Z1213 84) 96),Z5029,(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,⟨(R u121 Z2128 121),Z5700,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3318,Z6812,Z3318,Z3318⟩⟩,⟨⟨Z618,Z4590,Z618,Z618⟩,⟨(R u96 Z1426 96),Z5295,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2409,Z5857,Z2409,Z2409⟩,⟨Z3530,Z6976,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3875,Z7309,(R u65 Z33 65)⟩,⟨(R u84 Z901 84),Z4716,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u106 Z1752 106),(R Z5429 u93 93),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6268,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u102 Z291 102),Z4192,(R Z7690 u28 28),(R u102 Z291 102)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4891,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5567 u93 93),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u121 Z2963 121),Z6708,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z483,Z4354,Z483,Z483⟩,⟨(R u57 Z1248 57),Z5048,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2221 108),Z5800,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3353,(R Z6845 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z663,(R Z4620 u127 127),Z663,Z663⟩,⟨(R (R Z1472 u30 30) u61 61),Z5315,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R (R Z2479 u40 40) u44 44) u64 64),Z5960,(R (R (R Z2479 u40 40) u44 44) u64 64),(R (R (R Z2479 u40 40) u44 44) u64 64)⟩,⟨Z3575,Z7044,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3994 u93 93),Z7382,(R u65 Z65 65)⟩,⟨(R u84 Z945 84),Z4748,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1792,(R Z5480 u127 127),Z1792,Z1792⟩,⟨(R u126 Z2813 126),Z6360,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4236,Z7831,(R u71 Z329 71)⟩,⟨Z1127,Z4945,Z1127,Z1127⟩,⟨(R u71 Z2016 71),(R (R Z5583 u93 93) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3058 121),Z6749,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4394 u93 93),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5214,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u106 Z2280 106) 108),Z5823,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3412,Z6889,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z707 7),Z4642,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u96 Z1633 96),Z5354,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u121 Z2542 121),Z6036,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3644,Z7083,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4048 u127 127),Z7506,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1013 84),Z4807,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u52 Z1834 52),(R Z5498 u127 127),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2858,(R Z6456 u28 28),Z2858,Z2858⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4268,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u71 Z1165 71),(R Z4973 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5684,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u126 Z3208 126),Z6780,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z578,(R (R Z4418 u93 93) u127 127),Z578,Z578⟩,⟨Z1375,Z5253,Z1375,Z1375⟩,⟨Z2310,Z5839,Z2310,Z2310⟩,⟨Z3470,(R Z6922 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z780,Z4667,Z780,Z780⟩,⟨(R u96 Z1654 96),Z5392,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R (R Z2612 u116 116) u122 122),Z6112,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3752,Z7181,Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3837,(R Z7251 u28 28),(R u65 Z21 65)⟩,⟨(R u65 Z853 65),Z4700,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1712,(R Z5414 u127 127),Z1712,Z1712⟩,⟨(R u52 Z2672 52),Z6208,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4103,Z7636,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1072,Z4873,Z1072,Z1072⟩,⟨(R u102 Z1899 102),(R Z5551 u93 93),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u57 Z2946 57),Z6576,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z452,(R Z4313 u93 93),Z452,Z452⟩,⟨(R u84 Z1220 84),Z5033,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z5704 u127 127),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3322,(R Z6819 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z625,Z4596,Z625,Z625⟩,⟨(R u96 (R u84 Z1431 84) 96),Z5301,(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨Z2423,(R Z5861 u127 127),Z2423,Z2423⟩,⟨Z3546,Z6985,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3883,(R Z7322 u28 28),(R u1 Z37 1)⟩,⟨(R u84 Z905 84),Z4722,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5447,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨Z2761,Z6296,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z304 7),(R Z4199 u93 93),(R Z7738 u28 28),(R u7 Z304 7)⟩,⟨Z1105,Z4896,Z1105,Z1105⟩,⟨(R (R u102 Z1975 102) u110 110),(R (R Z5571 u93 93) u127 127),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u57 Z3020 57),Z6719,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z487,Z4359,Z487,Z487⟩,⟨(R u57 Z1254 57),(R Z5053 u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2230,Z5807,Z2230,Z2230⟩,⟨Z3372,Z6853,Z3372,Z3372⟩⟩,⟨⟨Z683,Z4625,Z683,Z683⟩,⟨(R u126 (R u96 Z1542 96) 126),Z5321,(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨(R u108 (R u104 Z2497 104) 108),Z5976,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨Z3591,Z7054,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4018,(R Z7446 u28 28),(R u65 Z69 65)⟩,⟨(R u84 Z952 84),Z4781,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1803,Z5484,Z1803,Z1803⟩,⟨Z2825,Z6392,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z335 7),Z4244,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1135 7),Z4949,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2022 71),Z5672,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3071,Z6753,Z3071,Z3071⟩⟩,⟨⟨Z546,(R Z4402 u93 93),Z546,Z546⟩,⟨(R Z1336 u122 122),Z5219,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z5827 u127 127),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3424,Z6895,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z716 7),(R Z4648 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u96 Z1638 96),Z5358,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u121 Z2550 121),Z6052,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3651,Z7107,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z163,Z4059,Z7567,Z163⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z4818 u93 93),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1848,(R Z5502 u127 127),Z1848,Z1848⟩,⟨(R Z2873 u127 127),Z6472,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z387,Z4288,Z387,Z387⟩,⟨(R u71 Z1172 71),Z4994,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u104 Z2081 104),Z5688,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6784,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z584,Z4484,Z584,Z584⟩,⟨Z1385,Z5279,Z1385,Z1385⟩,⟨(R Z2344 u110 110),Z5844,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3498,Z6940,Z3498,Z3498⟩⟩,⟨⟨(R u96 Z796 96),(R Z4672 u127 127),(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R u96 Z1658 96),Z5397,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u52 Z2623 52),Z6128,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3763,Z7194,Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3801,(R Z7217 u28 28),(R u1 Z7 1)⟩,⟨(R Z806 u79 79),Z4682,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R u1 Z1678 1),(R Z5402 u127 127),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2658,Z6160,Z2658,Z2658⟩⟩,⟨⟨(R u84 Z183 84),(R Z4068 u93 93),(R Z7589 u28 28),(R u84 Z183 84)⟩,⟨Z1027,(R Z4823 u93 93),Z1027,Z1027⟩,⟨(R u104 Z1857 104),(R Z5507 u127 127),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2878,Z6504,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z418 65),Z4296,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5000,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5693,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u126 Z3301 126),Z6794,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u108 Z590 108),Z4494,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1391,(R Z5284 u127 127),Z1391,Z1391⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5850,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3517,(R Z6961 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3860,Z7269,(R u65 Z26 65)⟩,⟨Z882,(R Z4707 u127 127),Z882,Z882⟩,⟨(R u106 Z1740 106),(R Z5422 u93 93),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u52 Z2683 52),Z6240,(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R Z269 u38 38),Z4111,(R Z7646 u28 28),(R Z269 u38 38)⟩,⟨Z1077,Z4880,Z1077,Z1077⟩,⟨Z1909,(R Z5559 u93 93),Z1909,Z1909⟩,⟨(R u121 Z2956 121),Z6620,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u106 Z473 106),Z4340,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u96 (R u84 Z1225 84) 96),Z5040,(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨Z2208,Z5790,Z2208,Z2208⟩,⟨Z3328,Z6828,Z3328,Z3328⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z4607,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R u96 (R u84 Z1438 84) 96),Z5307,(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨(R Z2449 u79 79),Z5866,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3564,Z7016,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3974,Z7336,(R u1 Z42 1)⟩,⟨Z915,(R Z4731 u127 127),Z915,Z915⟩,⟨Z1771,Z5452,Z1771,Z1771⟩,⟨Z2771,Z6316,Z2771,Z2771⟩⟩,⟨⟨(R u71 Z318 71),Z4221,(R Z7751 u28 28),(R u71 Z318 71)⟩,⟨Z1116,Z4901,Z1116,Z1116⟩,⟨(R u7 Z1995 7),(R (R Z5576 u93 93) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3031 57),Z6735,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z515,(R Z4374 u93 93),Z515,Z515⟩,⟨(R u121 Z1277 121),Z5196,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z5814,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3380,Z6863,Z3380,Z3380⟩⟩,⟨⟨Z692,Z4631,Z692,Z692⟩,⟨Z1564,(R Z5328 u93 93),Z1564,Z1564⟩,⟨(R u57 Z2512 57),Z5996,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3608,Z7070,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4030,Z7473,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z999 84),Z4793,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1815,Z5489,Z1815,Z1815⟩,⟨Z2839,Z6416,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z342 7),Z4254,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1145 7),Z4961,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 Z2061 104),Z5677,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6761,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4407 u93 93),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1355,(R Z5227 u93 93),Z1355,Z1355⟩,⟨(R u108 Z2293 108),Z5832,(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3432,(R Z6907 u28 28),Z3432,Z3432⟩⟩,⟨⟨(R u7 Z725 7),Z4654,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u96 Z1644 96),Z5384,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u52 Z2576 52),Z6072,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3665,Z7145,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3809,(R Z7228 u28 28),(R u1 Z14 1)⟩,⟨(R u1 Z823 1),Z4687,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1695 65),Z5406,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2663 u116 116),Z6180,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z194,Z4091,(R Z7596 u28 28),Z194⟩,⟨Z1038,Z4843,Z1038,Z1038⟩,⟨Z1885,(R Z5525 u93 93),Z1885,Z1885⟩,⟨(R u104 Z2914 104),Z6532,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u65 Z427 65),Z4303,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1209 84),Z5025,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2123 121),(R Z5697 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R u96 Z3305 96) 126),(R Z6808 u28 28),(R u126 (R u96 Z3305 96) 126),(R u126 (R u96 Z3305 96) 126)⟩⟩,⟨⟨Z605,Z4506,Z605,Z605⟩,⟨(R u84 Z1422 84),Z5289,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2404,Z5854,Z2404,Z2404⟩,⟨Z3524,(R Z6972 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3864,Z7296,(R u65 Z30 65)⟩,⟨(R u84 Z894 84),Z4712,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u106 Z1746 106),(R Z5426 u93 93),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6256 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u102 Z288 102),Z4116,Z7666,(R u102 Z288 102)⟩,⟨(R Z1097 u30 30),Z4885,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5564 u93 93),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u121 Z2960 121),Z6652,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u106 Z479 106),Z4350,(R u106 Z479 106),(R u106 Z479 106)⟩,⟨Z1235,Z5045,Z1235,Z1235⟩,⟨(R Z2214 u44 44),Z5796,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3341,(R Z6840 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u46 Z656 46),Z4615,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5311 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z5871 u127 127),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3570,Z7039,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3988,(R Z7359 u28 28),(R u65 Z62 65)⟩,⟨(R Z940 u20 20),Z4739,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1788,Z5476,Z1788,Z1788⟩,⟨(R u126 Z2807 126),Z6348,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4228,Z7800,(R u71 Z325 71)⟩,⟨Z1124,Z4935,Z1124,Z1124⟩,⟨(R u104 (R u71 Z2010 71) 104),(R (R Z5580 u93 93) u127 127),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u121 Z3046 121),Z6742,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z529,(R Z4390 u93 93),Z529,Z529⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5206,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2276 108),Z5819,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3386,Z6884,Z3386,Z3386⟩⟩,⟨⟨(R Z702 u110 110),Z4636,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R Z1574 u32 32),(R Z5335 u93 93),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u121 Z2535 121),Z6020,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3633,Z7075,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4042,(R Z7502 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1007 84),(R Z4798 u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u52 Z1821 52),Z5495,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2852,Z6440,Z2852,Z2852⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4260 u93 93),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u71 Z1158 71),(R Z4967 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u104 (R u102 Z2069 102) 104),Z5681,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R u126 Z3199 126),Z6772,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z574,(R Z4414 u93 93),Z574,Z574⟩,⟨(R Z1365 u28 28),Z5249,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u46 Z2300 46),(R Z5836 u127 127),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3445,Z6918,Z3445,Z3445⟩⟩,⟨⟨Z769,Z4663,Z769,Z769⟩,⟨(R u96 Z1651 96),(R Z5389 u127 127),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R (R Z2608 u116 116) u122 122),Z6100,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3722,Z7174,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3830,(R Z7248 u28 28),(R u1 Z18 1)⟩,⟨(R u65 Z847 65),Z4696,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1703 65),Z5410,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u52 Z2668 52),(R Z6196 u28 28),(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4099,Z7622,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1053,Z4847,Z1053,Z1053⟩,⟨(R Z1895 u38 38),(R Z5529 u93 93),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u57 Z2939 57),(R Z6560 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z436,Z4308,Z436,Z436⟩,⟨(R u84 Z1215 84),Z5030,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5701 u127 127),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3319,Z6815,Z3319,Z3319⟩⟩,⟨⟨Z620,Z4592,Z620,Z620⟩,⟨(R u96 Z1427 96),Z5296,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2413,Z5858,Z2413,Z2413⟩,⟨Z3531,Z6981,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3880,(R Z7310 u28 28),(R u65 Z34 65)⟩,⟨(R u84 Z902 84),(R Z4718 u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u106 Z1753 106),(R (R Z5430 u93 93) u127 127),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R Z2745 u61 61),Z6272,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u102 Z292 102),Z4195,(R Z7694 u28 28),(R u102 Z292 102)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4892,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5568 u93 93),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6714,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u106 Z484 106),Z4355,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u57 Z1250 57),Z5049,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u108 Z2222 108),Z5804,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3355,(R Z6847 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z679,Z4622,Z679,Z679⟩,⟨(R Z1473 u61 61),Z5318,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u108 (R u104 Z2485 104) 108),Z5964,(R u108 (R u104 Z2485 104) 108),(R u108 (R u104 Z2485 104) 108)⟩,⟨Z3578,Z7046,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3996 u93 93),(R Z7413 u28 28),(R u65 Z66 65)⟩,⟨(R u84 Z947 84),Z4749,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1794,Z5481,Z1794,Z1794⟩,⟨(R u126 (R u102 Z2815 102) 126),(R Z6364 u28 28),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4239,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1128,Z4946,Z1128,Z1128⟩,⟨(R u71 Z2018 71),(R Z5584 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3059 121),Z6750,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z543,(R Z4396 u93 93),Z543,Z543⟩,⟨Z1322,Z5216,Z1322,Z1322⟩,⟨(R u108 (R u106 Z2281 106) 108),Z5824,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3413,(R Z6891 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z710 7),Z4643,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u96 Z1634 96),Z5355,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u121 Z2544 121),Z6040,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3645,Z7095,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z141,Z4055,Z7511,Z141⟩,⟨(R u84 Z1017 84),Z4811,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1840 u40 40) u44 44),Z5499,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z2863,Z6460,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z368 71),Z4278,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1167 71),(R Z4975 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u104 Z2074 104),Z5685,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),Z6781,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R u108 Z579 108),(R (R Z4419 u93 93) u127 127),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1378,Z5255,Z1378,Z1378⟩,⟨(R Z2321 u61 61),Z5840,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3471,Z6925,Z3471,Z3471⟩⟩,⟨⟨(R Z781 u32 32),Z4668,(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R u96 Z1655 96),Z5393,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2613,Z6116,Z2613,Z2613⟩,⟨Z3754,Z7190,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3840,(R Z7254 u28 28),(R u65 Z22 65)⟩,⟨(R u65 Z854 65),Z4702,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1734 u38 38) u42 42),Z5415,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u52 Z2674 52),Z6212,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4104,Z7637,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1073 u93 93),Z4874,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u102 Z1900 102),(R Z5552 u93 93),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u57 Z2947 57),Z6580,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z461,(R Z4316 u93 93),Z461,Z461⟩,⟨(R u84 Z1221 84),Z5034,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2189,Z5705,Z2189,Z2189⟩,⟨Z3323,Z6820,Z3323,Z3323⟩⟩,⟨⟨Z632,Z4598,Z632,Z632⟩,⟨(R u96 Z1432 96),Z5303,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2427,(R Z5862 u127 127),Z2427,Z2427⟩,⟨Z3547,(R Z6994 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3884,Z7325,(R u1 Z38 1)⟩,⟨(R u84 Z906 84),Z4723,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u102 Z1757 102),Z5448,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2766,Z6300,Z2766,Z2766⟩⟩,⟨⟨(R u7 Z306 7),(R Z4200 u93 93),(R Z7741 u28 28),(R u7 Z306 7)⟩,⟨Z1107,(R Z4897 u127 127),Z1107,Z1107⟩,⟨Z1977,(R Z5572 u93 93),Z1977,Z1977⟩,⟨(R u57 Z3021 57),(R Z6721 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z493,Z4362,Z493,Z493⟩,⟨(R u121 Z1265 121),Z5054,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2233,Z5808,Z2233,Z2233⟩,⟨Z3373,Z6855,Z3373,Z3373⟩⟩,⟨⟨Z684,Z4626,Z684,Z684⟩,⟨(R u126 Z1544 126),Z5322,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u108 (R u104 Z2498 104) 108),Z5980,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3593,Z7056,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4020,(R Z7450 u28 28),(R u65 Z70 65)⟩,⟨Z958,Z4782,Z958,Z958⟩,⟨Z1805,Z5485,Z1805,Z1805⟩,⟨Z2826,Z6400,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z336 7),Z4246,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1137 7),Z4950,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2023 71),Z5673,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6754 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z547,(R Z4403 u93 93),Z547,Z547⟩,⟨(R Z1337 u122 122),Z5220,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u108 Z2285 108),Z5828,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3425,Z6901,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z719 7),Z4649,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u96 Z1639 96),Z5359,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u121 Z2551 121),Z6056,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3652,Z7109,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4060,(R Z7568 u28 28),(R Z164 u20 20)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z4819 u93 93),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u108 (R u104 Z1849 104) 108),Z5503,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨Z2874,Z6484,Z2874,Z2874⟩⟩,⟨⟨(R u1 Z389 1),Z4291,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1174 71),Z4995,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2083,Z5689,Z2083,Z2083⟩,⟨(R (R Z3233 u61 61) u64 64),Z6785,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u108 Z585 108),Z4486,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1386,Z5280,Z1386,Z1386⟩,⟨(R Z2345 u110 110),Z5845,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3500,Z6947,Z3500,Z3500⟩⟩,⟨⟨(R u96 Z798 96),Z4674,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1659,Z5398,Z1659,Z1659⟩,⟨Z2625,(R Z6132 u28 28),Z2625,Z2625⟩,⟨Z3776,Z7195,Z3776,Z3776⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3803,Z7220,(R u1 Z10 1)⟩,⟨Z811,Z4683,Z811,Z811⟩,⟨(R u65 Z1689 65),Z5403,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2660 u116 116),Z6168,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u84 Z186 84),Z4074,(R Z7590 u28 28),(R u84 Z186 84)⟩,⟨Z1030,(R Z4824 u93 93),Z1030,Z1030⟩,⟨(R u108 Z1859 108),(R Z5508 u127 127),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u52 Z2885 52),Z6508,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u65 Z421 65),Z4298,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1205 u20 20),(R Z5001 u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5694,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u126 Z3302 126),(R Z6796 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u108 Z591 108),Z4495,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1392,Z5286,Z1392,Z1392⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5851 u127 127),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3519,Z6964,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3861,Z7275,(R u65 Z27 65)⟩,⟨(R Z887 u20 20),(R Z4708 u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1741,(R Z5423 u93 93),Z1741,Z1741⟩,⟨(R u52 (R Z2688 u20 20) 52),Z6244,(R u52 (R Z2688 u20 20) 52),(R u52 (R Z2688 u20 20) 52)⟩⟩,⟨⟨(R Z270 u38 38),Z4112,(R Z7649 u28 28),(R Z270 u38 38)⟩,⟨Z1079,Z4881,Z1079,Z1079⟩,⟨Z1923,(R Z5560 u93 93),Z1923,Z1923⟩,⟨(R u121 Z2957 121),Z6628,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u106 Z476 106),Z4342,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u96 (R u84 Z1226 84) 96),Z5042,(R u96 (R u84 Z1226 84) 96),(R u96 (R u84 Z1226 84) 96)⟩,⟨(R Z2210 u44 44),Z5792,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3333,(R Z6829 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z652,Z4610,Z652,Z652⟩,⟨(R u84 Z1440 84),Z5308,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z5867 u127 127),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3566,Z7021,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3976,(R Z7354 u28 28),(R u1 Z43 1)⟩,⟨Z917,(R Z4732 u127 127),Z917,Z917⟩,⟨Z1773,(R Z5453 u127 127),Z1773,Z1773⟩,⟨(R u126 Z2800 126),Z6324,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4223,(R Z7753 u28 28),(R u71 Z319 71)⟩,⟨Z1118,(R Z4902 u127 127),Z1118,Z1118⟩,⟨(R u7 Z1996 7),(R Z5577 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3032 57),(R Z6738 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z517,(R Z4375 u93 93),Z517,Z517⟩,⟨(R Z1282 u93 93),Z5199,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z5815 u127 127),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3382,Z6866,Z3382,Z3382⟩⟩,⟨⟨Z695,Z4632,Z695,Z695⟩,⟨Z1565,(R Z5331 u93 93),Z1565,Z1565⟩,⟨(R u57 Z2518 57),Z6000,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3613,Z7071,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4036,Z7489,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1001 84),Z4794,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1816,Z5490,Z1816,Z1816⟩,⟨Z2840,Z6420,Z2840,Z2840⟩⟩,⟨⟨(R u71 Z361 71),Z4255,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1146 7),Z4962,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 Z2062 104),Z5678,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6766,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4408 u93 93),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1358,(R Z5230 u93 93),Z1358,Z1358⟩,⟨Z2295,Z5833,Z2295,Z2295⟩,⟨Z3433,Z6910,Z3433,Z3433⟩⟩,⟨⟨Z758,Z4655,Z758,Z758⟩,⟨(R u96 Z1646 96),Z5385,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6076,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3666,Z7155,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3821,Z7232,(R u1 Z15 1)⟩,⟨(R u65 Z840 65),Z4688,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1698 65),(R Z5407 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2664 u116 116),Z6184,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4092,Z7605,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1044,Z4844,Z1044,Z1044⟩,⟨Z1888,(R Z5526 u93 93),Z1888,Z1888⟩,⟨(R u104 Z2920 104),(R Z6536 u28 28),(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u65 Z428 65),Z4304,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1210 96),Z5026,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u121 Z2125 121),Z5698,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 (R u96 Z3306 96) 126),Z6810,(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨Z609,Z4508,Z609,Z609⟩,⟨Z1423,Z5290,Z1423,Z1423⟩,⟨Z2406,Z5855,Z2406,Z2406⟩,⟨Z3527,Z6973,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3866,Z7300,(R u65 Z31 65)⟩,⟨Z897,Z4714,Z897,Z897⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z5427 u93 93),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6260,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4120 u127 127),Z7672,(R u102 Z289 102)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4886,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u102 Z1956 102),(R (R Z5565 u93 93) u127 127),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u121 Z2961 121),Z6664,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u106 Z481 106),Z4351,(R u106 Z481 106),(R u106 Z481 106)⟩,⟨(R u57 Z1239 57),(R Z5046 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2219 108),Z5798,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3351,(R Z6841 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z657,Z4616,Z657,Z657⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5312 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2454,(R Z5872 u127 127),Z2454,Z2454⟩,⟨Z3572,Z7041,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3990,Z7370,(R u65 Z63 65)⟩,⟨(R Z942 u20 20),Z4743,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1790,Z5477,Z1790,Z1790⟩,⟨(R u126 Z2809 126),Z6352,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4231,Z7802,(R u71 Z326 71)⟩,⟨Z1125,Z4940,Z1125,Z1125⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5581 u93 93),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u121 Z3047 121),Z6745,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z535,(R Z4391 u93 93),Z535,Z535⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5210,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2278 108),Z5820,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3388,Z6885,Z3388,Z3388⟩⟩,⟨⟨(R Z703 u110 110),Z4640,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u96 Z1584 96),(R Z5336 u93 93),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u121 Z2538 121),Z6028,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3641,Z7076,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4044,Z7503,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1008 84),(R Z4799 u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1822,Z5496,Z1822,Z1822⟩,⟨Z2855,Z6448,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z365 71),Z4266,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1161 71),(R Z4971 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5682,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u126 Z3201 126),Z6773,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u108 Z576 108),(R Z4415 u93 93),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1372,Z5250,Z1372,Z1372⟩,⟨(R u46 Z2304 46),(R Z5837 u127 127),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3446,Z6920,Z3446,Z3446⟩⟩,⟨⟨Z776,Z4664,Z776,Z776⟩,⟨(R u96 Z1652 96),Z5390,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R (R Z2610 u116 116) u122 122),Z6104,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3735,Z7176,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3833,(R Z7249 u28 28),(R u65 Z19 65)⟩,⟨(R u65 Z849 65),Z4698,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1704 65),Z5412,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u52 Z2669 52),Z6200,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4100,(R Z7633 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1056,(R Z4848 u127 127),Z1056,Z1056⟩,⟨Z1897,(R Z5530 u93 93),Z1897,Z1897⟩,⟨(R u57 Z2941 57),(R Z6568 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z440,(R Z4310 u127 127),Z440,Z440⟩,⟨(R u96 Z1217 96),Z5031,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z5702,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3320,Z6817,Z3320,Z3320⟩⟩,⟨⟨Z621,Z4594,Z621,Z621⟩,⟨(R u84 Z1428 84),Z5299,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2415,(R Z5859 u127 127),Z2415,Z2415⟩,⟨Z3534,(R Z6982 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z35,Z3881,Z7313,Z35⟩,⟨(R u84 Z903 84),(R Z4719 u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1754,Z5445,Z1754,Z1754⟩,⟨Z2746,Z6284,Z2746,Z2746⟩⟩,⟨⟨(R u102 Z293 102),Z4196,(R Z7696 u28 28),(R u102 Z293 102)⟩,⟨Z1103,(R Z4893 u127 127),Z1103,Z1103⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5569 u93 93),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z3018,Z6715,Z3018,Z3018⟩⟩,⟨⟨(R u106 Z485 106),Z4356,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R u57 Z1251 57),Z5051,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u108 Z2223 108),Z5805,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3357,Z6849,Z3357,Z3357⟩⟩,⟨⟨Z680,Z4623,Z680,Z680⟩,⟨(R u126 (R u96 Z1539 96) 126),Z5319,(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨(R u108 Z2487 108),Z5968,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3579,Z7050,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4002,Z7433,(R u65 Z67 65)⟩,⟨(R u84 Z948 84),(R Z4770 u93 93),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1797,Z5482,Z1797,Z1797⟩,⟨(R u126 Z2816 126),Z6368,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4240,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1129,Z4947,Z1129,Z1129⟩,⟨(R u71 Z2019 71),(R (R Z5585 u93 93) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3060 121),Z6751,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4399 u93 93),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1326,Z5217,Z1326,Z1326⟩,⟨(R u108 (R u106 Z2282 106) 108),Z5825,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3415,Z6892,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z713 7),Z4644,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u96 Z1635 96),Z5356,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u121 Z2547 121),Z6044,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3647,(R Z7097 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z159,Z4056,(R Z7512 u28 28),Z159⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z4814 u93 93),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u104 Z1845 104),Z5500,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2864,Z6464,Z2864,Z2864⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4283,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u71 Z1169 71),(R Z4977 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u104 Z2075 104),(R Z5686 u127 127),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z3230,Z6782,Z3230,Z3230⟩⟩,⟨⟨(R u108 Z581 108),Z4478,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1379,Z5256,Z1379,Z1379⟩,⟨Z2336,Z5841,Z2336,Z2336⟩,⟨Z3472,Z6934,Z3472,Z3472⟩⟩,⟨⟨(R Z782 u32 32),(R Z4670 u127 127),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u96 Z1656 96),Z5394,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u52 Z2619 52),Z6120,(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3756,Z7191,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3854,(R Z7256 u28 28),(R u65 Z23 65)⟩,⟨(R u65 Z856 65),Z4703,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1735 u38 38),(R Z5416 u127 127),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u52 Z2677 52),Z6224,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨Z247,Z4107,Z7642,Z247⟩,⟨(R Z1074 u93 93),Z4876,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u102 Z1902 102),(R Z5553 u93 93),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6592,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z462 u42 42),Z4322,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u96 Z1222 96),Z5036,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2200,(R Z5706 u127 127),Z2200,Z2200⟩,⟨Z3324,Z6822,Z3324,Z3324⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),Z4599,(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨(R u96 Z1433 96),Z5304,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2428,Z5863,Z2428,Z2428⟩,⟨Z3548,(R Z6998 u28 28),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3885,Z7332,(R u1 Z39 1)⟩,⟨Z908,Z4724,Z908,Z908⟩,⟨(R u106 Z1758 106),Z5449,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2767,Z6304,Z2767,Z2767⟩⟩,⟨⟨(R u7 Z314 7),Z4206,(R Z7742 u28 28),(R u7 Z314 7)⟩,⟨Z1108,Z4898,Z1108,Z1108⟩,⟨(R u7 Z1990 7),(R Z5573 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3022 57),Z6724,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z496,Z4363,Z496,Z496⟩,⟨(R u121 Z1270 121),(R Z5055 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2241,Z5809,Z2241,Z2241⟩,⟨Z3375,Z6856,Z3375,Z3375⟩⟩,⟨⟨Z686,Z4627,Z686,Z686⟩,⟨(R u126 Z1545 126),Z5323,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u104 Z2500 104),Z5984,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3594,Z7057,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4022,Z7458,(R u65 Z71 65)⟩,⟨Z969,Z4787,Z969,Z969⟩,⟨Z1808,Z5486,Z1808,Z1808⟩,⟨Z2827,Z6404,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z337 7),Z4247,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1139 7),Z4954,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 (R u102 Z2057 102) 104),Z5674,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u108 Z3107 108),Z6756,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z548,(R Z4404 u93 93),Z548,Z548⟩,⟨(R Z1339 u122 122),(R Z5221 u127 127),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u108 Z2286 108),Z5829,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3427,Z6902,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z720 7),Z4650,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u96 Z1640 96),Z5360,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2556,Z6060,Z2556,Z2556⟩,⟨Z3656,Z7119,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4062,Z7577,(R Z165 u20 20)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z4820 u93 93),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u104 Z1851 104),Z5504,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2875 u127 127),Z6492,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u1 Z392 1),Z4292,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1175 71),Z4996,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2095 57),Z5690,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6786,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u108 Z587 108),Z4488,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1388,Z5281,Z1388,Z1388⟩,⟨(R Z2346 u110 110),Z5847,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3501,(R Z6949 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u96 Z800 96),Z4675,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R u1 Z1663 1),Z5399,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2632,Z6136,Z2632,Z2632⟩,⟨Z3778,Z7199,Z3778,Z3778⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36182 ok36182)
