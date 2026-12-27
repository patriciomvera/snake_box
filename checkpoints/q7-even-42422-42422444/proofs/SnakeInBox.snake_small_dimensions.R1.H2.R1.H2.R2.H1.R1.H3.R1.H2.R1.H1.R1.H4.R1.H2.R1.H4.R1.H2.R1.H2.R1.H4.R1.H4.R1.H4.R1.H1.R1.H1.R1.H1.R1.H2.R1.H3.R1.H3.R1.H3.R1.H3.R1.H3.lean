import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s38559 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359067) (lf 7969786154746709934100) (lf 90117)) (node (lf 126456052375714) (lf 8043600154838469885976) (lf 126456052375714) (lf 126456052375714)) (node (lf 99740291179273090748661770) (lf 8412616117599299239990) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 57731273498697) (lf 1130496975293464602) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1155085) (lf 116557561364487) (lf 909828290939273254) (lf 1155085)) (node (lf 1369121227842879504) (lf 12482723892) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 102762974726248130400518164) (lf 9372062984415078187066) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2056439) (lf 1130512369530224682) (lf 2056439) (lf 2056439))) (node (node (lf 117108257235091) (lf 116557561364532) (lf 117108257235091) (lf 117108257235091)) (node (lf 9224227824150620029082) (lf 15033253984) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 104576584825608357357961242) (lf 8265123246295321624660) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1810621) (lf 134704670769240) (lf 1810621) (lf 1810621))) (node (node (lf 6375612447) (lf 1117009265149542484) (lf 6375612447) (lf 6375612447)) (node (lf 1613893) (lf 1008900881645305900) (lf 1613893) (lf 1613893)) (node (lf 123710025212065) (lf 1103486371437723656) (lf 123710025212065) (lf 123710025212065)) (node (lf 3326247) (lf 828747003226963980) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1335443) (lf 3424613) (lf 7305631313796454940698) (lf 1335443)) (node (lf 837765199679471754) (lf 8412616101106624823320) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6375989323) (lf 954863183674900534) (lf 6375989323) (lf 6375989323)) (node (lf 1941613) (lf 138001058627616) (lf 1941613) (lf 1941613))) (node (node (lf 81605370723245044590002182) (lf 11543085067) (lf 7969885246033140170794) (lf 81605370723245044590002182)) (node (lf 12550856883) (lf 123157516910646) (lf 12550856883) (lf 12550856883)) (node (lf 14967054535) (lf 8265123239698251857992) (lf 14967054535) (lf 14967054535)) (node (lf 2007269) (lf 1130522265537675312) (lf 2007269) (lf 2007269))) (node (node (lf 18143619751945) (lf 954863185889493046) (lf 18143619751945) (lf 18143619751945)) (node (lf 12819325103) (lf 981879282806980652) (lf 12819325103) (lf 12819325103)) (node (lf 6510321755) (lf 9372062998708729348180) (lf 6510321755) (lf 6510321755)) (node (lf 9408965512754617893054) (lf 7305541231908302716936) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 6509830169) (lf 125351439925255) (lf 6509830169) (lf 6509830169)) (node (lf 125907571875973) (lf 900822184887795764) (lf 125907571875973) (lf 125907571875973)) (node (lf 15504007363) (lf 1130484879725854732) (lf 15504007363) (lf 15504007363)) (node (lf 3391797) (lf 7453223273088327909388) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11074084997) (lf 3162479) (lf 972862188887408666) (lf 11074084997)) (node (lf 95119232770189) (lf 9150539907251877609496) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695945) (lf 8265042167208377647162) (lf 1695945) (lf 1695945)) (node (lf 69826438291535) (lf 134702523777060) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 2214731785) (lf 15436177510) (lf 909834889216999492) (lf 2214731785)) (node (lf 105015777091763) (lf 13422395464) (lf 105015777091763) (lf 105015777091763)) (node (lf 48933972287513) (lf 9371981927318366765128) (lf 48933972287513) (lf 48933972287513)) (node (lf 2023655) (lf 1130511271360757822) (lf 2023655) (lf 2023655))) (node (node (lf 119307280490633) (lf 102263910383674) (lf 119307280490633) (lf 119307280490633)) (node (lf 12819341497) (lf 837764095804915756) (lf 12819341497) (lf 12819341497)) (node (lf 69825498701915) (lf 1144037459111002208) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260681) (lf 828753600028393480) (lf 3260681) (lf 3260681))) (node (node (lf 12013838499) (lf 109961363914776) (lf 12013838499) (lf 12013838499)) (node (lf 15503794375) (lf 126450682921012) (lf 15503794375) (lf 15503794375)) (node (lf 1099008066820260004) (lf 1130514566540247052) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3244351) (lf 855760901994168332) (lf 3244351) (lf 3244351)))) (node (node (node (lf 9740205143286557491204) (lf 3506553) (lf 7969786163542802956324) (lf 9740205143286557491204)) (node (lf 4228243495) (lf 1143997876692402200) (lf 4228243495) (lf 4228243495)) (node (lf 14295916739) (lf 9150539925943575281722) (lf 14295916739) (lf 14295916739)) (node (lf 1007735) (lf 1103489671985922086) (lf 1007735) (lf 1007735))) (node (node (lf 3422773267) (lf 1008900883859898412) (lf 8781560015069509140550) (lf 3422773267)) (node (lf 16711622809) (lf 17046683724) (lf 16711622809) (lf 16711622809)) (node (lf 14564270233) (lf 1144034160575987788) (lf 14564270233) (lf 14564270233)) (node (lf 1007675) (lf 1130525565414785092) (lf 1007675) (lf 1007675))) (node (node (lf 981886983751221386) (lf 116557561364556) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4765294659) (lf 1035922479140929580) (lf 4765294659) (lf 4765294659)) (node (lf 140202833862815) (lf 138004682154094) (lf 140202833862815) (lf 140202833862815)) (node (lf 3391773) (lf 6051198665889813790732) (lf 3391773) (lf 3391773))) (node (node (lf 125905692565637) (lf 8264916047727113371672) (lf 125905692565637) (lf 125905692565637)) (node (lf 110514274869385) (lf 1117015860944044084) (lf 110514274869385) (lf 110514274869385)) (node (lf 108203214782563847118798918) (lf 1130507970007253012) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3375437) (lf 693635713455046676) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 548875) (lf 3490139) (lf 101165002719252) (lf 548875)) (node (lf 58827831877675) (lf 7379535382582227583000) (lf 58827831877675) (lf 58827831877675)) (node (lf 113263322349706) (lf 9371846809433940754486) (lf 113263322349706) (lf 113263322349706)) (node (lf 1621361843598311496) (lf 1130511268944838682) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 81000834017446539126980612) (lf 819738698689216523) (lf 1071957877524906022) (lf 81000834017446539126980612)) (node (lf 11879702701) (lf 14630469684) (lf 11879702701) (lf 11879702701)) (node (lf 117112149942421) (lf 1026930672914759752) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056419) (lf 1130525563669954602) (lf 2056419) (lf 2056419))) (node (node (lf 116558434312338) (lf 125351036878859) (lf 116558434312338) (lf 116558434312338)) (node (lf 1548475) (lf 15301689444) (lf 1548475) (lf 1548475)) (node (lf 122610379350171) (lf 8412724220483030745172) (lf 122610379350171) (lf 122610379350171)) (node (lf 69826975227967) (lf 1130534362850115672) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 10805829787) (lf 1008926172627337306) (lf 10805829787) (lf 10805829787)) (node (lf 55530505183301) (lf 1026915280154820652) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101305049) (lf 1103490769484300296) (lf 15101305049) (lf 15101305049)) (node (lf 3309867) (lf 7453178237092054122508) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1089541) (lf 3359079) (lf 6272631660065350516762) (lf 1089541)) (node (lf 59926672416811) (lf 9371846792941266337816) (lf 59926672416811) (lf 59926672416811)) (node (lf 7449862223) (lf 8486511180285328752694) (lf 7449862223) (lf 7449862223)) (node (lf 7315693645) (lf 1130511269347491872) (lf 7315693645) (lf 7315693645))) (node (node (lf 1695889) (lf 12214951990) (lf 972870984980430890) (lf 1695889)) (node (lf 12550824083) (lf 136351656640566) (lf 12550824083) (lf 12550824083)) (node (lf 14967005383) (lf 9150566955237920948296) (lf 14967005383) (lf 14967005383)) (node (lf 8121147495) (lf 138000521297968) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805780629) (lf 1008906381418037302) (lf 10805780629) (lf 10805780629)) (node (lf 12819292319) (lf 1116987273641361452) (lf 12819292319) (lf 12819292319)) (node (lf 6510321749) (lf 9150612001129799385178) (lf 6510321749) (lf 6510321749)) (node (lf 3219847) (lf 5903624711100845686792) (lf 3219847) (lf 3219847))) (node (node (lf 10805780625) (lf 1144039659006836836) (lf 10805780625) (lf 10805780625)) (node (lf 1026930679425286276) (lf 954873077803057204) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 59930430971941) (lf 1130493675819008012) (lf 59930430971941) (lf 59930430971941)) (node (lf 3522869) (lf 828755799320117260) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13221601413) (lf 3342703) (lf 909828290536620064) (lf 13221601413)) (node (lf 8707655931444491223180) (lf 9371927857734559154200) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1646737) (lf 9150485882748046737466) (lf 1646737) (lf 1646737)) (node (lf 17114718439) (lf 1103500666968145956) (lf 17114718439) (lf 17114718439))) (node (node (lf 10805715085) (lf 17046683655) (lf 972886383511928902) (lf 10805715085)) (node (lf 12819308727) (lf 125357748158536) (lf 12819308727) (lf 12819308727)) (node (lf 66526963769369) (lf 981901273039798348) (lf 66526963769369) (lf 66526963769369)) (node (lf 13872496543863466164312) (lf 1103500668712976446) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 7969822190145161560200) (lf 109956263641095) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12819308705) (lf 7822320301741961707564) (lf 12819308705) (lf 12819308705)) (node (lf 12913153249393756454942) (lf 1117018059967381604) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3195149) (lf 891813890416492552) (lf 3195149) (lf 3195149))) (node (node (lf 15235080355) (lf 123155503644696) (lf 15235080355) (lf 15235080355)) (node (lf 1646665) (lf 981901273039798324) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 1130488178797658132) (lf 1892455) (lf 1892455)) (node (lf 3547567) (lf 8781541968785162420236) (lf 3547567) (lf 3547567)))) (node (node (node (lf 109960827576452) (lf 3375485) (lf 1071957877390688292) (lf 109960827576452)) (node (lf 11879702695) (lf 102266124582956) (lf 11879702695) (lf 11879702695)) (node (lf 1728659) (lf 8486484160886587736122) (lf 1728659) (lf 1728659)) (node (lf 1007715) (lf 1103500667102363686) (lf 1007715) (lf 1007715))) (node (node (lf 12013707411) (lf 1116987273641295883) (lf 8191327257303536304202) (lf 12013707411)) (node (lf 34638576050203) (lf 126458065109076) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709622493337) (lf 1117015860944044108) (lf 123709622493337) (lf 123709622493337)) (node (lf 1007725) (lf 1130514570432561222) (lf 1007725) (lf 1007725))) (node (node (lf 6241394715) (lf 7114162187) (lf 6241394715) (lf 6241394715)) (node (lf 5570650179) (lf 8043735273822407524396) (lf 5570650179) (lf 5570650179)) (node (lf 140202699612367) (lf 1130488177992351752) (lf 140202699612367) (lf 140202699612367)) (node (lf 3522845) (lf 828743704692031500) (lf 3522845) (lf 3522845))) (node (node (lf 125355399856260) (lf 9371720692151699734552) (lf 125355399856260) (lf 125355399856260)) (node (lf 13490495625) (lf 1144039658134208564) (lf 13490495625) (lf 13490495625)) (node (lf 127008828350631) (lf 1130514567077117972) (lf 127008828350631) (lf 127008828350631)) (node (lf 3490125) (lf 828750302298767380) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 7969903248337021779988) (lf 77978150488493595035746308)) (node (lf 90068884532267570048622602) (lf 8412553050711841521688) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 42336231399437) (lf 1026920777310109750) (lf 42336231399437) (lf 42336231399437)) (node (lf 61030076801067) (lf 1130525562596212762) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 94567664820362) (lf 954846693215076376) (lf 7969786166841337839658) (lf 94567664820362)) (node (lf 11879686289) (lf 868404) (lf 11879686289) (lf 11879686289)) (node (lf 121510330671253) (lf 1144024264971223112) (lf 121510330671253) (lf 121510330671253)) (node (lf 1859763) (lf 1103486374122078256) (lf 1859763) (lf 1859763))) (node (node (lf 1253523) (lf 136347495333899) (lf 1253523) (lf 1253523)) (node (lf 34638576148527) (lf 136354877866086) (lf 34638576148527) (lf 34638576148527)) (node (lf 122610245001371) (lf 8486529211176512684116) (lf 122610245001371) (lf 122610245001371)) (node (lf 14093884496544902529086) (lf 138004682096744) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1302683) (lf 119856096428122) (lf 1302683) (lf 1302683)) (node (lf 97926090784102505085681668) (lf 1116987273641803820) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1013431976714764448) (lf 1130522262853320712) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3506477) (lf 828750301761896460) (lf 3506477) (lf 3506477)))) (node (node (node (lf 4630585349) (lf 3342697) (lf 855785094605422618) (lf 4630585349)) (node (lf 26941055082509) (lf 83569997873176) (lf 26941055082509) (lf 26941055082509)) (node (lf 1958095) (lf 9150611981338590085174) (lf 1958095) (lf 1958095)) (node (lf 1941733) (lf 134700912672800) (lf 1941733) (lf 1941733))) (node (node (lf 1433759) (lf 1138764) (lf 1071957878195994672) (lf 1433759)) (node (lf 11363716796102272647188) (lf 116560715481146) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 2023647) (lf 9150593976835685220424) (lf 2023647) (lf 2023647)) (node (lf 7986798647) (lf 134703463465030) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805780617) (lf 1116992772475125814) (lf 10805780617) (lf 10805780617)) (node (lf 105015911309487) (lf 7822239236948668891180) (lf 105015911309487) (lf 105015911309487)) (node (lf 761941) (lf 1117012562409242714) (lf 761941) (lf 761941)) (node (lf 3326211) (lf 5903651732698609958920) (lf 3326211) (lf 3326211))) (node (node (lf 1335331) (lf 136348770959466) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 1035937872303685684) (lf 1630279) (lf 1630279)) (node (lf 107598678076773038304280612) (lf 1103478675124649996) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522871) (lf 7969786150348663422988) (lf 3522871) (lf 3522871)))) (node (node (node (lf 7231862348606289805445) (lf 3424627) (lf 7969903254934091546656) (lf 7231862348606289805445)) (node (lf 1433647) (lf 9150593950447406153752) (lf 1433647) (lf 1433647)) (node (lf 6107603027) (lf 1026922976333365306) (lf 6107603027) (lf 6107603027)) (node (lf 17114718383) (lf 1130534359360454692) (lf 17114718383) (lf 17114718383))) (node (node (lf 11879456905) (lf 819749699509993516) (lf 118759604682840) (lf 11879456905)) (node (lf 12819292339) (lf 139651399532616) (lf 12819292339) (lf 12819292339)) (node (lf 12691900407449987383320) (lf 116555346772044) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 136905708437720) (lf 134702925938750) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 6107389979) (lf 954873077803057163) (lf 6107389979) (lf 6107389979)) (node (lf 12685025441) (lf 8486403088396713525292) (lf 12685025441) (lf 12685025441)) (node (lf 15101321435) (lf 1144050653250650218) (lf 15101321435) (lf 15101321435)) (node (lf 3211535) (lf 7969876220142187741192) (lf 3211535) (lf 3211535))) (node (node (lf 1351717) (lf 136349643374616) (lf 1351717) (lf 1351717)) (node (lf 57730333745223) (lf 116555346772020) (lf 57730333745223) (lf 57730333745223)) (node (lf 61029942616103) (lf 1103473178103300116) (lf 61029942616103) (lf 61029942616103)) (node (lf 3162439) (lf 5903651739295679725588) (lf 3162439) (lf 3162439)))) (node (node (node (lf 106507) (lf 3473789) (lf 7969903257133114802212) (lf 106507)) (node (lf 12819226795) (lf 119858310889516) (lf 12819226795) (lf 12819226795)) (node (lf 48933972369429) (lf 8412724206189379584058) (lf 48933972369429) (lf 48933972369429)) (node (lf 811059) (lf 1130534359494672422) (lf 811059) (lf 811059))) (node (node (lf 1728659) (lf 100064886702132) (lf 1728659) (lf 1728659)) (node (lf 11585104751532957843482) (lf 123159932829786) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 9150593986187708924056) (lf 1117018059967332428) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 2056429) (lf 134703462809670) (lf 2056429) (lf 2056429))) (node (node (lf 10478164982626674442252) (lf 139647305891916) (lf 10478164982626674442252) (lf 10478164982626674442252)) (node (lf 14161584323) (lf 954857686116761644) (lf 14161584323) (lf 14161584323)) (node (lf 9371954918371161129118) (lf 1130493675550572552) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3178789) (lf 7453151215494289850380) (lf 3178789) (lf 3178789))) (node (node (lf 10846928735012479320070) (lf 954846689523826712) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1663051) (lf 139646433312820) (lf 1663051) (lf 1663051)) (node (lf 135805189808295) (lf 1130525562193559572) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391829) (lf 7453205263087864905748) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 6272613645666841002010) (lf 1597573)) (node (lf 6862972516324592599178) (lf 900803493458673688) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 100344827939107644646129676) (lf 1144014369366573110) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 109412288176133265261609002) (lf 1130496975696117792) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 647185) (lf 1008889888743620632) (lf 101166479114282) (lf 647185)) (node (lf 3959857203) (lf 109963377180726) (lf 3959857203) (lf 3959857203)) (node (lf 9003002017000365523092) (lf 8486457146985404858440) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 958565) (lf 1103490772168654896) (lf 958565) (lf 958565))) (node (node (lf 1499283) (lf 837769590141796363) (lf 1499283) (lf 1499283)) (node (lf 11732412989545260630046) (lf 139654620758136) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 9224371956933029609626) (lf 1035944469642133588) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1148555360443678942) (lf 6051162634893771505672) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1826975) (lf 1035951068926492768) (lf 1826975) (lf 1826975)) (node (lf 125907571876035) (lf 100060658843700) (lf 125907571876035) (lf 125907571876035)) (node (lf 7181492323) (lf 137997836943368) (lf 7181492323) (lf 7181492323)) (node (lf 3244337) (lf 7453205258689818394636) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630683653) (lf 3457387) (lf 101165405372442) (lf 4630683653)) (node (lf 11068532859376786243596) (lf 8265096191712208519192) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14966972615) (lf 1144014369366818870) (lf 14966972615) (lf 14966972615)) (node (lf 69826438324327) (lf 1103475378200330276) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1187857) (lf 15033524320) (lf 8781541988576371720240) (lf 1187857)) (node (lf 65425170161703) (lf 126456320278586) (lf 65425170161703) (lf 65425170161703)) (node (lf 53332287332425) (lf 9150611991234194735176) (lf 53332287332425) (lf 53332287332425)) (node (lf 16712130743) (lf 138003608961118) (lf 16712130743) (lf 16712130743))) (node (node (lf 14563877001) (lf 981886982677020730) (lf 14563877001) (lf 14563877001)) (node (lf 140200551866527) (lf 9150404810258172526636) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101305045) (lf 9150612004428334268512) (lf 15101305045) (lf 15101305045)) (node (lf 3383707) (lf 693629116385280008) (lf 3383707) (lf 3383707))) (node (node (lf 3422904355) (lf 1144050654123114616) (lf 3422904355) (lf 3422904355)) (node (lf 12027736546106405347334) (lf 116553870311476) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 130307497681061) (lf 1130507969470382092) (lf 130307497681061) (lf 130307497681061)) (node (lf 3473723) (lf 972878683977744396) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1122313) (lf 3408249) (lf 828753601907441700) (lf 1122313)) (node (lf 7449485359) (lf 1035911484293300248) (lf 7449485359) (lf 7449485359)) (node (lf 6107586579) (lf 1144016568389828666) (lf 6107586579) (lf 6107586579)) (node (lf 1958065) (lf 134702523793446) (lf 1958065) (lf 1958065))) (node (node (lf 1450129) (lf 900814492802809900) (lf 891820485338775620) (lf 1450129)) (node (lf 9076653869361651925158) (lf 15301640268) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564368537) (lf 1026940568519524428) (lf 14564368537) (lf 14564368537)) (node (lf 2056315) (lf 1130514570298343492) (lf 2056315) (lf 2056315))) (node (node (lf 120409073901723) (lf 1026930675532202056) (lf 120409073901723) (lf 120409073901723)) (node (lf 104466222547104) (lf 954857684640301100) (lf 104466222547104) (lf 104466222547104)) (node (lf 15101321423) (lf 138000521404464) (lf 15101321423) (lf 15101321423)) (node (lf 3326223) (lf 909801898499457032) (lf 3326223) (lf 3326223))) (node (node (lf 10773132750418740527108) (lf 6862963498122637312024) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 48933166948361) (lf 1026940568519524404) (lf 48933166948361) (lf 48933166948361)) (node (lf 56631493189671) (lf 1130500273425743892) (lf 56631493189671) (lf 56631493189671)) (node (lf 3293511) (lf 7231817312605183361044) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1155211) (lf 3383707) (lf 828759099599880230) (lf 1155211)) (node (lf 16040583343) (lf 11543593004) (lf 16040583343) (lf 16040583343)) (node (lf 51132995510293) (lf 9150611983537613340730) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056437) (lf 1130507971483648042) (lf 2056437) (lf 2056437))) (node (node (lf 3556974613) (lf 109960491499572) (lf 3556974613) (lf 3556974613)) (node (lf 105015911276699) (lf 136354072559706) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232909905947) (lf 1144040757645852748) (lf 52232909905947) (lf 52232909905947)) (node (lf 2007261) (lf 1130522267282505802) (lf 2007261) (lf 2007261))) (node (node (lf 1279072873855746060) (lf 1026937272601968724) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 15235342531) (lf 8486484153190006341676) (lf 15235342531) (lf 15235342531)) (node (lf 12986944728738600517664) (lf 1103478674856214536) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3211559) (lf 8781316788803793485836) (lf 3211559) (lf 3211559))) (node (node (lf 127005875298467) (lf 1035911484024455192) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829979623499) (lf 900819986133090358) (lf 58829979623499) (lf 58829979623499)) (node (lf 1108012517094375590) (lf 1130534358286712852) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3539285) (lf 7231862348601457147924) (lf 3539285) (lf 3539285)))))) (node (node (node (node (node (lf 286725) (lf 3391835) (lf 855785094202769428) (lf 286725)) (node (lf 126456052433063) (lf 819738702179123224) (lf 126456052433063) (lf 126456052433063)) (node (lf 99740291233317385855918090) (lf 8486403093894271664182) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 66527500755017) (lf 1130500273828397082) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5167521805) (lf 10200743947) (lf 972878685722574886) (lf 5167521805)) (node (lf 1369121227842879504) (lf 13422362676) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 121510599237843) (lf 954873077803089992) (lf 121510599237843) (lf 121510599237843)) (node (lf 2023651) (lf 1130514568553513002) (lf 2023651) (lf 2023651))) (node (node (lf 117108257235077) (lf 119852807651339) (lf 117108257235077) (lf 117108257235077)) (node (lf 9224227824150619963546) (lf 136354475212896) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 104576584825608357357895706) (lf 8412697198885266473044) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1126034063100707004) (lf 118755511042136) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 4228112411) (lf 1144030862041055243) (lf 4228112411) (lf 4228112411)) (node (lf 55530505150531) (lf 9150593961442522431532) (lf 55530505150531) (lf 55530505150531)) (node (lf 15101321433) (lf 1130507969201946632) (lf 15101321433) (lf 15101321433)) (node (lf 3162411) (lf 7010456379322219577356) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597587) (lf 3457381) (lf 7453205266386399789082) (lf 1597587)) (node (lf 1417261) (lf 8486403077401597247512) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 9150539923744552026166) (lf 7449731147) (lf 7449731147)) (node (lf 7315742821) (lf 1103486373048336416) (lf 7315742821) (lf 7315742821))) (node (node (lf 1187979) (lf 11543863340) (lf 8781541985277836836906) (lf 1187979)) (node (lf 12282388643) (lf 125356540198966) (lf 12282388643) (lf 12282388643)) (node (lf 1827033) (lf 8412697192288196706376) (lf 1827033) (lf 1827033)) (node (lf 2007253) (lf 1103503966308384816) (lf 2007253) (lf 2007253))) (node (node (lf 48930482233365) (lf 981884780365135883) (lf 48930482233365) (lf 48930482233365)) (node (lf 12819325087) (lf 1026915279751774252) (lf 12819325087) (lf 12819325087)) (node (lf 6241869909) (lf 8412724223781565628506) (lf 6241869909) (lf 6241869909)) (node (lf 3162371) (lf 7453115184498247565320) (lf 3162371) (lf 3162371))) (node (node (lf 10625756950164884619280) (lf 125351439925259) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 125908377182341) (lf 954865381221548084) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007331) (lf 1130488178260787212) (lf 15504007331) (lf 15504007331)) (node (lf 3424565) (lf 7969732107153134878732) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221568645) (lf 3211631) (lf 7231862355198526914592) (lf 13221568645)) (node (lf 97318390243469) (lf 9371900836136794882072) (lf 97318390243469) (lf 97318390243469)) (node (lf 1843407) (lf 8412616119798322495546) (lf 1843407) (lf 1843407)) (node (lf 13503516619794991923246) (lf 1130507971080994852) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 3288473609) (lf 1138794) (lf 107764488405060) (lf 3288473609)) (node (lf 101717107957927) (lf 116561655005256) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426865689) (lf 1117002666804592712) (lf 66526426865689) (lf 66526426865689)) (node (lf 16577781943) (lf 1103490773108179006) (lf 16577781943) (lf 16577781943))) (node (node (lf 101715631349897) (lf 1116994970222805003) (lf 101715631349897) (lf 101715631349897)) (node (lf 12819341489) (lf 9150422824656682041388) (lf 12819341489) (lf 12819341489)) (node (lf 69825498701903) (lf 9372063005305799114848) (lf 69825498701903) (lf 69825498701903)) (node (lf 3293449) (lf 6494019600652427411464) (lf 3293449) (lf 3293449))) (node (node (lf 15235063971) (lf 10201169944) (lf 15235063971) (lf 15235063971)) (node (lf 15503777987) (lf 7114162228) (lf 15503777987) (lf 15503777987)) (node (lf 1099004218327990436) (lf 1130525561656688652) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3277119) (lf 7453376395475658784780) (lf 3277119) (lf 3277119)))) (node (node (node (lf 9740205143287027277830) (lf 3539321) (lf 792723701350400036) (lf 9740205143287027277830)) (node (lf 7449468967) (lf 9372062965723380514840) (lf 7449468967) (lf 7449468967)) (node (lf 14295916691) (lf 9371900854828492554298) (lf 14295916691) (lf 14295916691)) (node (lf 974947) (lf 1130511269750145062) (lf 974947) (lf 974947))) (node (node (lf 5570256915) (lf 1035922479140667399) (lf 972886378143219782) (lf 5570256915)) (node (lf 136351858475160) (lf 119860995244116) (lf 136351858475160) (lf 136351858475160)) (node (lf 16711884953) (lf 1026943867054456908) (lf 16711884953) (lf 16711884953)) (node (lf 2089211) (lf 134703328591940) (lf 2089211) (lf 2089211))) (node (node (lf 8043618172539877081226) (lf 119856096297036) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 5033730115) (lf 94565114150956) (lf 5033730115) (lf 5033730115)) (node (lf 14967070927) (lf 1103458883646619656) (lf 14967070927) (lf 14967070927)) (node (lf 3440925) (lf 6124985642184786214924) (lf 3440925) (lf 3440925))) (node (node (lf 94569074278532) (lf 8486276976612030644248) (lf 94569074278532) (lf 94569074278532)) (node (lf 14564270279) (lf 1035953265466703924) (lf 14564270279) (lf 14564270279)) (node (lf 108203214782563847118798886) (lf 1103489670777962516) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391821) (lf 8781343814799604269076) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 286739) (lf 3539291) (lf 7969849205141493235732) (lf 286739)) (node (lf 58827831861283) (lf 837753098675372056) (lf 58827831861283) (lf 58827831861283)) (node (lf 119860593516682) (lf 954863182198439990) (lf 119860593516682) (lf 119860593516682)) (node (lf 1621361843598295112) (lf 1130512368456482842) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 95117487743109) (lf 900803497686532120) (lf 7969849215037097885734) (lf 95117487743109)) (node (lf 1450159) (lf 15033172020) (lf 1450159) (lf 1450159)) (node (lf 121510599237829) (lf 1035937872303718472) (lf 121510599237829) (lf 121510599237829)) (node (lf 2056403) (lf 138000118644778) (lf 2056403) (lf 2056403))) (node (node (lf 954846693886673028) (lf 125353654517812) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12685107373) (lf 136354743648356) (lf 12685107373) (lf 12685107373)) (node (lf 121510733439179) (lf 8486511196778003169364) (lf 121510733439179) (lf 121510733439179)) (node (lf 69826975096895) (lf 134705073422430) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1319071) (lf 1026940568519524363) (lf 1319071) (lf 1319071)) (node (lf 55531042054213) (lf 9150611975841031946284) (lf 55531042054213) (lf 55531042054213)) (node (lf 123709890961569) (lf 1130512367248523272) (lf 123709890961569) (lf 123709890961569)) (node (lf 3375405) (lf 7969687071156861091852) (lf 3375405) (lf 3375405)))) (node (node (node (lf 872488965) (lf 3424615) (lf 6493992588950267789338) (lf 872488965)) (node (lf 24741897609229) (lf 954846689524023320) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695947) (lf 1008906379203444790) (lf 1695947) (lf 1695947)) (node (lf 7315693613) (lf 1130512368859136032) (lf 7315693613) (lf 7315693613))) (node (node (lf 1302667) (lf 12482723851) (lf 882806693846089776) (lf 1302667)) (node (lf 837769598262853778) (lf 139650191573046) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1827027) (lf 8412724213885960978504) (lf 1827027) (lf 1827027)) (node (lf 8121147447) (lf 1130534360165761072) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268876937) (lf 1026920777309929483) (lf 10268876937) (lf 10268876937)) (node (lf 17114325175) (lf 1144008871808237612) (lf 17114325175) (lf 17114325175)) (node (lf 6510321741) (lf 9371972930014716657754) (lf 6510321741) (lf 6510321741)) (node (lf 3252619) (lf 7453151213295266594824) (lf 3252619) (lf 3252619))) (node (node (lf 15100813465) (lf 1117019160754192486) (lf 15100813465) (lf 15100813465)) (node (lf 8412670170696942895236) (lf 981894675969933364) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 57731139018789) (lf 1130494775330652172) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359031) (lf 7453250294686092181516) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11074183301) (lf 3482023) (lf 972878685319921696) (lf 11074183301)) (node (lf 8707709976289488486540) (lf 8412724187497681911832) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1843345) (lf 9371846811632964010042) (lf 1843345) (lf 1843345)) (node (lf 16040911055) (lf 1130525563267301412) (lf 16040911055) (lf 16040911055))) (node (node (lf 11879456909) (lf 17046683659) (lf 108864000032838) (lf 11879456909)) (node (lf 12416639143) (lf 126457259802696) (lf 12416639143) (lf 12416639143)) (node (lf 66526426767385) (lf 1008922871206674508) (lf 66526426767385) (lf 66526426767385)) (node (lf 1693419988264583272) (lf 1130522266477199422) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1269787) (lf 109956263641099) (lf 1269787) (lf 1269787)) (node (lf 12819243169) (lf 8043681230626878980140) (lf 12819243169) (lf 12819243169)) (node (lf 105785658228184424664121374) (lf 1144039658134257764) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244301) (lf 972878683709308936) (lf 3244301) (lf 3244301))) (node (node (lf 12013887651) (lf 125354526933016) (lf 12013887651) (lf 12013887651)) (node (lf 48933166964805) (lf 1008922871206674484) (lf 48933166964805) (lf 48933166964805)) (node (lf 57731273482279) (lf 1103469879568367636) (lf 57731273482279) (lf 57731273482279)) (node (lf 3178821) (lf 7969903243938975268876) (lf 3178821) (lf 3178821)))) (node (node (node (lf 109961364447364) (lf 3391869) (lf 7453376408669798318116) (lf 109961364447364)) (node (lf 12819243183) (lf 109962706092076) (lf 12819243183) (lf 12819243183)) (node (lf 14698569923) (lf 981886980462428218) (lf 14698569923) (lf 14698569923)) (node (lf 1007699) (lf 1130522264866586662) (lf 1007699) (lf 1007699))) (node (node (lf 14161191059) (lf 1116987274916986924) (lf 972888577166475338) (lf 14161191059)) (node (lf 32439015923739) (lf 14227947604) (lf 32439015923739) (lf 32439015923739)) (node (lf 119311307448473) (lf 1144037459110920268) (lf 119311307448473) (lf 119311307448473)) (node (lf 1007709) (lf 1103500669249847366) (lf 1007709) (lf 1007709))) (node (node (lf 1812111373) (lf 9329000524) (lf 1812111373) (lf 1812111373)) (node (lf 6644392003) (lf 8265096202707324796972) (lf 6644392003) (lf 6644392003)) (node (lf 140202699612319) (lf 1103469878763061256) (lf 140202699612319) (lf 140202699612319)) (node (lf 3178785) (lf 7010429357724455305228) (lf 3178785) (lf 3178785))) (node (node (lf 1026915284114751620) (lf 819738698689445912) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119310502109321) (lf 126450951569460) (lf 119310502109321) (lf 119310502109321)) (node (lf 135805726941383) (lf 1103500665894404116) (lf 135805726941383) (lf 135805726941383)) (node (lf 3539277) (lf 7010483405318030360596) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1138821) (lf 3375457) (lf 909808495569223700) (lf 1138821)) (node (lf 90068884532267569981440010) (lf 837753100688637976) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 59928551710733) (lf 1035927976699068470) (lf 59928551710733) (lf 59928551710733)) (node (lf 61030076604459) (lf 137999044902938) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 94567463469188) (lf 981868287690473483) (lf 792726999885283370) (lf 94567463469188)) (node (lf 1450129) (lf 16643981364) (lf 1450129) (lf 1450129)) (node (lf 9003002018649834406084) (lf 8043735289215570313288) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1728691) (lf 1130507971886301232) (lf 1728691) (lf 1728691))) (node (node (lf 1302681) (lf 136348770959412) (lf 1302681) (lf 1302681)) (node (lf 34638576148511) (lf 139653412798566) (lf 34638576148511) (lf 34638576148511)) (node (lf 120410684874907) (lf 1026937270387376212) (lf 120410684874907) (lf 120410684874907)) (node (lf 14093884496544902398014) (lf 5460866824533992112136) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12819095707) (lf 1117012563684425818) (lf 12819095707) (lf 12819095707)) (node (lf 97926681079912863791333380) (lf 1144008871808679980) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859683) (lf 1103503963624030216) (lf 1859683) (lf 1859683)) (node (lf 3522861) (lf 7010483400919983849484) (lf 3522861) (lf 3522861)))) (node (node (node (lf 2483134469) (lf 3359083) (lf 891813891624452122) (lf 2483134469)) (node (lf 59926672416805) (lf 1116976278525280280) (lf 59926672416805) (lf 59926672416805)) (node (lf 13893198023) (lf 1035927976967716918) (lf 13893198023) (lf 13893198023)) (node (lf 1941677) (lf 1130534359092019232) (lf 1941677) (lf 1941677))) (node (node (lf 1695903) (lf 14228217940) (lf 855780693203468336) (lf 1695903)) (node (lf 1387172460461588500) (lf 119859250413626) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 2023623) (lf 9371954905720602493000) (lf 2023623) (lf 2023623)) (node (lf 17114800375) (lf 138001998348358) (lf 17114800375) (lf 17114800375))) (node (node (lf 12416458905) (lf 900822189384204346) (lf 12416458905) (lf 12416458905)) (node (lf 105015911309471) (lf 8412535047308448284716) (lf 105015911309471) (lf 105015911309471)) (node (lf 761933) (lf 1144034160576118874) (lf 761933) (lf 761933)) (node (lf 3449251) (lf 828747002958528520) (lf 3449251) (lf 3449251))) (node (node (lf 2617548835) (lf 139646433312779) (lf 2617548835) (lf 2617548835)) (node (lf 12027628456416746422278) (lf 109958276907060) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 107598678058756990325784612) (lf 1130500272888872972) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3359035) (lf 792710507210866700) (lf 3359035) (lf 3359035)))) (node (node (node (lf 73735) (lf 3473779) (lf 909815092638990368) (lf 73735)) (node (lf 3288719403) (lf 9371954879332323426328) (lf 3288719403) (lf 3288719403)) (node (lf 5704933443) (lf 1035930175722324026) (lf 5704933443) (lf 5704933443)) (node (lf 140203773452463) (lf 1130496976098770982) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1187977) (lf 837764092583575559) (lf 7969903271426765963326) (lf 1187977)) (node (lf 12282388647) (lf 14227767372) (lf 12282388647) (lf 12282388647)) (node (lf 15101272277) (lf 1117009263874179148) (lf 15101272277) (lf 15101272277)) (node (lf 136905708437688) (lf 138001460822078) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 50031738740763) (lf 954873081494143048) (lf 50031738740763) (lf 50031738740763)) (node (lf 12416589985) (lf 900814490588217388) (lf 12416589985) (lf 12416589985)) (node (lf 123710025195727) (lf 137998105485324) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244303) (lf 882780300735184904) (lf 3244303) (lf 3244303))) (node (node (lf 29140078338083) (lf 139648178307096) (lf 29140078338083) (lf 29140078338083)) (node (lf 48933166964745) (lf 1117009263874179124) (lf 48933166964745) (lf 48933166964745)) (node (lf 65427989127207) (lf 1130494775867523092) (lf 65427989127207) (lf 65427989127207)) (node (lf 3211591) (lf 6272586620770541846548) (lf 3211591) (lf 3211591)))) (node (node (node (lf 221195) (lf 3506557) (lf 972867686445547556) (lf 221195)) (node (lf 16040452267) (lf 123156845821996) (lf 16040452267) (lf 16040452267)) (node (lf 51133264076869) (lf 9150593969139103825978) (lf 51133264076869) (lf 51133264076869)) (node (lf 679987) (lf 1103478677137915946) (lf 679987) (lf 679987))) (node (node (lf 12013756563) (lf 102258474123275) (lf 12013756563) (lf 12013756563)) (node (lf 11585104749883086422042) (lf 125358956118106) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1794139) (lf 1144039658134208588) (lf 1794139) (lf 1794139)) (node (lf 2056413) (lf 138001997692998) (lf 2056413) (lf 2056413))) (node (node (lf 1279072873855795220) (lf 981901276328181844) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 15235326147) (lf 9150539918246993887276) (lf 15235326147) (lf 15235326147)) (node (lf 1843297) (lf 1103473177297993736) (lf 1843297) (lf 1843297)) (node (lf 3195173) (lf 7969660049559096819724) (lf 3195173) (lf 3195173))) (node (node (lf 10847144907794593103878) (lf 981868287690702872) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 50033081294923) (lf 1144050653250650164) (lf 50033081294923) (lf 50033081294923)) (node (lf 1108016365720846534) (lf 134700107366420) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3424597) (lf 7969714097152671875092) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1204363) (lf 3514795) (lf 828750302701420570) (lf 1204363)) (node (lf 783720904639398026) (lf 7822320290746845429784) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12249124504285601103884) (lf 8265096208204882935862) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 109412288176133265261412394) (lf 1103478676466827296) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 385055) (lf 1026904287253135384) (lf 855777394668585002) (lf 385055)) (node (lf 3959873587) (lf 12214435894) (lf 3959873587) (lf 3959873587)) (node (lf 9003002018649834291348) (lf 954873079279550536) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 958549) (lf 1130512369932877872) (lf 958549) (lf 958549))) (node (node (lf 1499295) (lf 900819990360948790) (lf 1499295) (lf 1499295)) (node (lf 11732696719070832476190) (lf 900814488306352172) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 9224362949183415074970) (lf 9371981933915436531796) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1148555360443678910) (lf 6272523563778688778248) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 14966841503) (lf 123154631311456) (lf 14966841503) (lf 14966841503)) (node (lf 125908377182403) (lf 954863182198259764) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504023779) (lf 1130534357481406472) (lf 15504023779) (lf 15504023779)) (node (lf 3260721) (lf 7969714092754625363980) (lf 3260721) (lf 3260721)))) (node (node (node (lf 4630814725) (lf 3506539) (lf 7969849208440028119066) (lf 4630814725)) (node (lf 97318390292645) (lf 8412670144302153367576) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714439) (lf 900822185156345914) (lf 16040714439) (lf 16040714439)) (node (lf 61030076833871) (lf 1130496975964553252) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1140957193) (lf 15301640203) (lf 7969903263730184568880) (lf 1140957193)) (node (lf 11437512784544503578662) (lf 12483117114) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769429) (lf 9371972920119112007752) (lf 66526963769429) (lf 66526963769429)) (node (lf 17114783975) (lf 16443179112) (lf 17114783975) (lf 17114783975))) (node (node (lf 14564139161) (lf 1035930178205564986) (lf 14564139161) (lf 14564139161)) (node (lf 140200551833775) (lf 7379535393577343860780) (lf 140200551833775) (lf 140200551833775)) (node (lf 123160135155924) (lf 9371972933313251541088) (lf 123160135155924) (lf 123160135155924)) (node (lf 3178761) (lf 720650714149552136) (lf 3178761) (lf 3178761))) (node (node (lf 6644129827) (lf 94568200896536) (lf 6644129827) (lf 6644129827)) (node (lf 12027736546106338197510) (lf 119852807847988) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 125909316706469) (lf 1130511268005314572) (lf 125909316706469) (lf 125909316706469)) (node (lf 3506491) (lf 101164465848332) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9739988966106397196292) (lf 3424633) (lf 828755800930730020) (lf 9739988966106397196292)) (node (lf 3154468903) (lf 9150620972045170425880) (lf 3154468903) (lf 3154468903)) (node (lf 12470404363979179180050) (lf 8265096210403906191418) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 1941681) (lf 101166210834470) (lf 1941681) (lf 1941681))) (node (node (lf 1204243) (lf 94563100622859) (lf 972885278631592004) (lf 1204243)) (node (lf 12416639129) (lf 15435874380) (lf 12416639129) (lf 12416639129)) (node (lf 16711950553) (lf 1035947767908483148) (lf 16711950553) (lf 16711950553)) (node (lf 1040507) (lf 1103500669115629636) (lf 1040507) (lf 1040507))) (node (node (lf 120409073868947) (lf 109958276907019) (lf 120409073868947) (lf 120409073868947)) (node (lf 104465954111648) (lf 981879282807177260) (lf 104465954111648) (lf 104465954111648)) (node (lf 17114603743) (lf 138001460928574) (lf 17114603743) (lf 17114603743)) (node (lf 3195163) (lf 972852293282758664) (lf 3195163) (lf 3195163))) (node (node (lf 10773348923200854310916) (lf 7379472332187444281368) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729259970569) (lf 1117012562409111604) (lf 57729259970569) (lf 57729259970569)) (node (lf 65428391780391) (lf 134702523645972) (lf 65428391780391) (lf 65428391780391)) (node (lf 3342663) (lf 7305604288900155785236) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1269899) (lf 3408255) (lf 855785095410728998) (lf 1269899)) (node (lf 8781505959783715651750) (lf 136350985551916) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 102762974726248130400632900) (lf 1035930175990972474) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007267) (lf 1103489672254357546) (lf 2007267) (lf 2007267))) (node (node (lf 5704458261) (lf 5100699659) (lf 5704458261) (lf 5704458261)) (node (lf 105015911211163) (lf 139652607492186) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232909840411) (lf 136347495776332) (lf 52232909840411) (lf 52232909840411)) (node (lf 2007229) (lf 1130525565817438282) (lf 2007229) (lf 2007229))) (node (node (lf 1302559) (lf 116555346771979) (lf 1302559) (lf 1302559)) (node (lf 14161633475) (lf 981879283881033772) (lf 14161633475) (lf 14161633475)) (node (lf 1585320401457348640) (lf 1130500272620437512) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3227943) (lf 6051225687487578062860) (lf 3227943) (lf 3227943))) (node (node (lf 127005875364007) (lf 1116976278525083672) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829979639883) (lf 7822320307239519846454) (lf 58829979639883) (lf 58829979639883)) (node (lf 1108016365720617126) (lf 1130491477735243802) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3178841) (lf 7969732111551181389844) (lf 3178841) (lf 3178841)))))) (node (node (node (node (node (lf 548869) (lf 3440987) (lf 909828289731313684) (lf 548869)) (node (lf 1035927981531652258) (lf 9150404799263056248856) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 99740291233317385788735498) (lf 900819988146356278) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66527500738633) (lf 138001058578458) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5167489029) (lf 10201686040) (lf 999900283486847014) (lf 5167489029)) (node (lf 167129056133136) (lf 622644) (lf 167129056133136) (lf 167129056133136)) (node (lf 119311307530437) (lf 981894675969966152) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023635) (lf 1103500667370799146) (lf 2023635) (lf 2023635))) (node (node (lf 83572884127876) (lf 119856096297012) (lf 83572884127876) (lf 83572884127876)) (node (lf 9224218816401005428890) (lf 139653010145376) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 104576584816600607743361050) (lf 8486484175180238897236) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2089087) (lf 138003205652568) (lf 2089087) (lf 2089087))) (node (node (lf 6375596059) (lf 1144030862913814612) (lf 6375596059) (lf 6375596059)) (node (lf 55531042021443) (lf 9371954890327439704108) (lf 55531042021443) (lf 55531042021443)) (node (lf 123710025179297) (lf 1103489669972656136) (lf 123710025179297) (lf 123710025179297)) (node (lf 3195179) (lf 7231817308207136849932) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597603) (lf 3506533) (lf 7969714100451206758426) (lf 1597603)) (node (lf 26941055131685) (lf 900803495471939608) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989319) (lf 8412697182392592056374) (lf 6375989319) (lf 6375989319)) (node (lf 7315742797) (lf 1130507970812559392) (lf 7315742797) (lf 7315742797))) (node (node (lf 1302673) (lf 425995) (lf 7969903260431649685546) (lf 1302673)) (node (lf 12282388627) (lf 126456051843126) (lf 12282388627) (lf 12282388627)) (node (lf 1777863) (lf 8486484168583169130568) (lf 1777863) (lf 1777863)) (node (lf 2023543) (lf 1130525564072607792) (lf 2023543) (lf 2023543))) (node (node (lf 48929945329673) (lf 981884783653765174) (lf 48929945329673) (lf 48929945329673)) (node (lf 17114325179) (lf 1035922479140732972) (lf 17114325179) (lf 17114325179)) (node (lf 6241869901) (lf 9371954915616207143002) (lf 6241869901) (lf 6241869901)) (node (lf 3187075) (lf 630578721601978376) (lf 3187075) (lf 3187075))) (node (node (lf 10805829785) (lf 1117018061242564708) (lf 10805829785) (lf 10805829785)) (node (lf 1026937276696404162) (lf 1116994970222805044) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1035953273856082082) (lf 1130491476795719692) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3473717) (lf 738667311682322444) (lf 3473717) (lf 3473717)))) (node (node (node (lf 10000375941) (lf 3285391) (lf 828753601639006240) (lf 10000375941)) (node (lf 6936768500368374268044) (lf 8412697165899917639704) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1843401) (lf 8486403096093294919738) (lf 1843401) (lf 1843401)) (node (lf 13503584176538449985582) (lf 1130512369127571492) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 3288604689) (lf 16643981323) (lf 1071964475802632260) (lf 3288604689)) (node (lf 12416639155) (lf 119860189937736) (lf 12416639155) (lf 12416639155)) (node (lf 66526963769417) (lf 1144024264971468872) (lf 66526963769417) (lf 66526963769417)) (node (lf 2023607) (lf 1130512370872401982) (lf 2023607) (lf 2023607))) (node (node (lf 119307817394313) (lf 1116994971498381370) (lf 119307817394313) (lf 119307817394313)) (node (lf 12819341473) (lf 9371783753541599313964) (lf 12819341473) (lf 12819341473)) (node (lf 69825364451407) (lf 1035953265735155812) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326217) (lf 828755799051681800) (lf 3326217) (lf 3326217))) (node (node (lf 11476983971) (lf 116558433779736) (lf 11476983971) (lf 11476983971)) (node (lf 15503843527) (lf 136347495530548) (lf 15503843527) (lf 15503843527)) (node (lf 9003074083391570215076) (lf 76974069186572) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3309887) (lf 7969885229540465754124) (lf 3309887) (lf 3309887)))) (node (node (node (lf 83572548509828) (lf 3187075) (lf 891813892295540772) (lf 83572548509828)) (node (lf 7449600047) (lf 11543150636) (lf 7449600047) (lf 7449600047)) (node (lf 1794259) (lf 8265123232001670463546) (lf 1794259) (lf 1794259)) (node (lf 974931) (lf 1130512369261789222) (lf 974931) (lf 974931))) (node (node (lf 1220755) (lf 94565113888779) (lf 8781623065464292442182) (lf 1220755)) (node (lf 1531963) (lf 123159530176596) (lf 1531963) (lf 1531963)) (node (lf 123709622493385) (lf 1035951066443415628) (lf 123709622493385) (lf 123709622493385)) (node (lf 2056411) (lf 1130534361507938372) (lf 2056411) (lf 2056411))) (node (node (lf 2214813717) (lf 123154631229516) (lf 2214813717) (lf 2214813717)) (node (lf 5033746499) (lf 1116987273641558060) (lf 5033746499) (lf 5033746499)) (node (lf 17114587355) (lf 1130480481410842632) (lf 17114587355) (lf 17114587355)) (node (lf 3473693) (lf 6272559594774731063308) (lf 3473693) (lf 3473693))) (node (node (lf 125355869642914) (lf 774702705905336344) (lf 125355869642914) (lf 125355869642914)) (node (lf 13490512009) (lf 125351439925300) (lf 13490512009) (lf 13490512009)) (node (lf 131407143526599) (lf 1103490770289606676) (lf 131407143526599) (lf 131407143526599)) (node (lf 3440973) (lf 6051252713483388846100) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 548883) (lf 3211615) (lf 7453376399873705295892) (lf 548883)) (node (lf 90067113590792198824411146) (lf 7822257240352062128152) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 119860392116362) (lf 981884780365316150) (lf 119860392116362) (lf 119860392116362)) (node (lf 61030211084331) (lf 1130514567479771162) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 774698310208405636) (lf 83572212465688) (lf 972868785957175334) (lf 774698310208405636)) (node (lf 11879686289) (lf 15301640244) (lf 11879686289) (lf 11879686289)) (node (lf 121510599237781) (lf 109958276939848) (lf 121510599237781) (lf 121510599237781)) (node (lf 2056371) (lf 1130534359763107882) (lf 2056371) (lf 2056371))) (node (node (lf 116558232961156) (lf 7113965579) (lf 116558232961156) (lf 116558232961156)) (node (lf 1548461) (lf 139653278580836) (lf 1548461) (lf 1548461)) (node (lf 121510733373595) (lf 9150593983432754987092) (lf 121510733373595) (lf 121510733373595)) (node (lf 69826438225983) (lf 138003608305758) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12819112095) (lf 1035947770391609434) (lf 12819112095) (lf 12819112095)) (node (lf 55531042086981) (lf 9371972904725949218860) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101304993) (lf 1130514566271811592) (lf 15101304993) (lf 15101304993)) (node (lf 3391789) (lf 693631315408535564) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1409359877) (lf 3457383) (lf 828753601236353050) (lf 1409359877)) (node (lf 59926403964965) (lf 1008889885857775640) (lf 59926403964965) (lf 59926403964965)) (node (lf 1695943) (lf 9150593966940080570422) (lf 1695943) (lf 1695943)) (node (lf 7315497005) (lf 1130514567882424352) (lf 7315497005) (lf 7315497005))) (node (node (lf 1433739) (lf 12483387450) (lf 891813893100847152) (lf 1433739)) (node (lf 1387172460461703204) (lf 109963645616186) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1728711) (lf 8486511190180933402696) (lf 1728711) (lf 1728711)) (node (lf 8523800679) (lf 138001461477438) (lf 8523800679) (lf 8523800679))) (node (node (lf 12416393365) (lf 1026920779927552054) (lf 12416393365) (lf 12416393365)) (node (lf 17114325167) (lf 7379517379178834346028) (lf 17114325167) (lf 17114325167)) (node (lf 794717) (lf 1035947768177016922) (lf 794717) (lf 794717)) (node (lf 3293443) (lf 7969660047360073564168) (lf 3293443) (lf 3293443))) (node (node (lf 15100813457) (lf 1144040758518464614) (lf 15100813457) (lf 15100813457)) (node (lf 1026937276495052932) (lf 1008916274136809524) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 59930162274341) (lf 1103475376589717516) (lf 59930162274341) (lf 59930162274341)) (node (lf 3408183) (lf 7969759128750899150860) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221666949) (lf 3359091) (lf 101165808025632) (lf 13221666949)) (node (lf 8707709974640019669132) (lf 8486511163792654336024) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123159128375440) (lf 981886979388571706) (lf 123159128375440) (lf 123159128375440)) (node (lf 16040911023) (lf 134701181108260) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187981) (lf 17046790270) (lf 1071965575314260038) (lf 1187981)) (node (lf 135802102669479) (lf 13422641224) (lf 135802102669479) (lf 135802102669479)) (node (lf 12691792317210304249880) (lf 1026937269984591948) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 1693419988264583256) (lf 1103503967247908926) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 6107160603) (lf 109960491532360) (lf 6107160603) (lf 6107160603)) (node (lf 12685090993) (lf 8265042159511796252716) (lf 12685090993) (lf 12685090993)) (node (lf 12913288357932668928030) (lf 9372063007504822370404) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3326221) (lf 101164197412872) (lf 3326221) (lf 3326221))) (node (node (lf 15235113123) (lf 126454038577176) (lf 15235113123) (lf 15235113123)) (node (lf 57729259987013) (lf 1026937269984591924) (lf 57729259987013) (lf 57729259987013)) (node (lf 65428391796839) (lf 1130491477332590612) (lf 65428391796839) (lf 65428391796839)) (node (lf 3195205) (lf 909804097522712588) (lf 3195205) (lf 3195205)))) (node (node (node (lf 109961364504713) (lf 3416479) (lf 7969885242734605287460) (lf 109961364504713)) (node (lf 16040468655) (lf 11543347244) (lf 16040468655) (lf 16040468655)) (node (lf 14698569875) (lf 9150566947541339553850) (lf 14698569875) (lf 14698569875)) (node (lf 1007667) (lf 1130525563401519142) (lf 1007667) (lf 1007667))) (node (node (lf 1269907) (lf 1144008872681259052) (lf 8781623067663315697738) (lf 1269907)) (node (lf 11585104751532957909034) (lf 136353669906516) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 136903762026649) (lf 1035953265466703948) (lf 136903762026649) (lf 136903762026649)) (node (lf 893021) (lf 1130522267014070342) (lf 893021) (lf 893021))) (node (node (lf 6241345549) (lf 136347495530507) (lf 6241345549) (lf 6241345549)) (node (lf 13356277955) (lf 8412670155297269645356) (lf 13356277955) (lf 13356277955)) (node (lf 17114587343) (lf 1130491476527284232) (lf 17114587343) (lf 17114587343)) (node (lf 3244321) (lf 7231790286609372577804) (lf 3244321) (lf 3244321))) (node (node (lf 125355869642884) (lf 837753097467363352) (lf 125355869642884) (lf 125355869642884)) (node (lf 14564270217) (lf 1144040757645852724) (lf 14564270217) (lf 14564270217)) (node (lf 135805726941351) (lf 1130522263658627092) (lf 135805726941351) (lf 135805726941351)) (node (lf 3342675) (lf 7231844334202947633172) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1204357) (lf 3408225) (lf 972858890352525332) (lf 1204357)) (node (lf 102816082665643) (lf 9150422813661565763608) (lf 102816082665643) (lf 102816082665643)) (node (lf 12249124504285601153092) (lf 100062672289846) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 58830516477995) (lf 1130534358689366042) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 253969) (lf 981868290979348504) (lf 891813892698193962) (lf 253969)) (node (lf 1466419) (lf 17046683700) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406036) (lf 8265096218100487585864) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9224480056518695862450) (lf 1103489672657010736) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1499289) (lf 139646432870411) (lf 1499289) (lf 1499289)) (node (lf 69823216705591) (lf 16643981418) (lf 69823216705591) (lf 69823216705591)) (node (lf 9224371956933029675210) (lf 9150611997831264501844) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 140204310388959) (lf 5682227753418909384712) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 14966579355) (lf 1144034160575987719) (lf 14966579355) (lf 14966579355)) (node (lf 97926681115941660810297348) (lf 9372062976718496792620) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6913040483) (lf 1130525561388253192) (lf 6913040483) (lf 6913040483)) (node (lf 3178801) (lf 7231844329804901122060) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630618117) (lf 3391851) (lf 909828290133966874) (lf 4630618117)) (node (lf 59926403915789) (lf 1143997876692156440) (lf 59926403915789) (lf 59926403915789)) (node (lf 14966972619) (lf 9371981917422762115126) (lf 14966972619) (lf 14966972619)) (node (lf 15906676909) (lf 1103473179177041956) (lf 15906676909) (lf 15906676909))) (node (node (lf 1695919) (lf 14630871130) (lf 7453376415266868084784) (lf 1695919)) (node (lf 1499191) (lf 123157785346106) (lf 1499191) (lf 1499191)) (node (lf 1108007568621060294) (lf 8486529204579442917448) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 16712130791) (lf 138002266783818) (lf 16712130791) (lf 16712130791))) (node (node (lf 14563942553) (lf 954865381221548043) (lf 14563942553) (lf 14563942553)) (node (lf 140200551866551) (lf 8486322023603420708908) (lf 140200551866551) (lf 140200551866551)) (node (lf 15101305051) (lf 8486529217773582450784) (lf 15101305051) (lf 15101305051)) (node (lf 3514795) (lf 7010456377123196321800) (lf 3514795) (lf 3514795))) (node (node (lf 2885984291) (lf 139647305891946) (lf 2885984291) (lf 2885984291)) (node (lf 98531217785703672605851654) (lf 1117002666804314164) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 107598678076771388835266596) (lf 134702523580428) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3391803) (lf 855785093665898508) (lf 3391803) (lf 3391803)))) (node (node (node (lf 319495) (lf 3252619) (lf 972865487422292000) (lf 319495)) (node (lf 3288719399) (lf 8486529178191163850776) (lf 3288719399) (lf 3288719399)) (node (lf 5704933395) (lf 102261695545402) (lf 5704933395) (lf 5704933395)) (node (lf 1144045712428351662) (lf 1103478676869480486) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 11879587985) (lf 837764098019508268) (lf 972881980096708670) (lf 11879587985)) (node (lf 12819292327) (lf 14630469708) (lf 12819292327) (lf 12819292327)) (node (lf 14564368585) (lf 1144030862041055308) (lf 14564368585) (lf 14564368585)) (node (lf 1121531563521802424) (lf 1130534361105285182) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 85232590957989897410068490) (lf 981894679258415176) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 104466222612656) (lf 9150485875051465343020) (lf 104466222612656) (lf 104466222612656)) (node (lf 140202833862875) (lf 134700107522068) (lf 140202833862875) (lf 140202833862875)) (node (lf 3260687) (lf 7969885227341442498568) (lf 3260687) (lf 3260687))) (node (node (lf 55528894275619) (lf 774702702281457688) (lf 55528894275619) (lf 55528894275619)) (node (lf 57729259986953) (lf 1144030862041055284) (lf 57729259986953) (lf 57729259986953)) (node (lf 57731273252903) (lf 1130496974890811412) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227975) (lf 828747003763834900) (lf 3227975) (lf 3227975)))) (node (node (node (lf 352267) (lf 3539325) (lf 8781623046772594769956) (lf 352267)) (node (lf 12819226791) (lf 125355869110316) (lf 12819226791) (lf 12819226791)) (node (lf 51133264076821) (lf 8486529196882861523002) (lf 51133264076821) (lf 51133264076821)) (node (lf 111830139851395718072385586) (lf 1130500274902138922) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14161240211) (lf 102263909990452) (lf 14161240211) (lf 14161240211)) (node (lf 105016045559979) (lf 126458467762266) (lf 105016045559979) (lf 105016045559979)) (node (lf 52233044189211) (lf 126450951569484) (lf 52233044189211) (lf 52233044189211)) (node (lf 2056381) (lf 1103512763877933126) (lf 2056381) (lf 2056381))) (node (node (lf 1279072873855795212) (lf 1008922874092453972) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 13624729795) (lf 9371900847131911159852) (lf 13624729795) (lf 13624729795)) (node (lf 53332690018337) (lf 1130494775062216712) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227941) (lf 8191020978444014092300) (lf 3227941) (lf 3227941))) (node (node (lf 10847144912193109417990) (lf 1008889885857579032) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 50032947060803) (lf 7379535399074901999670) (lf 50032947060803) (lf 50032947060803)) (node (lf 1108016365720846502) (lf 137998642249748) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3473749) (lf 720657311219318804) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1335435) (lf 3375461) (lf 7010483408616565243930) (lf 1335435)) (node (lf 837765199746654346) (lf 8043681219631762702360) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1695823) (lf 8412670160794827784246) (lf 1695823) (lf 1695823)) (node (lf 109412288167125515646877738) (lf 1130500274231050272) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 647199) (lf 83572212711448) (lf 7453367404769078444074) (lf 647199)) (node (lf 3959840803) (lf 116560447045686) (lf 3959840803) (lf 3959840803)) (node (lf 14564352199) (lf 9150539933640156676168) (lf 14564352199) (lf 14564352199)) (node (lf 958517) (lf 1130514568956166192) (lf 958517) (lf 958517))) (node (node (lf 100066162573458) (lf 100064886882358) (lf 100066162573458) (lf 100066162573458)) (node (lf 96114251522628260181950494) (lf 94563100688428) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 9224371956382669815962) (lf 1117009263874359380) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1148555360443547838) (lf 6493884492663606050824) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1318945) (lf 1117015860944044043) (lf 1318945) (lf 1318945)) (node (lf 125908377215173) (lf 1008906378532012084) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369789635) (lf 666609718516678668) (lf 15369789635) (lf 15369789635)) (node (lf 3309873) (lf 6272631652368769122316) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9463472261) (lf 3539307) (lf 7453376403172240179226) (lf 9463472261)) (node (lf 97318390292621) (lf 8486457120597125791768) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040845519) (lf 7822320309438543102010) (lf 16040845519) (lf 16040845519)) (node (lf 69826438324303) (lf 1103478676735262756) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 2214731789) (lf 15301959780) (lf 972881985465417790) (lf 2214731789)) (node (lf 1396180759832092722) (lf 136351925076026) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 53332287332377) (lf 1035937872572366920) (lf 53332287332377) (lf 53332287332377)) (node (lf 2089207) (lf 138004682702958) (lf 2089207) (lf 2089207))) (node (node (lf 88520954912905) (lf 102261695397895) (lf 88520954912905) (lf 88520954912905)) (node (lf 140200551833759) (lf 837764093791649836) (lf 140200551833759) (lf 140200551833759)) (node (lf 1826911) (lf 1035951066711900256) (lf 1826911) (lf 1826911)) (node (lf 3211529) (lf 6272631650169745866760) (lf 3211529) (lf 3211529))) (node (node (lf 11208532131) (lf 10200973336) (lf 11208532131) (lf 11208532131)) (node (lf 13490512067) (lf 123151745384500) (lf 13490512067) (lf 13490512067)) (node (lf 130307497435301) (lf 1103490769752735756) (lf 130307497435301) (lf 130307497435301)) (node (lf 3522875) (lf 1071957875780075532) (lf 3522875) (lf 3522875)))) (node (node (node (lf 79791760533807327459983364) (lf 3449251) (lf 7969759141945038684196) (lf 79791760533807327459983364)) (node (lf 4228243499) (lf 9371981900930087698456) (lf 4228243499) (lf 4228243499)) (node (lf 1745107) (lf 8412670162993851039802) (lf 1745107) (lf 1745107)) (node (lf 15973843120) (lf 138001058676774) (lf 15973843120) (lf 15973843120))) (node (node (lf 1812111379) (lf 954857688331354156) (lf 7969903275824812474438) (lf 1812111379)) (node (lf 16711622839) (lf 868428) (lf 16711622839) (lf 16711622839)) (node (lf 15101272217) (lf 119853881704524) (lf 15101272217) (lf 15101272217)) (node (lf 1007723) (lf 1130522266879852612) (lf 1007723) (lf 1007723))) (node (node (lf 837756402512576650) (lf 109960491778120) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 103366442483872) (lf 1008900880974053420) (lf 103366442483872) (lf 103366442483872)) (node (lf 15101321375) (lf 138002266234954) (lf 15101321375) (lf 15101321375)) (node (lf 3277083) (lf 5682263784414951669772) (lf 3277083) (lf 3277083))) (node (node (lf 88255274414894044026257412) (lf 774702703892070424) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57730333745161) (lf 1144034160575987764) (lf 57730333745161) (lf 57730333745161)) (node (lf 61029808136231) (lf 138001058529300) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162443) (lf 7453178241490100633620) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1400971) (lf 3441023) (lf 882806693175001126) (lf 1400971)) (node (lf 1450033) (lf 139649520484396) (lf 1450033) (lf 1450033)) (node (lf 102762974726248130400632852) (lf 9371981919621785370682) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007251) (lf 1130511270018580522) (lf 2007251) (lf 2007251))) (node (node (lf 46732801155093) (lf 9328754740) (lf 46732801155093) (lf 46732801155093)) (node (lf 102816351084699) (lf 125359358771296) (lf 102816351084699) (lf 102816351084699)) (node (lf 50033349713947) (lf 139646433312844) (lf 50033349713947) (lf 50033349713947)) (node (lf 1941725) (lf 138002266128458) (lf 1941725) (lf 1941725))) (node (node (lf 2214846491) (lf 116557561544788) (lf 2214846491) (lf 2214846491)) (node (lf 15235375299) (lf 9150566939844758159404) (lf 15235375299) (lf 15235375299)) (node (lf 1585320401323098144) (lf 134702523547656) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3260711) (lf 6272586616372495335436) (lf 3260711) (lf 3260711))) (node (node (lf 100067236438178) (lf 1143997876691959832) (lf 100067236438178) (lf 100067236438178)) (node (lf 58829979607107) (lf 8043681236124437119030) (lf 58829979607107) (lf 58829979607107)) (node (lf 9076870067985174806694) (lf 1130493676758532122) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3227993) (lf 828753600833699860) (lf 3227993) (lf 3227993)))))) (node (node (node (node (node (lf 286731) (lf 3473755) (lf 972878684514615316) (lf 286731)) (node (lf 1400875) (lf 9371765728147973521432) (lf 1400875) (lf 1400875)) (node (lf 981897982089117834) (lf 9150485880549023481910) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1621353597059760200) (lf 1130507970409906202) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 5167751181) (lf 83572212269080) (lf 101166210678822) (lf 5167751181)) (node (lf 11879702701) (lf 14227767348) (lf 11879702701) (lf 11879702701)) (node (lf 121510330785989) (lf 1008916274136842312) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023603) (lf 1130522265135022122) (lf 2023603) (lf 2023603))) (node (node (lf 954846693886673028) (lf 123154631229492) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9224227823600260169882) (lf 126459138850916) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122610379350219) (lf 981901274113589332) (lf 122610379350219) (lf 122610379350219)) (node (lf 69826975227999) (lf 1103512765085892696) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 6375858207) (lf 1008926169741606923) (lf 6375858207) (lf 6375858207)) (node (lf 46734412161093) (lf 8486529189186280128556) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101321377) (lf 1130511267736879112) (lf 15101321377) (lf 15101321377)) (node (lf 3244331) (lf 7305604284502109274124) (lf 3244331) (lf 3244331)))) (node (node (node (lf 873787397950750852) (lf 3539301) (lf 720660609754202138) (lf 873787397950750852)) (node (lf 26941055131661) (lf 9150485864056349065240) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731143) (lf 8412724203990356328502) (lf 7449731143) (lf 7449731143)) (node (lf 7315742765) (lf 1103489671583268896) (lf 7315742765) (lf 7315742765))) (node (node (lf 1433745) (lf 1138740) (lf 909820590197129258) (lf 1433745)) (node (lf 12550824099) (lf 12214681654) (lf 12550824099) (lf 12550824099)) (node (lf 2023641) (lf 981894677043822664) (lf 2023641) (lf 2023641)) (node (lf 8523817079) (lf 134701986414640) (lf 8523817079) (lf 8523817079))) (node (node (lf 48930482233353) (lf 1008906378532012043) (lf 48930482233353) (lf 48930482233353)) (node (lf 12819292335) (lf 94565113954348) (lf 12819292335) (lf 12819292335)) (node (lf 761947) (lf 1026940568922259546) (lf 761947) (lf 761947)) (node (lf 3195139) (lf 5682263782215928414216) (lf 3195139) (lf 3195139))) (node (node (lf 15100813471) (lf 1144039658134208523) (lf 15100813471) (lf 15100813471)) (node (lf 954873085387358340) (lf 1144016568389681204) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1876069) (lf 1103472078054785036) (lf 1876069) (lf 1876069)) (node (lf 3506485) (lf 828753600296828940) (lf 3506485) (lf 3506485)))) (node (node (node (lf 11074117765) (lf 3309935) (lf 855785095008075808) (lf 11074117765)) (node (lf 8707709976289488486564) (lf 9150566928849641881624) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15101141137) (lf 900822187169611834) (lf 15101141137) (lf 15101141137)) (node (lf 13503584176538181550126) (lf 1130514568150859812) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 9731940489) (lf 16644137080) (lf 909835988728627270) (lf 9731940489)) (node (lf 105015777091751) (lf 123158724870216) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287234073) (lf 9372062992111659581512) (lf 53332287234073) (lf 53332287234073)) (node (lf 2039929) (lf 1130514569895690302) (lf 2039929) (lf 2039929))) (node (node (lf 119309428007049) (lf 1144016569262653498) (lf 119309428007049) (lf 119309428007049)) (node (lf 12819308721) (lf 900814488574951468) (lf 12819308721) (lf 12819308721)) (node (lf 69825364451359) (lf 9371981942711529554020) (lf 69825364451359) (lf 69825364451359)) (node (lf 3178765) (lf 828759097586614280) (lf 3178765) (lf 3178765))) (node (node (lf 12013854883) (lf 119856968712216) (lf 12013854883) (lf 12013854883)) (node (lf 1035941177416278210) (lf 139646433067060) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 1099008066820014244) (lf 1130534357749841932) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3350935) (lf 891789699013197836) (lf 3350935) (lf 3350935)))) (node (node (node (lf 900803498022609028) (lf 3219847) (lf 101166076461092) (lf 900803498022609028)) (node (lf 11879702699) (lf 100067101294636) (lf 11879702699) (lf 11879702699)) (node (lf 1728707) (lf 8412697184591615311930) (lf 1728707) (lf 1728707)) (node (lf 974899) (lf 1130514568285077542) (lf 974899) (lf 974899))) (node (node (lf 10403094675) (lf 94567328989228) (lf 8781650087062056714310) (lf 10403094675)) (node (lf 34638576115739) (lf 125358553464916) (lf 34638576115739) (lf 34638576115739)) (node (lf 136904298930389) (lf 123152416637004) (lf 136904298930389) (lf 136904298930389)) (node (lf 2056379) (lf 1103492972668338246) (lf 2056379) (lf 2056379))) (node (node (lf 2214813709) (lf 125351037075467) (lf 2214813709) (lf 2214813709)) (node (lf 5570617411) (lf 1144008871808434220) (lf 5570617411) (lf 5570617411)) (node (lf 14967070879) (lf 1103463281693196296) (lf 14967070879) (lf 14967070879)) (node (lf 3490077) (lf 6493920523659648335884) (lf 3490077) (lf 3490077))) (node (node (lf 1026915284114751620) (lf 9150359763266782461976) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14564270277) (lf 1117018059967332404) (lf 14564270277) (lf 14564270277)) (node (lf 131407143526567) (lf 1130512368053829652) (lf 131407143526567) (lf 131407143526567)) (node (lf 3457357) (lf 6272613642368306118676) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 548899) (lf 3277151) (lf 7969885233938512265236) (lf 548899)) (node (lf 90068884478223274941366282) (lf 8264979098121896673304) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 981897982089117834) (lf 1008906378532192310) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 59930564976683) (lf 1130522264061280282) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 79174300680324) (lf 954846689523597323) (lf 828759099868315690) (lf 79174300680324)) (node (lf 1450157) (lf 15435874356) (lf 1450157) (lf 1450157)) (node (lf 119311307415701) (lf 1117002666804346952) (lf 119311307415701) (lf 119311307415701)) (node (lf 1859795) (lf 138001058758704) (lf 1859795) (lf 1859795))) (node (node (lf 116558434312324) (lf 9329000500) (lf 116558434312324) (lf 116558434312324)) (node (lf 1564735) (lf 15435907174) (lf 1564735) (lf 1564735)) (node (lf 122610245066907) (lf 9371954912317672259668) (lf 122610245066907) (lf 122610245066907)) (node (lf 14093884496544902529118) (lf 1130534363252768862) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14966595743) (lf 119853881704455) (lf 14966595743) (lf 14966595743)) (node (lf 55530505150469) (lf 9371981911925203976236) (lf 55530505150469) (lf 55530505150469)) (node (lf 15101272225) (lf 1103500665089097736) (lf 15101272225) (lf 15101272225)) (node (lf 3457325) (lf 6272613637970259607564) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2483101701) (lf 3309929) (lf 828755800259641370) (lf 2483101701)) (node (lf 59926403964941) (lf 1026904284635693080) (lf 59926403964941) (lf 59926403964941)) (node (lf 1827023) (lf 1026920777712959542) (lf 1827023) (lf 1827023)) (node (lf 13429720636300764741676) (lf 1130525562998865952) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1695883) (lf 13422911560) (lf 101166881767472) (lf 1695883)) (node (lf 1387172460461703188) (lf 12482871354) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1827015) (lf 1008916274808094792) (lf 1827015) (lf 1827015)) (node (lf 8523800631) (lf 134703329247300) (lf 8523800631) (lf 8523800631))) (node (node (lf 14563877013) (lf 100064887128118) (lf 14563877013) (lf 14563877013)) (node (lf 17114325151) (lf 819749695282135084) (lf 17114325151) (lf 17114325151)) (node (lf 6241820749) (lf 9371981937213971415130) (lf 6241820749) (lf 6241820749)) (node (lf 3318163) (lf 666607518621007880) (lf 3318163) (lf 3318163))) (node (node (lf 1008894837821472912) (lf 136347495776267) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1026937276696404100) (lf 1026930672914726964) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 107598678076773038304280644) (lf 1130496974353940492) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3424567) (lf 765688909446594572) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221798021) (lf 3391859) (lf 7453376406470775062560) (lf 13221798021)) (node (lf 8707709976289488437388) (lf 1008889886529028120) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728595) (lf 1008908577555447866) (lf 1728595) (lf 1728595)) (node (lf 17114718415) (lf 1103512761596231716) (lf 17114718415) (lf 17114718415))) (node (node (lf 10805715081) (lf 94567328546860) (lf 111063023288394) (lf 10805715081)) (node (lf 16577405111) (lf 136352864600136) (lf 16577405111) (lf 16577405111)) (node (lf 12691900403601361141784) (lf 1035944469373550668) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 1693419988130267224) (lf 1130525565012131902) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 6107127827) (lf 954873077803057159) (lf 6107127827) (lf 6107127827)) (node (lf 12685090977) (lf 8412616112101741101100) (lf 12685090977) (lf 12685090977)) (node (lf 12913288357382577569822) (lf 1144040757645885542) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3162383) (lf 7305793433487435923464) (lf 3162383) (lf 3162383))) (node (node (lf 8338730055520019054755) (lf 10201415704) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 40136939708425) (lf 1035944469373550644) (lf 40136939708425) (lf 40136939708425)) (node (lf 61029942616135) (lf 1103472078591655956) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342661) (lf 972854492306014220) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1138699) (lf 3441021) (lf 8781541981979301953572) (lf 1138699)) (node (lf 11745452199) (lf 116559775957036) (lf 11745452199) (lf 11745452199)) (node (lf 1744981) (lf 9371927876426256826426) (lf 1744981) (lf 1744981)) (node (lf 811091) (lf 137999850209318) (lf 811091) (lf 811091))) (node (node (lf 1466515) (lf 100059182432267) (lf 1466515) (lf 1466515)) (node (lf 11585104751532957909018) (lf 139652204838996) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 136904298930329) (lf 125351439925324) (lf 136904298930329) (lf 136904298930329)) (node (lf 1711434936395595868) (lf 1130525565549002822) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 2214764557) (lf 136348770959436) (lf 2214764557) (lf 2214764557)) (node (lf 13624713411) (lf 8486457131592242069548) (lf 13624713411) (lf 13624713411)) (node (lf 17114587295) (lf 1103472077786349576) (lf 17114587295) (lf 17114587295)) (node (lf 3277089) (lf 7305577262904345001996) (lf 3277089) (lf 3277089))) (node (node (lf 1368103) (lf 900803493190074392) (lf 1368103) (lf 1368103)) (node (lf 972888033719779464) (lf 136347495776308) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 131407143297191) (lf 1103503964429336596) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375445) (lf 7305631310497920057364) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1335429) (lf 3440993) (lf 1071938082557460500) (lf 1335429)) (node (lf 102815948431523) (lf 9371783742546483036184) (lf 102815948431523) (lf 102815948431523)) (node (lf 12249124504285601153036) (lf 1116992771199696950) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 109412288176133265261609034) (lf 1130494776672829472) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 385041) (lf 1008889885857349643) (lf 972878685991010346) (lf 385041)) (node (lf 3691421747) (lf 102266795671606) (lf 3691421747) (lf 3691421747)) (node (lf 9002984002601856041108) (lf 8412670170690432434248) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 991349) (lf 1130511270421233712) (lf 991349) (lf 991349))) (node (node (lf 12282224787) (lf 139647305891892) (lf 12282224787) (lf 12282224787)) (node (lf 69823216705567) (lf 17046683754) (lf 69823216705567) (lf 69823216705567)) (node (lf 9224371956933029675162) (lf 9371972926716181774420) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 140203773386943) (lf 5903588682303826657288) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1564831) (lf 1144034161448697946) (lf 1564831) (lf 1564831)) (node (lf 117111478853827) (lf 900819985864507444) (lf 117111478853827) (lf 117111478853827)) (node (lf 7181475939) (lf 134699302060040) (lf 7181475939) (lf 7181475939)) (node (lf 3211569) (lf 7305631306099873546252) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2483200005) (lf 3441003) (lf 972878684917268506) (lf 2483200005)) (node (lf 11068532857727317475340) (lf 8043735262827291246616) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16040714443) (lf 1116992771199942710) (lf 16040714443) (lf 16040714443)) (node (lf 1957999) (lf 1130494776941264932) (lf 1957999) (lf 1957999))) (node (node (lf 927837191354318986) (lf 15033171979) (lf 7969885249331675054128) (lf 927837191354318986)) (node (lf 34638307680295) (lf 125356808634426) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777753) (lf 1026930673317609544) (lf 1777753) (lf 1777753)) (node (lf 2040055) (lf 134704671424600) (lf 2040055) (lf 2040055))) (node (node (lf 12416393353) (lf 954865384912748602) (lf 12416393353) (lf 12416393353)) (node (lf 140200551866543) (lf 819749697295401004) (lf 140200551866543) (lf 140200551866543)) (node (lf 14832853205) (lf 1026943867457142880) (lf 14832853205) (lf 14832853205)) (node (lf 3547567) (lf 7969687068957837836296) (lf 3547567) (lf 3547567))) (node (node (lf 2886000675) (lf 1144050653250650123) (lf 2886000675) (lf 2886000675)) (node (lf 12027736542807803314182) (lf 1144024264971190324) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 107598678076773038304034852) (lf 138001058463756) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3440955) (lf 891813890684928012) (lf 3440955) (lf 3440955)))) (node (node (node (lf 581639) (lf 3375481) (lf 999887085186564128) (lf 581639)) (node (lf 4228259887) (lf 9371972893730832941080) (lf 4228259887) (lf 4228259887)) (node (lf 6107586627) (lf 1116994970222952506) (lf 6107586627) (lf 6107586627)) (node (lf 16040960177) (lf 1130500274633703462) (lf 16040960177) (lf 16040960177))) (node (node (lf 1319057) (lf 900814488306286599) (lf 7969885260326791331908) (lf 1319057)) (node (lf 16577454263) (lf 15033172044) (lf 16577454263) (lf 16577454263)) (node (lf 16711885013) (lf 1008926169741606988) (lf 16711885013) (lf 16711885013)) (node (lf 136905573990584) (lf 1103490773510832196) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 102815008776339) (lf 1008916277022687304) (lf 102815008776339) (lf 102815008776339)) (node (lf 104466222612640) (lf 9371846803936382615596) (lf 104466222612640) (lf 104466222612640)) (node (lf 123710025195679) (lf 137999716098084) (lf 123710025195679) (lf 123710025195679)) (node (lf 3293455) (lf 891787499989942280) (lf 3293455) (lf 3293455))) (node (node (lf 55528894341157) (lf 6715389545532692463640) (lf 55528894341157) (lf 55528894341157)) (node (lf 57730333745221) (lf 1008926169741606964) (lf 57730333745221) (lf 57730333745221)) (node (lf 61029808365607) (lf 1103478675661520916) (lf 61029808365607) (lf 61029808365607)) (node (lf 3260743) (lf 7010456383720266088468) (lf 3260743) (lf 3260743)))) (node (node (node (lf 614411) (lf 3359103) (lf 828755801064947750) (lf 614411)) (node (lf 16040452263) (lf 126455380754476) (lf 16040452263) (lf 16040452263)) (node (lf 48933972254741) (lf 1026922976736215098) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023669) (lf 138001058709546) (lf 2023669) (lf 2023669))) (node (node (lf 1220629) (lf 109955995041803) (lf 1220629) (lf 1220629)) (node (lf 105015911276715) (lf 14630600794) (lf 105015911276715) (lf 105015911276715)) (node (lf 51133398212635) (lf 1117019159478976588) (lf 51133398212635) (lf 51133398212635)) (node (lf 2007277) (lf 1130534361642156102) (lf 2007277) (lf 2007277))) (node (node (lf 1279072873453092876) (lf 1026937269984591883) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 14161600707) (lf 8412697176895033917484) (lf 14161600707) (lf 14161600707)) (node (lf 1585320401457348696) (lf 1130496974085505032) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3162407) (lf 666609717644263436) (lf 3162407) (lf 3162407))) (node (node (lf 88859811120685952352403462) (lf 1026904284635496472) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829040083011) (lf 8412553067204515938358) (lf 58829040083011) (lf 58829040083011)) (node (lf 1071983720075411622) (lf 1103512760522489876) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3490133) (lf 8781370836397368541204) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1597579) (lf 3391845) (lf 7231844337501482516506) (lf 1597579)) (node (lf 837764100167843978) (lf 8265042148516679974936) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5302214727) (lf 8486457137089800208438) (lf 5302214727) (lf 5302214727)) (node (lf 109412288176132714901618730) (lf 134702523744288) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 647215) (lf 11543085063) (lf 7453376411968333201450) (lf 647215)) (node (lf 3959840787) (lf 119858981978166) (lf 3959840787) (lf 3959840787)) (node (lf 1777875) (lf 9371900862525073948744) (lf 1777875) (lf 1777875)) (node (lf 2040053) (lf 1103500667773452336) (lf 2040053) (lf 2040053))) (node (node (lf 1253401) (lf 954863182198259723) (lf 1253401) (lf 1253401)) (node (lf 12819325111) (lf 954857684640104492) (lf 12819325111) (lf 12819325111)) (node (lf 1810525) (lf 1144030862041235540) (lf 1810525) (lf 1810525)) (node (lf 1148555359906676926) (lf 828739306377019400) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 6509830175) (lf 1144037459983581280) (lf 6509830175) (lf 6509830175)) (node (lf 117111478853765) (lf 1026920777309929524) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369789603) (lf 1103463281961631756) (lf 15369789603) (lf 15369789603)) (node (lf 3375413) (lf 828752500785184780) (lf 3375413) (lf 3375413)))) (node (node (node (lf 10000343173) (lf 3342701) (lf 7969903251635556663322) (lf 10000343173)) (node (lf 103915460059301) (lf 954846691000483864) (lf 103915460059301) (lf 103915460059301)) (node (lf 15101190345) (lf 8043681238323460374586) (lf 15101190345) (lf 15101190345)) (node (lf 69826438324271) (lf 1130500274499485732) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 3288473613) (lf 15435874315) (lf 104465953521726) (lf 3288473613)) (node (lf 1396180759362289702) (lf 139650460008506) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 66526426865737) (lf 9150620998433449492552) (lf 66526426865737) (lf 66526426865737)) (node (lf 17114783927) (lf 1103489673596534846) (lf 17114783927) (lf 17114783927))) (node (node (lf 101715094446217) (lf 102261695397899) (lf 101715094446217) (lf 101715094446217)) (node (lf 9371806279240076607646) (lf 8043618180232095678508) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 53332690034767) (lf 9371981940512506298464) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227913) (lf 6493992579054663139336) (lf 3227913) (lf 3227913))) (node (node (lf 11476967587) (lf 100065759117336) (lf 11476967587) (lf 11476967587)) (node (lf 13893181639) (lf 125351037075508) (lf 13893181639) (lf 13893181639)) (node (lf 1099008066820260036) (lf 1130512367516958732) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3162431) (lf 7969849200743446724620) (lf 3162431) (lf 3162431)))) (node (node (node (lf 9740205138888510980100) (lf 3473785) (lf 765702103586127908) (lf 9740205138888510980100)) (node (lf 7449468971) (lf 1116976278525526040) (lf 7449468971) (lf 7449468971)) (node (lf 14698586323) (lf 954865382698156090) (lf 14698586323) (lf 14698586323)) (node (lf 974965) (lf 1130507971215212582) (lf 974965) (lf 974965))) (node (node (lf 5570207763) (lf 981879286095626284) (lf 8191264204709729747014) (lf 5570207763)) (node (lf 136901614297241) (lf 16643981388) (lf 136901614297241) (lf 136901614297241)) (node (lf 16711885001) (lf 1117012562409111628) (lf 16711885001) (lf 16711885001)) (node (lf 1007707) (lf 1103503967650562116) (lf 1007707) (lf 1007707))) (node (node (lf 981871590588432522) (lf 1144024265844047944) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1597507) (lf 1026915279751970860) (lf 1597507) (lf 1597507)) (node (lf 140202833862863) (lf 138003608412254) (lf 140202833862863) (lf 140202833862863)) (node (lf 3375389) (lf 5903624713299868942348) (lf 3375389) (lf 3375389))) (node (node (lf 125905692565667) (lf 7822194189957278826520) (lf 125905692565667) (lf 125905692565667)) (node (lf 13490512069) (lf 1035951066443415604) (lf 13490512069) (lf 13490512069)) (node (lf 65427854647335) (lf 1103486372243030036) (lf 65427854647335) (lf 65427854647335)) (node (lf 3195211) (lf 7969687075554907602964) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1663115) (lf 3473791) (lf 891813892429758502) (lf 1663115)) (node (lf 1369121227842879504) (lf 12214255668) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 102762974726246480931749908) (lf 1144016568390074426) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2007219) (lf 1103490771766001706) (lf 2007219) (lf 2007219))) (node (node (lf 5704687637) (lf 116553870114827) (lf 5704687637) (lf 5704687637)) (node (lf 9224227824150620029098) (lf 126458870415456) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 104576584825608357357961290) (lf 1144050653250650188) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1941693) (lf 1130534361910591562) (lf 1941693) (lf 1941693))) (node (node (lf 4228128799) (lf 1117009263874179083) (lf 4228128799) (lf 4228128799)) (node (lf 8338874188302428700867) (lf 8412724198492798189612) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101321437) (lf 138001058430984) (lf 15101321437) (lf 15101321437)) (node (lf 3309863) (lf 6493947545257412608012) (lf 3309863) (lf 3309863))) (node (node (lf 126455515504802) (lf 7822239225953552613400) (lf 126455515504802) (lf 126455515504802)) (node (lf 99739700883462732043010058) (lf 8265042165009354391606) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66527500755045) (lf 1130494776270176282) (lf 66527500755045) (lf 66527500755045)) (node (lf 3277145) (lf 7969759133148945661972) (lf 3277145) (lf 3277145)))))))
set_option maxRecDepth 524288 in
private def p38559 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x492603f840aa48f03140618d6ca48b1a7415691810d95490e3c2920b05014906378865ca47f08946d4523d805a016a91cce670bba3ba23a4c8670e91471615a91aea20f1b946ff8e0d0bba452470547398cea1bbc883884c8e271ce4389472b8cea471440e472980ee1cac02a84af1d12061439491aa8e5702e406280c3017e38646bb92391b5d1ca60cb84af1d1213ec0c2807700aa088c39480a10172030c05f8d77245e36ba394c22300ee015437386e30ea21d4c394872b0fbe1dec0fa81f3056a003c8cf833f07fe02b404380911b5d48ee4338784a47304c401e83e500cd480e901877aa46f015491052359cce363491080c3228148ce3a788650e8d48c61188280a45f01e48f9521f8856487a8fcc423084e3ba2397c7770efe1c94397873b0fb247e2916c753014148ae050874f0ea61c94395873b0faa47e68fc805ea45321543ea5225832e46d437386e3067e0ad414287950e4a1d3c3bb80a103ea4892913c77f10221f62912c1531bfd488e0d88220a44306dc0f952198bba486290fc079243b1b94205521b8dea0d7290cc3650775485e0108220a42b1b94211842724273a748a48e9aa423184c1b284fb080948368a48eeea40f481c37a920d06b9483e70591491c19483613a86e70dc606348f5520b90ce1e5a904c07f085602da903c2750dce1b8c1638197067d48160b38e18a40721543a952018d121a048ffc42d0be547f614191fb8e5e1e728fcc005076947de03980751c0147d603c91a4a3e700f404651f180b646a605091a90e7547a613a82c703f91d76422875ca3bf1b9c3718209157e18e455c51c38dc629e453e863914ed3af637a86f10dce3af48ef807923d207b413a91c3048e071411051b387be0ea20f6d1e91ca239c40d980551d7a088c37a86f10dce1b8c0f68095013605ec8d98e3306963aac1238271067e476615a91e283db07b48e18eaa83db47a473891df00f23af411186f50de21b9c13e824704e2088401091cf1c2a01cc8ec91ef018a07b28ecc27123be01e48ec841d234602dc0cd8f0ea3df09548f6c055235547ae16a833ea3d3477c02391d923cf01e404751e5a3921dda8f1c27f227e07c28f0c8650eed477e75e91c323b54776433875aa3b71bd437886e70496093c03e827123a9476675e86f50de21b9c05180a7051a033412591d7849e47560df8220a3a721943e851d181421d6c8c3c8670ea13af68c38ebca32b1bd48ca51a7a34e059c03c8dc6a30f461c1a38eaaa30f47047469187044a39441138dc7008e01e404682c9233d473e0c9918aa39b011c04651cb81ca04728e4c8650e75471e1f284b4a38b21e442651c3868e3af28e0c6e7236f01f48db512d80fe44b28dfc72f0efd46f601e8064a37721ec8d6c86d1069461e3738a6911461b945388197235a461a8dcc77f01421cbc3ab51ad8dce1b948d651b784e208720f6ce3306923af20f2c1e5002e07b28dac6e70dca46c28d9c17b0dce1b940be8e15236301ec8d651af836e07c28d6c0ed02c546ae13f80a10f2a46a6432874ea34f05940b38df91b8e4696022808ca3471b94212842123433bdc8a48efea33f1b9c371919d814a029c19f519b84ea46660de81fca32f123c085519581a20d728c9c019232300940f1518f8086445a8c6c6ad0e221ce643b873910d321a4377518b8dce1b948c4c07b02c5461e0a88e14a1f31a9c87c47b18c921c6a39bc7370f6145d68ba87b2838f071c0e486948e6b1cd443051718a5a45c28c2c6a90c061b228c1c15102e545de3539176a30321643d0c86d0f4145e615180268af71bbc2bd917910d545fe0e18026a2fb1abc38947ab90f21eaa8bdc7f122f321b440a51778db61c4a8bac8790f3d44be15787a38dde44bc3d151738d2e1b328b8c1a10af1214642886748fe721743f9516f8096079a8b6c7ef100321e440047af8dfe0d62368c69f0da11cce39987af057945ae373830106060a9c10d5169a2c21a528b3c76322cb21743d1516385260a2c05b51618042008c2d2515f839a09cc10d515d84e208628adc26f04351c8e2288459072200443e588650e4545662bb915790b6217440b5155802a008c1d35153838206fc89e515180fa06fc138821a847f06fc11f8218a29f0c94180514d81a201928a5c0e90209452603f843306ea103a8a3c129228b03940825143820a00840f45141850244fe3bb88650f290c16373830b060944f637383048f7f21943df513b8dc644e61868702a26f02a405981aea26b1b041e35133815e009a898c6ef104244be42e886e838707040e18694a25b10d4207512b8d6e1b42894c43d016d449e067818b026206ba892c0cf02860192891c12901ca041a36bc69f0dad44860688068a23f1634381511d9b1a13ec6ca4581831e06bc2c08702a23701fc1b78406a23310b41ef836d078d445e06983e900d144560c78587222710bc2b85111885a0f941e3510f81a60fa403344078856101a886c6ab09921b32885c5250dbe0fe4312910989fe1bbc400910790f221a2882c2730439440e36f862507f2186a880c6970d9616c487fc859103f21b440f50fd8dde1e3c4258870a1f71b7c29283f90a09111e2908500887f10fc22380b6a1f31b2c38890f790ae43d643c8876a1e703d40af50f184ee07f2231c6970d561b32230c46108c6009a877c1c504de0812364c6970d91) (ReplayFast.packedGroup 6 0x100c20282eb0e0e05a2985c6e50db21b8c373870d05d231bc18e8c7f09f613e427a86110c1a399c6ae930985720adc39c53038dca1b9c9818e24a60f184c63553058316065c0cc927501621b9437380c1018602ec6fd8e251c5e38cc70e8da5259a487c70c93039c5a0ba430984fb18d546e68dc81f282d318b41b4836b02d21ce2980c6131cf14bfe12a80b301621b8c32a85c903e644fe89f8284a5fb088470c52fb878e0f2402f484f90da213c33a52f984460832943d2871c054bde029802f00b54bd61478358a51302c405586e7036206dc94452f38b921952978c1671b5d4bbe74692c51ca14bb612e82531d254bae05980b10dc6107c2118eef1e1e4ba62f78654a5cf184c77d52e580a600c41ed805ca46b1b9491a52e384ca3a32970c3cf07694b7e2e481fea5bb10a48d15203a40607d296dce2d229238aa96cc8450f854b5e3ab820d0f1320443c451d580fa475296ad2d51c294b160df92c4a5ab0ba474652d3837e092a968c2671ca54b3e07292708fb71f1c3ed52cd80f21b9c11e821ca46748cc05052cb808e09040df81e2a59339d41748e92a58f01f495552c58dce01f411d821ea5870a3c12551e9837a47a2960c15114894afe0b58db8a57b059c6d5474b8ed61d2a95dc2e904194ae603a820ca52f1a5c94b52018c96480295bc6f50de21b9c127824d256b099c11052ab8dce4aaa3dac86d0f694ace1638358a5630a3c0f152af809604128e6c2230505090e03c80cb04864732956c34b1c054aae0e2826f04414aa607c80ff147d4a9e1e78e08a54b03e45f8472d8f120044408872ca54709a40fe52a18d964a7e377885910da21aa939c07b24e54a7637a812d02520d5a94dc65906b11cd639a87f6a53309a48cc52978d4e1b2a401c86d10054a5631b865c90b7217442d47b38eae0282366ca91252a1b9c55d869d05321b3494982af02664a5a366d2930dc62c5c3738abb0db21e7c43c87b3244a2a9c3d487c910c61a7494a86f30cf21a2c16e82db162a273c35386cd096e130c2658aeb159a1254249839f228d4a563738abb0dc62c5c37a9295061e0c54553835705ba0b6c58a8a91139e1a5c3538299252e0abc3d487c910c61b3426484cb16021114566529781f2273a94ad28d25260b243738abb0dc62c5c36c8aa705361abc15e87ad10da1ed41775293a4ea38123f8c86d0fe14a4626e8590a51f1a7414c82aea51b49d4703528b8dea0d62944c2211cf14a1e1a38e04a50b084c3c288670f2e0a12941c29905594a0676384231da949f603d86e724f949fe0c9833ea4fb087c10e80210162462a93dc3db0062017a93cc59524ef17fc8805275832246d2939c0e702c1489614d831505dd470e06491f490ef21e443b9176913f09f43448681113e3af490391c2a43738043098e0ca32b033c8ca51cf819e04c4032511da23a35a244fd1c124361b8c13c86e7239e49cc8da91f724a21bd413e835d0dca29f45348a711146227c2188655016e172405c81ad244a15c42a281511c21151e0a985471c2149ce37382790dc6486c8f552558dca1b8c88a521ba39e09f40c6921aa4a710c405b525184a60954729523f887a15c291ac4250842494a917c6e30dce065c93951ef818e48ba8e7c27d239e49528d2c1bd03c5373605280ab234937266e68dc91b4205946d14dc982de059c6e451cf8de619e4345923f04f20d2493a9235239e051c09f849524a2029491791ef017e03146d252518dc61b9c93b523d8d3a49428f7d1c1114229bc8f78a6501fe37528e7d23524ea48fc1a491c10de619e43459279002a00fc021923d239e126406289bb23ee47048f78a6f01f6375293cc0d300c948d691f82790dc61b9c91a819724ef0b6c19f5235a46a49c60cb9270a3df09e412a80550dc647bc20e86550b92450491052358046006c91f82790692491c93a825503de01548e086e50dc629c453c88a1235610741fd8655081e172491a8e82a4eb48fc13c86e30dce05ec939c2c9067d49c6164811ca4a30a64928526f8bfa452491a51878142461c3c2526d90ca1e0a91fc27d248138ee71d923f1b5d49ae0638064a4d3034c933c3e500d949963728e8322923a02931c05504b21c96050874f0e4a49863ca8284a4bf01f413886e7043a088c8f7525d84b20a1292dc8550ef5496606180bf1ac9470e2fa91c29c7708c41138e3aa47b005401e803f239e37366d28dcd02d637ea31dc6e70dc6065c1648349233e0cfc05680b504e218ec06280bf248e369401e8641826e019231dd1b523ee18ec7008e190c82047407291c982ca3752320d1b51c02047c09b812d027635dc6ea8641247a37b63b6876b90aa1cfa31dd1b50ed637ec6f6811f026e04b46b4863b1b92472491e4deda36a1b9408e801500460394032840f1b9235a470681210c26273a3b5c6e70dca1dac08e802301ca103c92c81651bda37a292cc6e70dca38b46f6c6131576054457b476b823e04dc096813b0c761c9439d876b0c8235b491e8dcc8c831b9437181a302ca15cc6f685710aea37c231dc05504b21b8c3a787770142488431d8641162d495e3728d8d2292362a91ec055247949569038197236a0b241a48dff1c2e495c08e812d24a9495e8da8dff1c2e039492ac1651ba5494e73391491cc94946156917505dd493e43c87b29de717442ee8ef2a49b02cc19f524b8dca)) (q (ReplayFast.packedGroup 6 0x45248e4c70d25cd469e7198ed5234e0ba41118155001608322a5c6e50dc639e470c91c91d123a34386854b03424a7452447598eb202826f8c18b1be14be629382e90db21b8c373861309f613f41fe8c7f0422084c2008d5f0e124c2a975d2c71d024ba490e52e3a5c6097412f8ec525d23b52971d2c71cf23a0497492e29be306646f8521da4ca108c7464de7a5c648726e6ce2b02ca059c6f38dbf0486373497c8e449be305a497f92111be24b7e372865925ba3bbc97592fa9be305a4963921125be065c98a825d05d249d48fb817b00a61b9405087510eaa219c42287850f864c4498b8eef1e1e38bc8a4816502ce3bec6f88dc30c2637341118210a62f4c5412e82e909f64684386831aa3431b948d053158dca3b14767914909f63b1a96fd26509f63a22908d27502d24b1c8fb817b00a64c4498a92111c2a380498b825f0141487673c825f1da9484690e9315262249d40b492c723ee05ec029819725c239e476a825f01421d4443387df25be484476352dfa4ea05a496391f7262a05ec029921d26223b5473c825f014202cc05880ab0dca103c96f836f1d814c7e386854ea6331c3418e5317a62a4c440b49275016602c405586e5263a103c96f836f1c1147268e48e18a5f306d497c52f181ca043290ed27502d24b1c8fb931502f6014c98892e301421d54422880f243a4c7498f8e8d1d064c5c70c92f102d24b1c0b28dd5008a4c6298fd311243a4c74174927502d24b1c8fb931502f6014c97180a10eaa21143e183b101621a2434085f3263d4c8602980a10eaa21143e1875310aa1f541e78361076a172498fc203056a0c6298ec169258e49d498dc6cd24363852202c61308094c6605280ab011d4bc60b492c71c3249d49788e00a62f05ec0c78e7d1d114b8e12e92e2a43b02cc055921ca5bf1d4c42a87d506be009402983cf25be0ed298ad311076249d4213842523f23854787921f031e4c4e6e381671c654c4632c92fe9d730d1c75c530b837606e43168738a5d31b8c97443fd84ba0ba4006800f02aa0ff4109530587aa48ae029922aa5ff05a490386f503160d6297ec22504fd4a9e1af836f254e0eca97dd1491df508a61148738a3f347e477b841f1dfd4b860cc8ecea5b71d3c050473f8e7e21543b8c799050907d697682571cf105a693a817b00a606640c5877103ea37fc70b8e6d246a01cc06080a10e9e21943ca8169050a395a0b4c65902d107d605881690316066405580530dce07d471780c10cb23a9497f81b1036e088474441f58ee202cc05886e302d219542e4818b24ea05ec05580530dca1b9c0fa8dfb0182483c9448221004a06c420791b900ee3832944d1f71c0206dc8dc520f8dca1084212920e83eb1dc405980b10dc605a432a85c9031605ec02986e500e607d4944928d2372108421292daa51b030c32c8e1ca51302c405586e7036206dc97e41f580e64a243b880b301621b8c0b486550b9205ec05580530dca1a2434086e7018217e41d89149251a06c40058003036e0884932842109f602843a787510ea61d54432886710aa211439d875b0ef6203c02d815503ea0c540d0854aa51b46e40f984210eee219432c8795050a3a72944c771016602c437181690caa17240c58197033205ec029928d1c4a4a247678073018246e495ec6e50842109476391a3a2923b123b8c0b10316065c3b8826104aa096c9468e251cf24c4474947718162062c0cb92751bfe385c72f825d04ae394c72b92cd257905a60cb816903b7076c13182651cbd076e73882611da905a6982818b032e066493a817b016202ac02986e702d239c470a8e331daa3c3c8d1807301421d3c432873b0ee24b847468221043a06c40df82231ca200bc8dc805f03b6180478852e1a4ea3854039817b00a6468c050875110ce1e1405282e9036e083411191a682d34c140cb819924ea1b940b48e6d1d9e384497d8e8905d24b842118427241b483477d52e1a5f63a240db92751c2201cc0bd80b30156014c37280a10ea21d4c43388550f0a1f5410986131df645242078eef06be0dbc2ee92e11dc14bee93a8e1100e605ec05980b10156014c37286e7044200940d881bf081e392c77d802f084646e405085c90bba1d3c77788651b7505a60c581970dea0d64214930524ea05ec05980ab00a61b940b486cd1bfe4bec8fb8e01243602843099149081e1d4c8838e0b06be0dbc42a8e090faa4b8297dd27502f602cc05880ab00a61b9c11092cd004a06c46d18071005602848dc874f0b9217744328e0b1b771cec97d416988524c140c5819702f6014c03980a10ea61d5442a88450faa203c0b48dbb2616389473e8e2ca61710a4982817b00a601cc050875310aa1f540b48dbb0eaa2114407819701624c4c386930b09f63a0c96681671b814c4e0588e7926234b34987c1671b714c2e0bd854e9cfb1c3427d854e9c531b943718e791d061c3427d8d2e9b7702cc05880ab00a61b9437383f1081e00941af836f044239f4729930b24c905a6214930502f6014c03980a10eaa21143e1875310aa1f543a888670fbe1e140c58197016602ac37281692292103c1af836f243e38a495e8dbb261b059c6df4dbb80a617741da83cf02ce36ea714c0531c2e38ac714930b8bba4b820b4c073085205ec37286d90dc61b9c981930b1cbe4a246ad8ec709f6184c635820f1a66) (q (ReplayFast.packedGroup 6 0x392e9738e8284533b5411444f98bba46e2119c07f250908a611484f91e1e05a434486810dce3bec11980b90182030c05d8e2f1d4a370c1a580791d9e151c744861305d2392c13480b7085a3bbc2f98f0d0b9e31ea725cf0f1cda392c2e88f0c9c971a2434086e70bea31ea6afce6d1e1e1a2434086e71dde17f43abc5dd18f5151e13392cc846708a427c8f0f1df6108c1198ecf0bb63a2430985471cda3ae49034547845213e4787807302961b8c3738eb91d4a2c5c93185471575176e039816900a61b8c373807d255609c48e08e6d04420cfc111826303620ad40f8877f0eee204443287570f2a028413f817d1d4a0d2c7174233845213e4787842300e6014c0c1826501421d44433875b0f0a1f7c11992c725f23a22119c22909f23c3c21180730306014c13280a10ea2219c3c28e6d04663a2430982e9036e084a119c4f91cda08a4787842300e6060c0298265014213dc27e930904663a922ebc5dd077508ce03e826501421d4c42a877b1abe1b6437391ab0446087c0d881bf237207c472585db0bae0adc1198738a61301f43a888670e4e1d3c432874709f201cc02986e704ce4b3410e82211b86088c0d8802b07eb18441fa814ea60b09a46f452858856102a737ce650b9e39ba6f4c07f1bd113e627c8ed58856492a6f4c42b1b77036405b4a179d7a3b523e1d22f1ced1846015808889f313ec11492dd030a01cc77f8dbb09f23b1c13a826b26464c9a27cc4fb250a3a0c6dd825104523bfc96e818500e6014c174870d09f209a474e80c301421d5442287c3063513e611484fb1dfe1c349428e8305d236ec12892dd030a01cc0b480530dc61b9c733927b036e13d405080c11c5a13e415a8eb50266285c08e84a501ca3be40928de889f3014c18e87c110aa1dec0f844f589f6399c371870d0dce0ba463f86110c1a357427a84f9030a1b643aa88450f864c2418e528584524b7403981851b76094402984fb04ce3a7406180ad2556399c77f82711d8e1c3494285d11df94a1605087571022211c3234dbb845213ec77f84f509f24b740c2807302d2014c37186e71b763a0c12f9285263a3b1c19f932301421d443a9875510ce215442287850ef61f0c16a9304a647030406193231c594c7674186e30dce0ba43868947016e036498e5285845213ec77f8dbb1d06097c96e818500e6014c94280a10182030c7168e9d06963b1c174870d085a3ba437186e724023bf42e78c7ca50b08a427d8eff1b763a0c12f81690dc61b9c3a988550ef64c54763833f056a4a1416a8e66a62b1d5c40888471dfe097c96e870d085a3ba477f86470b9e3bf293dceff0d121a0437186e7262936ee11484fb1dfe4b740c28073265249ec6dd5329818602ec74e92cd1b814c9e73392631d394c562fe923918f94c1612f81690dc61b9c73393051d8e0cfc15a9284a60b399c0db825f1aba061403986d905d21c341068213063a189c30893089b77014c373807d255608847338025036206fc1318e47014200bc3a791b910ca17246dd9238a50b014c8d7527b815e08a427d8eff25ba0614039816900a61b9c95582211cce00840d881bf04c6391c050802f0e9e1d4c43288550e761dec02d81f1227f047c770c2b5023908a6114879d886e492a114c22902a201cc0298efb0f3a0944136827704f209cc7528e6d1d9e3a2406181b7030644fc7778ee107f64a12770c053014246e43a785c910ca446439d8ee124f63c3289fc41f23721754786479d886208a477d815100e605a437386591d4a4c0c7868e890f3a05f471780d7115a02da3cec25301861b8c32a85c900a61e0c77792e91cda06dc91091b90ef60fec42a878704251e0e061841f2609174e89f91ae829f053c008422980e606143ce825104da09dc13c8229262a3a4c72f93251da508a63ce80b5015a13d427c84fb030a054403986e5081608a22e5c0c3017636ca114c27304ee09b412880530db235747418e9d1cce030c0db864d1dfa4c9477491191db200c41ed805f0e7621943bb8783244207c410685d30b960adc1145325818610942ea93049b9b3734050479d89f60614039816900a61b8c21886550cb21724981924b1d063a740618253050a1e643ce885510221dec3ab92210142399c21292e91dd14c8e1a58e9c91ab05a4218865926064c7405b8e9d0dea1bc437380791b82092c11388d4a63b0c3c37a931781ae0d62981c6f50de21b9c03e821d044202dc0df9302a62300341d9530b88621a2434086e30dce09e419f865505aa17e2981c0cd049d4bfe373807d04e6088401286e5086e103a908c25724214b9e21886890d021b8c03e92ab25c709cc96fc5f90ca937363a9876b00bd05a693a8dcd018602ec0b48e031b46487c32c931ca51b4ba432c8e9a82d3062c0b452118cb239d20b4cdcd0186030470e8169068e38820b4cdcd018202ec6d2921f02d24b1c70c92111c664c0c0cc8e2ea4233734060928c9b9b05a493a80b301621b949088dcd1c164524974931c9b9b062c6e6529d85d205526e6c1991b9937c692591f89b9b05a49638dcd262202c4059921125c63af412f92ff068e39da6e6d31102d24bfc90892df1be249d496391f702f6014c05081970eaa2114407875110ce1e143ad91f702f60294055854b234e3734712816502ce37846dc8045011d373637286e30dce0ba46e68c6f18d6) (ReplayFast.packedGroup 6 0x9641e9817d024e02843a7875310ca215439d87d500ba00141d94ef9876208a43718169029e01cc13b86551df2172492a879d240a4c2c74992ed1da61e0c7634e17829a0ec40dd814f045201cc02986e50d121a0437186e7239a285c2fe84270e4e38743ea88550ea602840be8153222a385c2ee8ab8a4231b943719210a39b06ec1d892df2432107c11486e50dc6053c8e682791d8e487c88a8db902ce38928e6c3b123994b7e34486810dc6094496f5219876208a437286e302d206ec2b8814f0d121a0490c83d31d9609e496f4ecb8b063b2a90cc3b1037601cc0299219255702843a7875310ca215439d87d50766001402f5219829e08a437286e302fa473413c9211a22a38928e6c6890d021b8c96f414d876208a437181690376053c03980530dce0534982826924aa196450b91f91df2097c90280a1239a47ac76352058dc61b9c0be91eb1c4947361b2826902d2014c3a988550faa0eec2e481ff003a442606c8edc9df34b1c37186e723d639e20a6c14f076206ec6a98a17084e01cc0b48ef900a608a439387d510aa1d4c0a680a08e4f109c1d886e50dc605a42b880530e4e0d7c1b28f0924720d9c1dc4f098dca3c1603f840e9df3094412f82631ca601f46dd4727884e1b9437181690ae2014c1d983bb07a617743934e1d84b2098c72b414f84521b94371814f0182387488a84af1c553876114814f018202ec6d28079018637b46ae82e9017205a40dd8edd243e387276ec269016d369637286e3222a369270ec3b10dca1a2434086e30dce354c2fe91151c5a38cc70b86130ead37b637286e3222a38726aec6e50dc6445470c85471b49355e74685471b8d354e34486810dc647320dcc75b0f0a1f7c0dc414f8452053c205c07f0dca102a108c3d3079e3b720a7c229042220d40a7870891ab09dc974414f829e084417486e707e60fec62a48358dca1b8c0b4841d0ae215cc0c18053083e0d9c88a85831c5a3be409380630bbf37b40d14211829e09740c1822900e6014c050875110ce1d6c3c287df0422177c0dc8709895e3ba22efc2110dca08a4371830f0dea177c306d11506b1177e32c92ee8423053c12e80730306014c050875310aa1f543a888670fbe1e143ad82e9045214f40b486e50db21b8c2ef81b91aba06ec2b8836704220eca1b3c3d30b063be2108c78500e6003c1b382130a4e183488441bb885e08a20dcc2e904ba060c03986d90dc61b9c27e84f707fa184c20082131282084463f862d036a06ec0dc82230e12021c39c8d531aae011c04945df829e0ba42ef88351dfe09dc46a4835829e0974039818300a602843a988550faa1d4443387850eb608a40b486e50dc60ff490280b504ee3c242b845df829e0974039818300a602843a988550ef61d44433878505d208a429e86d90dc61b9c7828e67036e084c10692210c4e166430b85df106a21b443d870f157d3c160a7825d00e6060c02980a10ea621543ea875110ce1e143ad822902d21b9437183fd085e15c41d983d507a6160c7825205829e0974039818300a602843a988550faa1d4443387850eb608a41fe8e6aa39b09b496f4f098766160c743c3d31e1139ae0b480530dca1b8c217857107660eec1e985c90caa160c784414f84521b940a78e6380fe102e21a840a9c6f1b94371921f222a36a69028dae829f08a475c92ab242209940c1822900e6014c050875310aa1f540a792c71d064bcc140d2c706ca10bc0b480530dca1b8c2b883b307a63a1a0a7d21104ca060c1149219029e36a4114818300e60a042578e648503099402980a1095e0a026e9d1cd043d0a0603e875310aa1dec3a788650f2a1cec132816900a61b9c74d82810446087c01081b1037e07c472282b525ee047c08e428184ca0a026d4c26500e6060c02980a10ea621543bd87d5076236a4733923903e6003c1dd4da980e6014c050875310aa1f540b486e50dc60d941fa85d7016a15c41d983d30e4f160c73545d780fa1d4443387270e9e219439d807300a61b9c1108017004206c40df8e37005e004402d805f01ba047c1e983cf1ba639ac8cb8e6287eb0d9402980a10ea621543ea85d6829f01f40398053014208a40b486e704ce4b142a3821d0442088c0d8814f0e8e0fd47744747887236ea1fac75110ce1c9c3a788650e8e01cc0298e451b7e00bc1fa414f80e6014c050875110ce1c9c6d4802f09f2399c1b2814e89f3014c27c4da98ea2219c393807300a6391c6d483650056053a90cc26500e6060c02980a10ea621543ea8e831ca64864979c4af1d0148660299218a42308a475c8eff24224aae25791f8a4233a3403e92ab061e076c0c1807300a602843a988550faa4844977c4af1ded48460b486e50dc60d9490883d31e12498e21785830ae1484602983b29dc31d4c42a877b0e9e219439d8e8d00fa4aac738830f03b605a402986e725de099c0d992f7044207c408f80211dc13ae60c1807300a610f493192c704ee4ba474092f31d721f5442a875324220282931c659259a498c25792f39c964b9c7404e4b8762107c72552cd84ae098472b5263887a060c03980530dc602843a988550faa1dec75c84af1d02498c13992f2a50b09cc981526380a61b9c7328e8100fa09cc11081b103e53ae637286e302d210f42b880531d720d941dd83b30b920f4c32a82731d0f160c7434eb98762)))) (q (q (ReplayFast.packedGroup 6 0x1f543a888670eb6081c0a692c925d11c2e039863d80a61c9230ace9306ce3aaa0f6c1db1c3a07b2114c0b5015e1b9c110821d0362088c8f1416d80be1cec43287d1076503860a681690dca1b8c13e816d258e09a4070841d0c2a4bac9468229142e036405b89970c7a2642114d2dd029a05a437286e71be20ba411489390e8d185613483b11bd219648fc40e182da09a40b480e1030648141a5925506d103860b6826902d21b8c37391eb01c205b413492c704fa05340b48403251a2de471086150e152de650b80d91bd238ac05b46158dca1b9c30a470b8dca1b8c7468e790e1a03644cb80b6880710bc21880e30502100c1b38df0880710b476243678dca1b8c37382e90e1a31ba140c431085a3bda071c42d1d0103860b6826902d21b8c37391eb02da09a4963814d00e605a402986e50dc6038432c8de701421d443a9886710aa1f7c3ea80e3080636fc6ad8571260a0a041b38365131a39aa201c07300a605b4963826901c219646f380a1029a05a437286e70806185617489391b7503860b692c700e6014c07084311bce02843a888670fbe10c40b692c7085e356a070c16d04d24b1c0a6807302d2014c2188de701421d4443387df01c2038e73c8a171bd2263476340e180e6014c050875110ce1f7c3c2875b02da09a40a686e50db21b8c373840305d231ac637932102aa1c343858ee5001a002c07180e11ac2446c10693150c4e18545bc83fe9c570ff47634e2184d24b1c0a681690dca1b9c6f892ef260a4bcc1748c6b1272184c3a38ee89be31b943738eef1d123c3c8a482e9260e3bea6dfc75310aa1f543a888670fbe1d6c0b692c7029a01cc0b480531ab64c141d98281001a4a726adc14d00e63c3c7448ed51df626361b2840485031d4c42a87d5258e0a0474144038eaa2114407814d263e3b821b4c183030a3b3a0b6c16902da0da432c826b1d7a4b742118de923f212bc77d436982da09ac0b4814d0dca0da420180d91bd2196405b8e671d7a01f44c886131ca5100e0b6814d06d2196475e826b02d20d1c37284031d66452406c8eb5016e01f44c886131ced100e1b4816d04d605a40a686e50d121a041d88d531d7a17f42ee898d1b750da60b6834b080610bc1b4440382da0d1c201842d1d65176e2ed8e888e0f0d1c1a58e20880710c40b68ebd068e39740b486e302da09ac373833f056a01cc02982630bba0dae90180a086d306140be8e2e83ef096c8d7416d829a05a4372816d01b207dc20e86592502090c8d141f782da03640a6816903ee3b3c21786590486385a0fbc16d01b2356c72f814d00e605a402986e50db21b8c373818503ee19640ed8a1701421d4443387850fbe090c76291491d8e0ff405b82671cf206dc309840518d634cc107840306d20dac17587070c5a2de6299873887fb1b9403e93011321090e50b8e5f0dca1a2434086e7076217742fe898d1a5a31a405b82671cf20a241048b7883ef05b472f807300a610ac21684311d8e3b140ed8a1706ca1774050875310aa1f541da83d51da505b60a6816902da07dc32c84af045310746f841f7883a1b9432c92dd1e1e109c21192fb25bd05b60b6842f030601cc02981690cb2076c050875310aa1f540fb87270e9e219439d86e50dc615c488a8583095e38ac776812725ee059c72282431b7d07de37286e302d215c402992ef0b063a1c114416d829a05a437286e30dce07dc32c816d1cda39c438680d918de265c05b82e925a105b60c1807300a607dc32c81db01421d54422880f029a1b9437186e702da0ec48a483fd1d960ba463591c918dd3b2e0b485d90306053498f43fd830601cc02980a10ea2219c3ef87850eb6053437286e71dc2468406c82e9036e0ff41ff8939041a021c11180911b8d05b60ed814d02d21b9434486810dc61b9c2fe92df02da17746348d2f05d21c342ecd2191d1105b63a888670f0a1d6c0c1814d00e61b9436c86e30dce3c3c6b08ee101b20ba40db8c6b18de05541068c690e16469c06e80e301c2088c31385d90e7237e40b691c31b8d07de21881db03ee10b46d541f7830601cc02980a10eaa2114407814d0d121a041d885fd1d96060c039805301421d4c42a877b016a02bc0a686e50dc61b9c98685dd18d234bc17483150e1a3a2491181f6a61b060c039805301421d4443387df0f0a1d6c0a686e50db21b8c3738f0f1ac23b84215931505d24c2e1fe8c6b18de05541ff860f0c2a1c2c29980e301c21ce2984c8670fbd4be603e8267016d4ba69888154a5bf1b9437186e71dde3bdc3868c6f05d23a0490cc267243148be02980a10e9e219439d805f000646e290cc6e700fa08748e6c291016d3b2e736931f1ce136ae0a686e50dc63bbc77b8da58e1a2bea31dce530a8e36aa114c3b107660ee41af83651e1248e477f414f9b72151c73c414d82d208a40a7814d0172030406180bb242237b46d2826b00f206ee21780b6829b08a40b486f50dc61b9c0a681bb1d9609d419f82c724aa0d720a6c14d0dca08a437191cd1d9606ec88a84af1cca38ac74d817d0c763aca0ddcecb029a08a40b481bb24aa09ac06c80b7095e01e49868e2aa39b08a40a78a170cb23b2c77cca170dc609e437286f5222a48bc1ae4ecb829a08a40a78e17895e3b120a6c2290dca1b8c0b481bb0ae2053c0398053029a385c77c8a17240e109c7498ecb2422) (q (ReplayFast.packedGroup 6 0x7ca140c00b2635038e00586cd02d202d427c92c70db2038c14046d9816a1964963863b0dca1b9c057816902c600840ff86890d020ec42f9463b80161b340b48e151bd2486a27cc00b085e02d405786cd02d21b9437384f9050218ec0b180210442038e07186131bd210b4774463b885a382a27cc0b502d237a4005800d0cb2076c0b491b5083a02d4057800b0d9a1b9c70a8dff1c1a486c03b85470442368c0d880bb09f1185674685dd1ca5176e1308e528bb3175470945cb91aa46d470541eda3a61cea0a6c00b02d21b943738e071cf201ec90b8162801b061c93a8e10801705a4372814d001602e4061800d03da172c03c921f2646175c75e87271b763a6a2ebc27924a507b6006800b01821c1a070c6e70e110036070814d001602ec00686e503da36e450b921f1ab23b1a205ce5f142e1b9434486810bfa3b142ee8d2c83db1b9c372814d0eb603860a6800b0186003406086e50dc603846f68e931d56369475240e1829a002c05d800d01821b943718d571aba053c07092c71b4a3a22070c00b017618ec0608d5d001a355c0b4814d0dca1b8c0708da50bb103860a6800d0dca1a2434086e3085a17f46d585dd1a5e038438683d51e19038637284411949003600580c3029a05a437286e708621964006875b1d25002e0a6816901c2002c20e809f081607b475e92070c2a109c5bc85db243907b6205800b083a03840a681690dea1b9437186e70c6e09e419f82b503da1e7436c830f013e3be42eb80dd246a39b22ebce9d08423a920f6c637061e05a40f6879d1d06108477c8e888817002c20585d7257a385c767475b85d22aca2ebc5d705d21b9c0a687098dca2aca205c7090bae002c20f842508163b3c7639211243e4c3a205c00b084a107c070814d05d21d6c20588348eb7081c37a86e50de21b9c77d921f0496370c394c227167d1c26070800b0dea1b9437187091b7e10843068ea48e13002c070841f084a3a742058ea48baf002c07086f50dca1b8c2eb92dd0e12109c211860d0e171b9490647098dea1b94371860d1e1d185690a8eaa8baf002c070816903da39e42eb926507e2108475c8e888baf10947258e371d1107b620e9284801b4a1473a400b81c2053430a800b001a3af490381ed0bae176e02980590dca1a2434086e30dce2acc57d8af70c720824309926f15e9175e070800b001a481c0f68ebd0c2a05340b486e50d121a0437185d716f2394c57d8af70c722bd42fe83b10e5249922ebc00b01c2003490381ed1d7a01cc029842f0bae02840c285da8baf05a4371800b0dce02d419f82b50c2a10b4070800d240e07b43e182290bae3992114c0530451003600580e1029a05a437a86e50dc61b9c13c833f0862003436cc2c706ba22d406b80b6801b002c0708615001a094c36c8637061e01cc0298ef91cda061439246d98c2a003412981690dc6002c2e9c6e707fb09e419f82b501bb014c2e9400d82d21b8c00586e704f20cfc16a861502d20384005827908622de437186550b921e7474186890d02394c2fc92510e51002e30a80e1029a01cc02986e51bb21c2c96381f501421d44433875b0f0a1f7c36c8d5b001a002c50b8ec522923b1c1fe8613080a003c1078223044e36e406680908017100c0fa8dd900e61b9437382e918d624e40aa800b01ba08341118227044a492c6fc83670c261c246f8400d9ab61b646ec807300a61854070870b258e07d4050875110ce1f7c0a686e5001a285c4c682331d8d00366ad86d91bb201cc029861501c21c2c96381f501421d4c42a87d50ea2219c3c2875b029a1b9437186e705d231ac637893902aa003400580dd041a088c11382251bf218e41dd4df99bf2371c728804b1c41356e36c8dd900e6014c30a80e10e164b1c0fa80a10eaa21144078e791ab63a340a692f3263e37c26adc70b258e39e436c8e8d1bb201cc029861501c207d40508755108a203c3a888670fbe053437a86e50dc60d6488a931f1ab53886066808c8baf02d421585d706ca399a385c6d91bb201cc02981db01421d3c4328795050a185236ccdd901c21b6421880e102d21c2c9428e788e17376430a82570e1537660c1817d24220da236cd2ed0e161856070814d02d21b9430a86d91d561c9c74d8dbf1b7710b45bc8e751ab3184c57b4b7984e24c0a393d2071cae3aac37286890d020ec42ee85fd15e91b6630a830f01c201cc0b480530dc61b9c31b843104f24c0c19f86551cea0ad42e486d9251a395c77c825b1d4a06141b546d982d209e421886e30caa1b9c19f86890d020ec42fc82c71d1d1856070807300a63a4c0c186d91d5609940508755108a203c30a8e9b1d263aac0c1814d095e4c7c752461581c23a4c0c1807300a61b64755826501421d4c42a87d50ea2219c3ef814d02d21b943718727258e39d45bc861507a6356c9318ea08e4f3aac6dd842f0e4d1b660708e93030610c436c92c704ee4a3473a8b7907aa3aa236cc0e108623a4c0c18d59029a01cc0b480530dca1b6437186e7259a02843a888670eb61e143ef8dd91d3636fc94284af1cea4b249858ea49bb303847498183029a01cc1d892e71cea4b245bc815507a60f3c06d80dd1d423a5c6ec812f1c3b01348cb4dbf8dca484a6ddc3b10d021a242fe86e50dc63a4c72b8eab1d4a358638685dd1a5d2de6039805301c24bb4050875310aa) (ReplayFast.packedGroup 6 0x7d2201c0d102da0b6408e812b026237221fec0d9037507d632c86e701c601f41338221048603440fa42438d021a242fe800b0dca1b8c6ba8d9b1b1644746b08d9483eb008434686810d1605b416c811d03b704e425a416d802e19020a9d2330111038e34486810dce038c0b6931b03060da47638e5f1cf2285c25786130bfa3b1420585dd02a631ea0b6c1db1c0e05b400641db86d205b6257816c82d3002c6c183e500d200fc01e8dc881c705a432c931b0502076c0b4865926360ff4121828101c6100c71283e503ea4c3a201c4af07624c6c8fb8403080e399c716870b00aa4b741b384f507ca02840fa80bd1b81101e17484af0dca1b9c2118613127a31ac27d81b91c5e219c3a880a1017a370c1f281f4880738cc1f281f502ce371a0edc1310d1a1a040ed42438d021a242fe828101a21b9c2038ec71cbe3b1450b82430bba184c20144078d021a242fe86e705d2101c7338ee91dfe177449d9162880f0ba434086890bfa1b9c203861318f63bcc73744078d021a242fe86e50dce39c477b8f110baa31a463d83f918a50fd617486e30dce0fd43098c7f0e1a357a1fac6810d1217f477b8f0f09f60fd21fec1690cb210bc1fe440382a231ea1fec42d07fa3b1c77d8eff05d21c3493d43fd87fa3b3c78782e90c26357a1fec6810d1217f427d840307ea102c3098a1687eb1b9437382e906ce31a473885d51e210a0600586e50d121a043738d751b0636346cd82e90c2631ac88e84af0bfa1d5c6c541db86a60b6408e8015239d05a637286e30cb205a488a800b1aee04c40688e011d12499c11441639d063a342118e5300aa1d4c3aa8855108a1f54407816303b63a220b1ce831d1a108c0b18e0084533a3434486811d0217f430a8e2882d33a0c32c8e8d0846394c02a800b1aee034470080e323ee38640b480a1017a36bc047c079007a023a108c12b00c907d601e912082d33a342118e5300aa1d4c42a87d502d2076e2578e8106ca18541dd41698eaa21144078e8d08463a2427d854a82c739f473c414d807a49aa071c0e304ba096c72f40e38bb639e2005c6d901c6084436c81db00fe05340b180950136038c00581690dca1b8c3738dff1c0607d47008271067e088415a80250452103a0fac14d0016380c6ff86e503b645241f880e30d9a1a2434081f51d7a17f488391df14ee487c8ed41f582c6025404d80e302d21b8c2e941db8db205340b180950136038c005816900a61b8c3738dff1c06076c03e91c104e20884111833f036247620edc00b02c6025404d80e302d21b8c373828107fa38020b6c43d1aa5058e0b491b502d2038c0b681f50db2058c0a686e52292038c00580530d121a046ff8e0b1c0609540ed8ebd0bfa109c2ee9289117e497a0b1c169236a038c0b1821182d207d637186e704ea0cfc163800b1c09058e0b1816d8db2030c06080e300164ab46fd416382d2058c8da80e3001637fc12a928682c71b640a680e3061e002c7018e0d1bfe058c21084231df238420b1c00b1c1a01dc071816900a61b8c37380a124be1d4c1408e0110aa09e43bd91c5067d0536071800b068e4a4a071c00b01c61b6470340e381c6002c0b486e50dc6058c0b692c7029a1e740fa817f001a10d42b892750b0e37ea0fac6e52292002c1fa800b00a649d470191f71c2a030c21380a10ea621543ea842b254e3c220b6c6e502c64524005805303ea025404e800d086a3c241af836f24ea128c7048e0b042200c40b641f58dca058c8a4800b03ea0fd693a8e0a83eb038c0b19275259a076c1f8800b00a638547018dff220e109c061842b1e120dbc70483cf245e1cbc00381f283b71b948a4800b02d2014c21b92ff1e12008c1b7918b1c12380c7058dff1c0200c41e780c300be1cec43287770bb248820b1c16307ea058c0ed80e303ea1b640058e150502380c7068e0b1bfe01dc2118407095e0032203c0c300a602843a787530eaa219442a88450e761e543bd880f018601f400586e7095e384438684070042374a203c07d0016014c20392f700b637f40148031037e009c1b68e08880f002c0b484af1c22014c08f811d056a12940f8854d1c1e000c263805e83eb058c0fa83f5a58e1b6414041f581c6058c0ed86d9076247e400586e50dc638547068dff03ea01dc0058e0301860fd20b1c00b02d210c40b185cb02c6038c0b491b5259a002c7068e0b095e002c03b8e0301860034708920f0c79058e0b491b50862038c00586e50dc6380c706825700ee058c13b86550b92384c3c181f582fe003488a8dfa82c70d9420f80e30016380c06181690dea1b9437181630ae207d4707858506b107d637286e30016014c1e983b30fa2219439d911500c6049c6fd4163801637fc03b8257001a38449928e12829b4bb40fa8e7481c7002c36681690dca1b9c32c80e31c0e285c03d81630046053430984071d8d0536071814d04ce39e2071c65902d2038c9638269236a18ea071c0e3001605a437286e709f21c1c03f9149081e382c01181628e0f19640718169236a05a490c828089f319640ed80e3001605a402986e50dce13e41f8807f081e0094011835f231638546ff9107084e0eec3ec88110efe4ad400580532442380227cc1690cb2076c8da84f88db305a48da44f9876247e400580531c2a37fc70682810bba0d9496283bb1bfa1f640d988110efe))) (q (ReplayFast.packedGroup 6 0x38e050800d258e196498d40a181c63ab407180a10016360c067814300ca00fc01e92bf1bc1038e05080e3019e00340b486f506aa076e0a18065002a054e0c582cb0239038e07182e902d2028400692c702a6003437a8355041a005c0ed415380161b943718d9b222a054a0edd2c703b6032403c86f50de208340de82470119083613b82cb03f9076e0058d7b0dea1b9437186f1049644542a540e3814200349638e77001635dc067814301c601920b4c00d014205a406a8269239e005c00981ff240206e60c580b682db00941d6416980160d4c6bf40e3807e00f46ea816b1b5d028637a8359001a4b1c00586790d121a043788269014219640718d831d8e39e450b861302d23b142f98ed303fe173c00b81bd222e390c2e08ec10b563512071c6590142003413492c7001619e434486810de21b9c0718d8d1d063bfc17481691dd217cc77e81ff0b9e005c0de91171c8e170476c85ab18e9038e32c80a1001a09a4344868101c605a42f981ff003a06641fe4169885e03441f2806900261d1c2ae844c81c74b1c6f38269001619e437286890de21b9c6cd8d770846184c1748c6b0372219c42180e31b16190c6cc85c903fe44640de8d870b7e35c42d58c7681c7108c00586430b9e3662050c00d258e47dc00586e50d021a2c1b480e31b063b1c73c8e251d9e034421084fb0cb2285c6f38613131e05a4762898d0fbe219c3a880a1017a36e401e81db00c9053e0508755108a203c2a440e3801a002c0718d8d1d6a05b416592a281c7003432c824301a209a496386f50d121a041ab80e304520ec42f981ff0406005c16d806481c7034413486890d0200f48de806905b60f942f9820281c3461c109400d829e49540a780e11c1a01dc0718e071bfe4b34703800d1c060154708920f001635a437a835507ea37f420185471b45058e03e910481c3038c37286e301c23b1c10691151d9e13ec0b18eac8503010c88741638016360c1fa81631d26390c37a86e50de239e4123822514e1083607080e31d8e3a4c7128e5f0502083420f8e16881709cc32a420d82fa01cc1064367808201a2140ce2502fa01cc76784211d260836062805504aa1c92070c6e50dc6053c88a80e083eb13f427b873882c7033c03e86e702860fd40fa806482a7002c6bb911d06ce3652070c14f01c2038c966818300e6002c37a835502a636347338e9d1df60fd402a92dd1c8e100c2a38dc082a7038c37a8355029e038400586e50dc6054c10682811aea39b427d870d132a151c0b14281841a01540b18547001644746ca870d0dca1b8c57d41638846058c03e92cd030601cc37a86f10dce13e4053828102860fd4127821f002e0192201c231017e46aa140c00b223a365492c80a10eaa2114407931e841b058c966818300e6002c6cd8f0f02860fd496e820d029a371a106ce51017e08c42a2416380fa002c3738d7b019e050c1fa816303eb005c01e92b7043d058e00580651af5054e07186f506aa053c0058153041a058c6ba8e530816100a0b1c0e301c2053c0a985cb029e108c0b180c900f20384071827b016e07d4205828083eb10b40fa416380aa038c0a7815301c24b340c18073080636bc05f81630141172e00586f50dca1bc43738d9b1d1a4b5478783f509f6091c7288225167d054e0a98e748a8b47b473844f980fa1bd437886e723ae0872070c20d0de21bd407180e100fa09cc373821d044206fc127814f0192494a070c0e1041b062c0a740e181c64b340c18073001603846c68e671d0601540db82e92516083401e91251d6908367418e9d0dea1b9437186f10dce092c6e08227017e2cfc1068b450f0a219c3a880a10a8a445477d40e181c61b94371814f222a13e40a9840308161b9437191150016447417480e088070ba407192cd030601cc37a86e50de21b9c125854b0806089c05f8b3f11a62d0427d83fb1cda02840db92d68a97002c37286e7223a1ca46b2415385d2035c37286e3222a002c37a86f10dce35ec75284fb02a624e41fa82471c7e2cfc11591f31b6513e637286e3222a4b340c1800b1aee39d47298e8900aa108427d815309f2151e01e912489f3002c6bb81430dca1b8c88a8e8901ae01cc6d780bf01421d54422880f035e15cc2a444f58eaa0282207c13724d5102e01e8153028649aa201c6f50de2092c37286e71b66370c27d8b3f1c76054c1fac0412249054e37a8354829f4a2c071c6e701c602ac058817b029e381c7068dff00ee01541308659263638549628547043a08842118dfd1b46088c00b803307ea054c05e818b1bf50fd60058d690822445c704414f87ea038c0a780a5031605a21fac3f5029e002c6c68eb5026e49a21fac659029e0ec407180b101561b9c0c5819904860f941fa8017007a088411443f5814a01a2114cda9045237c41b39312845313ec11442438016366c88e8d951ada0d9c6bb854702ce3592114cdc302ce38ba0a7c0e304523b1c0598d53142e062c9708e2509f6102c3098167029d08a607182290166354c77f92390d021a242fe86e50dc6066477d870d24f60544697422981c602cc6a980b101561bd4373818b0332090c1fa81f5044205b41ab41f584523a22071c1f50d02002c6c180e30dce01f413382210042151c346840283eb038c03e826703ea101e06c842d016d05b6068816c83eb038c03e826707fa) (q (ReplayFast.packedGroup 6 0x49fa3b2c7e70ec9380602a87d9245246fc916800703e537fe03b8423103537f603c80c9016d37ee00a81e29bf301248f3431d85d20c726f8c04b03d137b61da8de983da017a0ddc18f01ae06ea6f3c6a103d10ec601880c307b6017a18cc7b307620c626f0c0bf082200d40444dd98a6a057c00a91e69bab158c6e9c4650a2937260c880ed02b9143e28787549b8f1af438d4dc388ca14d42a885149b83047425181489b7f039c6ddc18902b903d60ae91b101ea14526dcc3ed00d9195e32b87029b67070c41945eb8bca17ac34a43798b4a1a521bbc37906ee1a52070c07504ba0ba40704dafa3ca07ca6d5c373074d36a61a887029b4b10b41e34da388ba124a6cdc82d100a13fa6ccc64f0e3136568a981e89b231e8c1584d8d832e02da6c5c02b00b5361e1a687029b071af42ad871c9aff012c4284d7b833204726bbc16f1f1135d609b9271002a01926b8c137042135b632d87029ad3097c9164d65816a11326b0c4f302a9357e19180b69abb09ac0cd83fc9ab7066c6964d5986c20eca6abc04f074d175e0cb85d69a8b003c1d942d785ae0b4434a4d2f84aa17443214d2d84f244a263dc4a5218d31d6876842921d131be14c82ec98d3070c0f44c53885a11325bcc0cd23cd2cfe1b683a6956700941d44a1784aa17448a081f2932b07cc3c087db076d263e0e181ea931b017c49ed1e503ed24ee398879e91ab010403248d38d7a1c6243cc197239521d613c8249887602da122c2490dfe0912439d1310b6921c640084fe87570db41d5486f808a024a436d1fd0e85083e03a8225036a083a435c0d7035d0dce1b983710d29219e35e855b0e3121963d5879e8f0f07643ba8786827b033c09e803f00c9217606b844c90ab1fa43e148538f0e496c0fb485181ca04b4082484d8d8a0b62425d2270769083e129820e8e4701548dc436b80aa0daa389c6db0e25115e22b87228f0701dc3c140dd84aa0372397c0570e5d090e02a8242909301d495d440580ee1012423c429263d211636d90f890871a7c89548418096450a308c0710c2120fe370923c90731b84912483580164472419c04b03c520c636d917c905f1b9c8a7405f80a6017a02dc05300b50186029806080bb014c02e406380a6018a30fc6dd0c3d186e36e861a8c3b1b7430e46198dba186230bc6dd0c2d140e36f850289ff1b7c27f45b38d3216ca2dac6990b6907c602a81f0811301c4044415580e605521dbc057076d0ed602b83b4880301dc20043b380ae0eca1ddc05707750ee602b83b883e701540f943ff80ee0ffa158c69d05610abe34e82ae85671a7415944818d36120223fc69b08fd11f634d847c855b1a74156421380ea084a365c6970d951c3e36d870e85db1b8417645058dbe1412280c6df0a01111e36f844685e71b8417942f18dc20bc2177c6e105dd1b3e34b86ce88f71a6c23d47118db61c422dbc6990b6d16be34c85ae8b631a642d8454b8d3e152a0a9c13302a520b642e885090572174415482190ba20823e0c86d0f811f8e43687e28f1b21b43c6476190da1d823fec8550ff91dd642a87749037219496d47dd90ca21023e4c8650fb91ef63e487bc8f531f243d447938f921e4a3b4c7c90ed1206640d88189013206c40447f790361fda3f4c81b0fd11d9e40d87669053212c41c4823909620b23f3c84b0fcd204642588228e6321e4398480f90f220ca3e3c879105118be3e3862e88b71f1c22d47ff8f8e21223f6c7c710611f3e3e387ce8fbf204442347d5902220ba3e8c845101d1f3642287fe8edf21143b747c590ce1f323b9c8670ee51bbe43a86ee8f8721cc37747c190d61bba3d8c8710ddd1e7643786ee8ceb214c33a4731909a19d2317c83f0c5d116e3f6845a80231cc4008478f84e20c9411041f780aa07da3c2c69d25051dfe37187b08ef701f48af477780fa456a3adc07d22b91d5e025914a847f01f411f409380f2024a2e0c6a10b81102603f8408881b01fc206422180fa088210cc07d0431086e03e821a843b01f410e421f80fa087a390c6e30e411c7e371871e8e371b8c38d43018dce0c0238cc6e30e311c76371871c892b1a8c24a45178dca145a28cc6e50a31146e372851a8a2b1b9428a408d80f20232048c079012116fe35085be8b8f1a842e345c38d42170a2e2c6a10b89126e351849a892f1a8c24b44938d46124a24cc6a309311b4e34f86d28dab1a7c36a43078dce0c1a181c6e706050bfe37382fe8eab01ec879415f80f6057a0aec07b02b9058603d81608a3b1b9428e422987e208a2071c07d01c51d4e00592568ea304b4967474f8d6a1b423a3c04122411ca60058d908e4f002c6c647258016361a385c00b1af51c260058d768e0f002c6ba46d9801635b2345c00b1ac919e60058d688c83002c6c1463d8016366231dc18b0266047230ac18b0252472a2edc84b0f1d176612b82848ba70c3412345cb831604c408e454b89be44aa2a2c54502ce05947b845459f3205ac7f844fd84ae031413f440f807a103a27bd20b0f09083e921820e880715c4232851a876320443e243698e020d52121c26103060ba48d7831d0ef621543e04229a4ea076c006824306960344114424381a2023a114c20d1b910846020914c841b00fc10841db81420d1c00640e38dce4ad2050c00b1afd003693a800d0142038c9458e05001635a40b4c0cf03b5) (ReplayFast.packedGroup 6 0x23e419f891b068e0d2c14d807f00f222048cb87370f5a05442a284b70f6a461c176860f234614dc4c8491b8e021bf403c807d23924b0c46848f9803602ac08e88f911fb1c04096861506ad23e600d83130c7623c603c807b1f69220635582bc8e671b848a0431380f201ec3998880862322b400d80ab023a0c44097813b062604d48de45df85360a6447843138622129c25184b7236a22b4492829b0e6e0c3c18a871d132d0c46055801b236a22b408e80ad11f239f4189892505360c44187833f0bbe25cc39bc6ab0e6d177e0d591a6862302ac00d91b5124a39f408e85df062a265c6c1898912e6242c18888fc921701e403e82e91f5a05ac7ff45df80f2177c39981ab12e6402c0b58fbe8e67400c7f5816b1f25177e03c807b20763f5c7c1897302de06ac80e43138156006c47c8e7d115a04740568313035616448d3853d067e177c0a888fd00f201ec0a88733130a0c54440d15b20391cce0a8852708a212fc280880b0f7a20e4222895e8bbf24840a888fd097e111448d4313803623e473e88ad00f201ec2ef863b062646848a94313803639f431d8fb90d560a6c0a88733062301ec00d85cb0c7602ac73e811d023e01fc03c806f061e0c54188831322fa12ec2628881130a1af438e84af1e6640d47c08fd5206600b405d805d083e46a22efc8f91cfa22b42ef91a102a223f22efc0ab003639f408e811f00f201ec8de813702a223f44858975120e12fc07f8f5d1e4e21947e8802b0176017418985de921705443558e7d121622ca733c7a922b923f603c807b11fa3f7a485c4bb1cce242a8dec151232f01e403d901b1f0205bc7ea4fb980f625d4483815101fe3f5239bc2bd22e61cdc431492d8d560a6c48ec1510e670bbc39987b69217148403c807b08a212ec23e88fda04a05bc7c548f98156006c8da88ad023a02b407b812d0c2a465c187833f234e46f48e1845d09263ee434b86e111f224a4478852702a2131414c82ef12361ef41ce86ef123a18a449648f98d2e1b8414d8865120e149c0a884c505de23e43de839d0dde23f4314890aa387006c009810ca37b03dc49288651209469e2ad8590a32f006c055811d025a03dc8da8697115a1b8400991c3234e249414d830d11be0434482845d0926219418a9197055e265c3d48d83131214b426286ef12aa18b4315839d19b1469e8e288ad02a2469c07b91bca34f006c055811d0256185409688ad023e469a8e4c627125d4716456852702a202ac00d811d025a1854456829b238604ac07b86970dc2047c18691a7225e01ec03c8f81119e021c47e51a780f6465c8d38f3307ba40e28e1c615003602ac08e812d06ad46f634b86e111e2149c8dcc299225d46d603f807b235f119428d51a780fe01e403e807b203640d47c0902f1e66104c05e822f0e9700ac02e874b0c212196355829b055e219415e497392e612ec4c451a392fa12ec4cd51a1924212ec494519780fa01ec81b909705d242f239ac73508f94636186828f06b9397e72f879ca3173a8423d518790ce156c2c8865920971c041ae4fb980f201ec81b8fb902ce412a8bec07900f6454a8afc6b709c61b528aec8630d95456e7eb816f1f05400e0b281671ed53e6e0b58f9a9f6b40c47da816b2005411e7da8167208d454e803903702d63ee28a7c26f038a07fa8a6c2692255452e5738ad307122b0a8a1c6db0c4e18e48c651418c4e0824434924f05d9072e0e581cd0d2944ae0de81fea24b108c1b285dd077544862ee83b8a23b01dc210881aa22f09840c3922ca21f064c17d815ca20f1ab4388510581aa43fe0c680b6a1f303540c780b6a1e7099c11d81bf0431235606788d4a1db0104033487790ee215a874d0ff0d953e662cb85b49e231a5c94f84629e1f10ec38c4de99bd20ee277fc4fb07fd3bee025810a8803184c2004ef990321f0a77bc07d04e202da779c3d91ddf11dc2664eed809e009a774c1b504564ae2772c5a10d861a5227bc25304fe13dc95c4ee1884e173c1da4ebd88663af276cc2fb0eb51d96299808708361d940bb4ed58c320c3c10382fe9da70c7c15082fe9d9f09ac19f4ecb8b2a16c2763c5390e053b1629c8492821f039c0ae4109821e005408442f18dde1ef41784ec188be124a75ec375078d3ae63b481769d6b208441b43af8c621c0a1d2c3a500320eba759c36f074d3ab636886830b813aae14b87a905593a9636d8ea18fee1f0a74ec5410a4215e274dc53708be125274bc6231c293a4e3f8881f0b5e19bc23d4e8f88ba134c24a4e8d88be1262744c6270c3721a4407861a9d0f0e74741c45d092d3a063d888290c390dc634785c10b7e013c1b883a69cfb117424a478b901e1e2a73cc30902b939de18783009ceb1d9c3e14e71901e1f82737c381092539b614a82ae9cd715042814e678fee21848b94e6580e601dc7028451100a397e3f9847c9caf1a9c8b94e5390b611f433291729ca3167c2ce80269c97117c28a4e4788ca145a722c2892399390e18587029c0b148c7024e3f8ca202da71dc4d30b2138de07f81769c6720a43d84e2f8dde19848b94e2d90d20a6492782f29c571af41928e298aca1c72712d29f0d91388614c82f29c3309cc70bc1bf0435385603b80751c0d384642d88369c1f4a7c8b94e0d900a382e42d91729c1310bc22580b69c0f165c30e4e0588a21412701c27105f6))))) (q (q (q (ReplayFast.packedGroup 6 0x10d42888570a5bb006408252db8d8217ca96bc6290b5d481e3548595240e1b2a96ac6292201213e2ca85ff0d96216440f884f0dd216ba91ec5dd24794b46291845108f54b3e38790f722e54b360d99256a59303dc7474ef99df215f217ac51102bd08fe17a823ea58f078c2e24f8b82de05947c552c58a5a15f2961d11b1d360e9a95fc3db1dad4af606081a2a577370c0af52b78d1e126295ac23101114ab63d482b2a1c71b2c86cd181055d3d3e1e883d71e9d435e87190d707ba4362871c3d907b6438a86dc3cf07aa0f4c86d52a7836e1c8a91bc25b246d3d5e43b92968ee71dcc3cb4f539eae0f2c7a94ec588ba3b1294ec6b30da125ce2918972a03b4074947529b8cce0aba7edcfdb1fde059c7b752938b2e188c2d8528d8b361702945c5950b5d17ee3d082b28bef17ec34185f6a0430f4c8654f97a12a089c8564f879f0e40840b58f969f0f05bc0b28f86875f1a841d7502b8d4e1c3a798c8591e4f1e841564f17a0561b3a78acf151e523c4c0b38f269e2b3c5478b816b1e613c560b781651e2916de0eb862b0b6d37b600780031bd94a2631885bea50f00c402e839387264a163e2873c8e27148438952838e76474c1d952818d720b74369527f8c6a1c0a93dc0fd090124ee49d82aca4df3f5c156526b864a49a61848358a4cf1fe494752658d661b4a931c00f0775497e2cd85f8a4b30ecc002805ca4af0954391472f8e5e07ca92ac22104360a84928c30b0601492e1b083cb0765490e0d9923d84c607ca91cc03d018e019a91ac43b078d48ce35f871aa44f096405f922ca44b071c0fe522389f60552910c18704ca4c6290ec349069e0bfa90dc0c901194866233837d0d29485e0638068a42b10dc1be8408a427156c4338d830dc6134c74791a70c2a0b4422e86a3096a124c88c85e50d2948463d888290c2d483e4148806a41b203c3cf4ed386123b4a905d20b01f203fc51d520b93ee03ec5e6520790b2207c2d752058b2e166467652038dce0c2438152018c921aec38c51fd8d521b228fcc45d23ef1b1434a51e38c52478a8f9c03f00d547b62cb85aea3d71994333890aa3cb1afc195871ca3c70e2430285aea3bf063477b51d98d4e1b228ebc59b0b7d473e3f488249d6717042df804f1d654736316808723931ec43f3841aa38b1b1425a51c38a42150427f51bd87320e8401351b58092024a3d1c69d0f45468e7a0907d079e41fa8d0d0772102184c84451978b36461e1e085f8a2fb1e748b282ac9b5f36bc02f515f8d6e1b4a8aec6b10b321ce28adc30f0eff1aec3bf5153861e1c6a8a0c2311f5124be312892ea08f165434c8738a07700740fe50359df215e2818c1ab06b940be3fb847a92d718b44b54fe98c6e1c427eacfe91faa059c7b4502b90b21e849475029855e40763d4886322e5406631288e692c714cc2938962a01701e4009807d003a07a4126500380f201f412582450c6a22027f5c4e509253f9e35591009faf20443d248fd861a01e403e828f11f93f4e14b80f9055d3f4614b82ae9f7f1b744a04e8f8a723a3a75cceb90ddd3ee60d582e28f471e8c3c24fb590b21e843c24f93862622d27c7cf9312593dfe2cb85b0925b01f44968f7f02ce05ac7f34f7f925a01e403e8f6502ca3e3a468c07900fa01ec0a8808711a23dfc1128f7c9f2708244614e538a521a5c25d87c30f3a1fdc729496b8c4e25aa7c1c3f90c2d26d625e897388a211f2448c4d710850c4e03f807b0a6e0c4a443c973110e03fc448497381f603e448049318d6e136c368492f8b2e082448ec3f90c39242e23e88f1855e1fe63d487f891a301e403e807b1ef640a4113902a8627117c28d4311802600740f1422d8156006c08e822d06220b844634311815a02ac456822d06220c4c19f801b12361af408e915f1262264c14d852702a20bbc3dd880911a219943588501135614f4324871891a322b4188822d0156006c08e915f12620a6c0568313067e246c48e89928627006c055811d062601e403d88f1206218548234313826604b41894311861e08b4456801b0156047418884a309c6129c38e88d0862302ac00d811d045a0c4446348fd8c66092a47cc62704120bcc30c88290f71234649883151371177e271831185c21b5a178c7b1102216ba116c2f1115a02ac00d8311045a0c3c28f8701023a23f42ef892f11f2234418a88ed121601f403d902f026624b247cc07f00f6054447c48d18d2e1b8446891c90dde1ef4179890b8412242a4afc70106d204cc1ac492f80361af4187871b253618ec32c8354925b01e403e807b1efa40640b78fd2924b20a430c42f185e20c42485c92f062a26d247cc92511f2242c23284a30a3924964cb8315124923e603f8dc30a6e468418a899f0976261246fc59b0d292206009801d03d10bc638086fd00f201f4961422d8622147c3808697115a1b8400d80ab023a02b447c833f123608b4096861506ba0a3c4408151125a24bc46891c905e1220637089251322237c14d9140845b02ac05688ad062223e419f822d0bbe246c28f86970dc21f0437787ad0f7a0bbc0a8888112490bc610482f0923701fc03d84650aca1472432c6e10f8108b645683110e021bf403c807d12360a6c355895f049625cc43282bd01fe1eb43d087b5055a0bbc1768151045a237c29b88dc92e7233c313890e92bf0c4405680ab115a) (ReplayFast.packedGroup 6 0x10dc05c933ea6d3189436e869d051e0fc43e187e90856105c2048081275d21fe6788cf30d4e03fc43f8c11052e0abc3d4886322e612fc9ea8e0b888a322243fc31f24aa0d641aa814b033a0b6c0b98a2f0ec6130c705483d840e18e49b48837107a20a48b2876910fe1c441878359033a05cc7e8814b271e30429b7c6e7064a4dbc38e850d105f1a1c4175385840e0fc45f893e4a5c71ad49719384a7e310ac20453ef88320744040824ea7db17fc36552e3886e48540fe92e2a7d71974215840aa7cb4d3434d93e526962f0c1c693e98c524f9e3e187e908294f9634d828f17ca4a549e653e3871a481a9f0c7a70f521fdc377866b08fd4f7e19a93dd8d7e1c729edcbbf17ca4dfc5f153d9a67611fa9ebccfb0976339a9eaccf10976338a9e9c0ff27254f4634e8e0ea6ff18949bf4ea19d4212029c9d1eb27253b9637382a11dc94f369e6861a88670dd42198408a79f3a049e6c62526962efa98ed31d0e394f2e31b9210a7931b742cb8623278f44c42d853c5852e3cc2908c6dd0b2e188c90853c38b364f0636086949c871b9c72153b78dc64eda9dfc603160d4ef69be9172a777068477c53b9898a132451053b78d7a1a529daceb51f3139be25b8e6ea7671a5c34c8be69b7f36fc2c853b182a238829d7d371049d4eb60698068a75703dc15742bb861e0aea9d4c297056134d669a84b70d8212d434792da9c0f188c70353a78ce60ab29d2c6ab0d954e8e36084b4a7431b042fe539f8d6e12d28dcc6e10d3a46e29cec7f7104946069479181252d4e6e9078504a6c30df41b785bea68b07340df85c0a387099c9a24e0d8d4e12ec70691c290fb4d8443e539989ba12d29cbc68f0d0612d29cac19101da057a9c9d173272321643d087f12679242e25b890aa6ab1b6c9aa538f863e49529c6c30f0e2138563538e15106d4a6e3e0879d10b2459494d86caa717166c9c0538989c604229c3cea108fd4e1694081fd0bed4e0e35b84df09694e0635a85f2a6ff1664740537d8bf621628e1c45123854dee01382a926f311a434a516d8d663662702c4511c0a45b423d5377861e3d5a9bac04f03d14dce25b84b4902720044095371803207a29b7c71d0cee1c0a9b6c4bb09014dae34f8702a2af455c36751759c4245d43c2487790ee45ca9b4c5990c72187a9b3c1bf0b894d963d482aea1b30a5c07f90d908c54d8e0f085c4a6c3216c94b535f8dde3a043d48671055d4d768b282ae9bef37bc6ef870d1bed4d6e4168836a6b31a5c34d8bd2a6af062405b53558f82216494b4e818dba3a029a9c6db0f8221648ec4e119c2247f29a8c4b9097632e29a7c8590d914d365e68bd126971a6499c53498d3a4ce29a3c4b726094d16139865ca6871acc38e5341837e07a299fc21502b202da99cc6dd0c464ce299ec47d267719cc1574e2d8dc238b299cc5971d013ae634d80ff1d714cde36d86a71c1d4cd694f86ce8c371b7430d5333897212ec5da4bf18db61b745f85325897612f44fd51cd8a6647326e0c1991b8103860c180e0a61f10dc20452078bfe481a913c071244d445e02a91168ecb18b43b2431d84ba0c7206ec0c301b94ad6348930e9f37188c7cd40c780f2031a86dc0332569435e86d90d6936b148c4da5223830a488a8fcc6a323f144862139120a20b09ac8824e6b8a4239aa424c25d10914c8606285d8880b108c2024847830e211a422c69710893fae29c8feaa5bf065496f42f5832a0bd27ccc6231f31484e35e92129ccb148c73252178192479a308c0bb0c2120be184882ea21b1a5c886423f84e208fa80cc62d20313efe3708fbe9f4300f490b450f832a143a486c04516f11e2e3c8890d0a661e2a7ced329266202323c8d3210f2201c403b86330c6224347ce81e51f413e76318863326491e463c8932100e201d448686330c6207949928f9ca663005c00c8969843602d42044791921a18cc3bb8791266202d4139840906ea25a2998c777043600942048437086625a636e862100ee01d42fb88bf12d2166430e532f8bba1cba990c0cd0c6602424adc5170d2644f23c8c78b0dfa188403b807100ea4c8431889a303ae08dc3c887e908320e041c6838912f6256c996c4d51b454cae03980751c414ca605380a9043600942045327887a09cc05b53259176075c4505323a2ce0aba990c63311c94c7e36d87b0a63b1a1c17f4e3383ae08da70ac85b0d9525a634e8e3291b71ec43f384168f1718c44b386330c4201c403a88db03ae25a411b878b1c294c6e15082d8a633471430a490d8dfa1884039807700e218c448688fb1212385441d87e910124c6420c838107120e3447b88ff263a240c282844f26354c7637e8621121a18c44848e1510761fa403b807111f64c6420c838911ee0e3447f838108be4c6e26a8492a63314cc47d5315865648ca989c26904054c46010801503d14c3e180830706161dea986c1bd04014c2e34885f8a60f0d841db4ded819a024227ec22509f91cbe6f6872ea60b1af4232856509694c0e2b28e46a04b012c0864f9b871a3e627c5cf8b1f364092980c53909294bfe2938a369a5b0e341c58ac0818f031c69652fb82720fb491c408f818e023a979c03f01ca04ac0834b7f96fe0e345b552ef837e079a976c45f0a2d4bae0ca810ea307149c8c152e98d2a0dcc973c5a3004d4b8619f830922791dde0e28776a5bf)) (q (ReplayFast.packedGroup 6 0x1ea45bf895b0e021434736913c92b7377c36e8ea501fe43f40438eb902960c244ad50fd8d361b7475287b110521f0c3fb86ef0f520fc47558de51fd23fde6788df719d93aae36e8ea50dde1ea47fb4ddf81fe1a6c36e8ea50f6220a43e187f70dde1ea41f88eab1bbe2e345c58de51bee2e1a6efc69b1bbd3aae36e8ea50f6220a421983f116be2d9c5b292111bca18dc5b093811d130df49f84b7f8d361b7475287c30fd21bbc3d480ff07e23f445bf87010a1a44f41508e891fd225a46084e899d4a1a6c7554b7f9d4a0fc45bf869b0dba1bbc3d487c30fd20fc487e86a71c16021c4d0c9a11d71382e34d86ef0f5203fc74493d1056612fc0eb8e0aa1fb03fc4b48ff799e63fa60eb82b29d1303fc9fb82b303ae338a5bfcb7f1d113aae5998ddf165d2dfe35386dd0d363a943e088590f861fdc37787a901fe2dfc7558f9d8d361f0c3fb86ef0f524f4415784bf0ce611fc222838d169d3aae5af929705660abc2d5933c96ff3a945bf93f716b92dfe34d86dd0f861fdc37787a901fe4fdc1578b7f26793a9631194009d131a6c5c68b670c46377a3c3c7a70f0e381e9f88def804a00649634de58b3218e430b4c2b8c4e189458e4787863210cc3d383f10f0e30ac380850d060644f418786870d220a849c2869b1bde37946efc38d1bbd37be36e8be917ce2c8c5cf91430d5e1f045f1887b1fd24e026efc6dd27cd355604384188f0f0c6421987a705ca0fc461587010a1a0c0c89e830f0d0e1a449c28d551bca1a6c3c393389aab1b7434d8be916461a9c3e0914310f62f8c6ef8710985710cc3d382e507e235549018c2b0cf619dc9c287871bcb1a6c5e38ff72422377e31b85f298574e1436e869b18551e1e1c686dd0d361f0c3ce92110fd2208412f84191f36021c04281b50f0e3ba26aad3850dba1a6c99c8c2b8f862efc59187e912d3021c20b43198f4e0fc4103896922660c6428f861b18561bb429993f327ca2d645dc8ccd19a6165c70381d7106e20842d88605275d30ae29883188c371a7c901431986321e9c4b49133040e355434e8c2b0d3a1ddc103843307e2186a6aac3f10f4e081c4b4913306324d32615cb711a3e33446898d3503ae43f230dc6dd269633345b6937f1d12344431b85f68a173aac37743198f4e25a48999331040e043418c861b185634d407f83090d3610cc37383f127fa50149b5850b0a1a37446c8838d27c2355436d87c30fee4da42404d559726355461c4d9196c633f460a81d70db60a5c6c84c2b840e0fc46154d5583ae4ea2615c6dd01fe1a6c99c940126bd186e1f88bf127f61a6c21983f1279a4f3c99c86370b264f6c9c08be686331ddc103843307e24ffc30d8d3501fe1a6c7ce877708660fc4a0283190a6a14346aa838d27c23f446e88c2b18723a949b64dd186120a8418f83009aab1b1c9eb939286330b94901867d1aaa37946e88def1b3e145c3778057084a01c40a582fb0ed21ea40b98ddf1fa2060405e82610631501669a8b891a9633bc36d9403810e236a69acd350c5618a45b14d35971218b4677461b81fe081c36e869b267250043e18e810c361fdc33785990c6e11f425b84bf098612ec69a85350b2211140d58a20a803189c3128b5ea7ff2fc49fd869b279a4f3c99c86370b264e849ed51c3a386086a9fecb911aa233ec6a481d70c5a43f636d8087046f43f411b53fb8d364fea4b4c021004625a29fdcb2717ca2f0c316838d27f3021c3e187e9083144ce9989133004a4b1e1be836f258d44ce204934522654fde25d93d2a7eb14c49f9c52d0a66332a9f7c04723cd1e9e3d393eb8a624f529f4c53319a54f962998cd0a7ab14cc56953af888a320a9a3d34727254e8e31b88d2a71f12ec9c951fd8bfe47f29c2c6250c462efa3d3c30b0f4e0a3c9c1c24704964dce0238b78a69311f41c08673056207442e3533f8f864f8415787f7267b19cc23f52e38c4a188c67152a98c4a188c6784ff7977e2f047f1c639242137de3a784b7267930de07f91eb277930ce7f18ff702ce3de24d0c14b1c8d1e9e3d3887f88564d84204483d88da056c28b47a7842e085418586e7051e4dbc4d083f1107a1e9c185936f270a1a741478c331a3e347466886db0d4e18a49f486ef0f821ea442c887f18420a5c36585ab055921fe34e830b063e21fc1aa82db255130ce34e820707e24ce241ec30b26de0a3c10b82150dce20f44d0d36b0a1a4e3c97193ea907b1e9c185828f26de4e141f88433040e4d2456e8629071a1a7407f887f27c220f46a88c370db60a5c3e182b10fd24fba41ec69d071a18a407f93e11fa230e436d92070f8630cc3fb8481107a11fa43fc217042a0c2c18f925506b20d540a5850d033a0b6c721817302121da46aa86ee907b113c25b93a28f4f0c2c9b79385051e10cc373883d1a26352c67789a3134203fc6fb8c2f0d5e21fc6a4936b0a163f443d387f7267e4da635b9372a67f12041c39383196d21fe07f8fd10f52218c8b984bf097632dc2228d36907b0c2c9b793850d3a0a3c10383f1107a333431292950c3520f6185936f270a0a3c10b82150dce0fc443f936b0a1a4e3c971936919e6304467680ff0d5e20f2971c43325c521fe185936f270a0a3c10b821526d221fa6fbc217042a0c2c111807f063e49541aa850d05b6390c084920b1bde37946ef8dd71bee10940c382572356) (q (ReplayFast.packedGroup 6 0xab222ac5230a5e14a466b431981fa4e4a17cc02104350aee25d8c26810b0214119423981f627f20f7c6870d2217ca042c3f10472188437b86fd0c6618c404281ef24024f7c17c82bb16e22f446898d19184234740eb86b124f10aee90086dd05760c6466993471a290c6636e9201267a0c6429992ad16de473c598431996b2333c60586b112d10aee5dc8bcd179e2e6c5e98533239d07be04282390c6618841f8845503de347c66893e50db62dc4043831883df1e1c22a86dd0d3a08e431980850c6218841f88a4b03de4b1c56941ef8dba1a7421986310c661bfc31083f116ea2d645b985330f824ce49088fe30f5a081c31b93810bee4f1434881ef16620bfc14b86af0575292e36e869d1a2e333468a85330f3a21a48b2880f1bca344435a86d327ae0b8460e878ba4163f423c3c455010a08e436e869d0c6218cc31083f10f164b1c3c383f119aa1a9c4b449a1906e2084765496983ae165c880860519064ab422293f28f1718cc537478787e233345b685332559115611c8633010a2c7c5f88bb90a66021c3188bcd0d322ee43108452810b08e421986310c661bf437b862107e2021490082f908aa2ecc5f58cfb1a921e2c5c8472d8c661bfc03f871f263a10dc3289329016d0be637386b3268645b438c8409242a0dec28b82f90d29115629886dd047202149ef869b0c6218cc31083f10e5a03fc3ce91650f0e1154471cfe91c0d1fae14b8c168f0f03fc29893df0d362ccc9d192108e5b14c436e92010d3618c431986210e5a1f0442c878719ee2c7459247878a621a6c4b48bc08e5b14c4900869b0c6218cc310872d16521acc38c863727091cb63198631240218843c34085847210cc1f880850c6218cc37e86210e591e2e2988e888e5b14c434d872d0f1603fc3f581d711c633fc67e48e381fe14c473647eb8a622cda3c5c53117e24fea396c53119de352c5f28b89010e1b6c4d041d591e21202042c1d5010a08e431084548c7f1f543ec4455810e14bc36e869b08a70fc446d41d5a75e021411c86310c42075422981d701fe14c436e869b16c5114e07f85310dba1a6c1f887b10f861e7441487f722ca37947fb86a71c150756318863301fe14c434d8eaa810b07540428239275e188407f838d0a5e1b7434d933e810b08e431993af010a1bf437b862101fe14c436e869b107a1e748b285131fa22cba0eac2390c664ebc04286dd0c6218845c68b5f0d3614bc3ce91650f861fdc07f81d51bee2e2a0eac0ff0d3614bc3ce91651666292c3538f9c810b1e2c1f88ee5279a0e3429786330dfa188417283f101fe1fac04293db071a14bc36e869b24221ec499c87c30c7e18e440887f711c63e6c23f81d51dd2114c22a872ca7b718cc53e53d785423b4c18f86b905ba1ddc16c53cd8d3618cc5b08b670c7214c49084ee58dba1a6c31886330c422d7c5c68ee5170d4ebe36e82390c6218841f893af27ae4f3454253d7977e021c297869b11b53b96297895a8a271b0c373807f1ba23b4c289933103963b9401353afa75e08e29e7c7f50fce10529e6c52f19ed4f2e204837b0d294f1621986330bee1ddc76953af8c6629929d4c2970d621cc29c2d21117812c8e311862716452f7e25d8bde9fc72db47f18b6ea6df3f5c159536b88ca471246fc6c511bd462e34d918aa6d3075c231d3c508c511e68b98859103e1e847cc847905654d7e15982af0ce6199c23f85ab0d95292e07f853127ee4e4c261811514954d368b1865c97c71acc38c423997c608e29a3c5330dba1a74908879d0c6e459438c86b3184643f45b9533d9d4a1b7434e8ccd16da4b1e2999402a39f1ac434c85ff2541450e20c91cf0b6939b60438e6c9d130e3404387ea96673f445994e079fa230425f5c0ff0a624d1a5f1c30926dd2ece2988bc3164e34d45f28beb071a021c2ca84190fca208496b85ff0c022fbc2a58bb297831b745f18be70b321ec435988290e3218dc30b4b25978a2efc35993cb0e3125a675286dd0a621a6c3c387c30f821fa442c8969163b2f045df87a78d524fb23c3cb23163a4f8c5924239a7d61e9c3c3823916e233440438d1f17a20fc431686db06331a7446d42398f4e381c3c383190f4e08e213ec047012508e61f88433258e3a9436e933d0d3a450c37787c30f621e4c3f488291bca3a24769934d03ae484431b865d085609f42048239004a021c95185f7199d4d361f8896919993a2621983f116da2dcc5b792110d6a18dc74485f2a67b3a9436e8b1f17722f34043869911b54b1e7528a6f255b1b7434b87c30fd225a456951438dba3a943e187e919aa25a45ba51338356164287ec1d71bbf0a5c1564cf7871a189434d87c30f3a4ce43f48821083208ac7cd47878f4e381c3d383190f0e33dc21983f11bbd39b634d81d7071a4f8420c82b10fce19b43d84ddf9a6a03fc34d8b371bbe021c73686db0dde1f0c75c87a90fd2052c7e88419071a30bc150913d0e02391a736c0ff0d36352c0eb838d27c20aca6efcd3519de33f40eb8cff8db62d8e95686ee966f34d407f869b16c62e245c9838d0db64f843e18fd10fee2cdc240847f096e113c8e24cf787e22fc470393fa8f0f1e9c703878696ff1b745b28cff19ee189c4adc7b1105237923c3c78706321e9c4ad47eb81fe10643f287eb0fe61da423f8e37089e052c28b495b9d4a03fc36e869b0dde) (ReplayFast.packedGroup 6 0x332c29585211991332e66585251a01237e35088de9c1b0fe47064ce78dba38425c0ce2f0f520ab433686671c1d2d765c086250c4e2d725c0cce70c5a2e029becae90c062b0a658ccb114a14cce25d84bf0986287a683c6df0dba341a687c6ab0d52307a658c4bd098232c2616cd0f0992290a5f0cc2d0972301a5e5cbcb176a2f8425c8bd297972f2c99984c517512f2e5d684bf1795306e60d84bf17fd29465288a27097229029b6c52926d938162918e04a6df0aa417f4c358d4e1aac3548c34a6cf10d421b8be2902714842bb88130a054cd634b9334978718b45e1535d86020c0c03e82a8a68f01ec03e8302a67f11749db42a9854e0aa4013533986060c0403e8687267144be34e912e905f20bc9634e2f90c638ba99ec26704354ce6192916b06064c8e139871aa5d30bfc3bd8694a58f0c9438e52ad90d2200487d527986de10225c9c6a10dce0a9c2cf869496cf2e4c312862716cd2e4e5c9862d19f93b562cc86391daa441a93bd2770c4a189c5b25277972218b467d52058d8a4c6a8c5c44f0ce6462a874c45d21d1462e9d58498a287070c0f14e118db61b7c6994d9185420cd417f4d1d8d564f424b4c6df12d133be0d09034981f3474330866d20512cd694b883da20221643388f268fd7199c9374085810a08ca396c0f7096e05669be86ce810b021435185370fd60562289c1a102e50566042815908be462a0acc0850a6e117c28b815902960dec35183f12406188431986310e5a144c5e18bbd164e4ecc5f88e108a271a7429b845f0a2e056435192030e5a18cc310814b07e22cd42898cfb1aa22e446fb86db1c21144e34e853708be145c0ac86a324061cb431886330c4210cc0a5883d07e214b428984b71d36124c07b838119de303c36d93e699df1a7467791c51b21144e34e86a30a6e480c31886330c42117c1f88513266e303e34e8b931a96021c0eb8c0f01ee12641c0841922861f9c33487b0981f1a740bb87630ed24594377866d0561144e34e853708be1a8c6778cfd0db64d4c60785ff182a144c67a51bb8c66390a59acd4119ce2e0436d8b34a26318c42e348e38c56142a229c6e711c50dee229808523764524206837b226146ee042845f08a6462e2199130a2db135c3a7513189ae4e7a874c4d709253fae134865c8a17075c2854fe78d8639b62d186949c4b075c53d445388a608ca70ac77705fd382e89e830104e2086a5ebc52d0a4e2f5a68ec69721d1304e60985210a563382676c6971c1d304e67585251a492e1e3138b7696ff1a5c7124b5f896e368a471c2a123f1114e36e80850d460fc422f85370a2e052c90186210c6618c4471845327662f145948b358a6638423f5d2030c622cd2229c8e3010a14dc35192030c6629ec04288e30a6e20f435192030c4218cc22f851702b21cb42298b5f0d3a0fc40eb8b370b2e1a7429b845f0dba1a8c1f8879d16fe2e1c28987ea970f459441082b11c1616d2229cb5f0d3a14dc35192030c6218cc31086dd171633c4043845319e12d8614b80f9264605da5afc6a30a6e480c3188df7166b11142698b2e91c72cd404285370d46480c3198a6507e2021436e845f0a6e145c0a586a32406188447186970f621bbc3f387691cda2a1259ac8e3010a2d7c34b86a30a6e480c319862108be145c0a5883d0dba0fc46078b350a262a6c59b8a66966b1b7435192030c42303c34b87b11052379437787690fce1e748b286310c662e1c9a582071da62d8459b8b34981f1a5c3ce91650d4e3f4468e8e0e96c3304c87e8b60970f33b47368b8696bf117c29b851702b21a8c901872d0c66188434b83f115c229f459bc6dd2805238e29988e315092cbe29b845f09263a6c1b7804d075126863018e151bc9238e042845f0a6e145c0ac86a324061cb431886330c4220f429989a1088a2cdc2898c0f0d4e238c5af8b47165e181494b8b6f10b20e043d084991d5703dc7e848e38a6e117c471836f0752013474748e38a66124c24c84b701ee45cc42c87a111c5303e6798b67192230642cb81d70c0a3f9a59bc6210a6e117c9028fe3181e2cdc6768b6103ae322c3029100966f18841f88de5106e216c59b8e8986de4fc259bc4931fd612dc59b91851911303e7f1920519e62d9c67c81d724ed26862968533134233aa396c3250e592686671852d0a662d740eb86a307e21a9c4d08ce50a26303c14b82ad1d561e9442c881122e612dc74449a18bfe26846f250e9a7a21e74333935ca05f18c48eb4ff78d5234fa7f1c6a70d5233e27cec59f03be1702755c53708be3aaa772d36f1f313aae40f87a11f32382c1594e118f86021c3b387e91c213a2629b845f09260e047cc8e7783ae29ca736c0871c2310640bb8e0b870203dc24c4e078a5a2f826fbc5330a5a33a2671c52d0a66338a6f7c6c325d1347607b84b709293466296853319d52ef62968533177934462998bbe9a0b14dc22f8cff809e012c24c4cf7a2ee052c73b4ccd8c6237ba285c69d0a1530866828525199d2fae31286231999292e525821a97cb18c45c64bc18c4e1f025d9c1d715cd1ab62a086ac971b4d842064b8985420c1a5b7c62321d247b259bc6231bca17fc70846ad9bca46ec3564b338c561f02598d02f10492c9689891ec8fbf1f7c3ec4b1d81fa11f2525c59f26cd1e1e3d487868d5b18e4356870e92d311448c547878cce)))) (q (q (ReplayFast.packedGroup 6 0x462aa5ec5370a291cd639a86c8a97750140e88207048d52e6319828f0cb94ade95b85c4a96f0e748eb431d83060c72a15c623285550163119404a96b1b8c1d751ed8c4647b2063c19b018d436e05f90daa6f314d49bc4f9d8c6a3e72632c6db18c93b0629b8ec0a7671a749d9515d8dba45720fac6df03e9213e34c884ea96700dc1e883610b5611dc1ca484b8bba212c91e4b338d322ccaa58c5250f39484e29c9212a95f455408354ada95a10c443346538d76194c38d54ad9b06112ca4f54ab8cb21c7aa54c6311dcb3b943bf54a781fe4a3a36ac4ef0da9529606b9252a947460c8b3928ea6471c6c1399323060603cc0af530189d24c02a50c299205303e48144e3f8c9e38fa87cc26d21f1527e197832d016d44ce2749132a93b1504418549b9da60c7c11d83589eab010c0354f51a1ae3d447aa8f5aa8ab511ca2a5499878a192c96d549784ee19724b4c59d073616fa4abc5c70b8216741d348998a4625a2445c899098a132444548999132132c4ab549586960032a49c5ed0d29306e31c8bce97c3306c5f0549180d60282a47c40d00194d169a28220a91b1934110548b9aca0882a44d2490019521e2cf8ccaa79f1b149e75485849a093c1448220a8db0b3c34a53798aa2391a906d0671f7608ac84c51c1950613145455091a41a1862345c70b23821a2a632c6e10dba31fa627d09118ca149462751418c5a189c62a50918a4214ac626508f8d824de2830c07b00fa44f282ed08f2282416a7d8c07f28d93eb67d690911f6208ac8304fada0ba08941188faca0bb3e8c113905c9d6710242ce8eb2a907180c589548184ce08728fbc46523ed100e2018518a8ff3334204547d84120bb29f1c0a527c551eea24944ba8961972a3cc04f0b7d51de9be84bb097e2b1a8e0d1c1113e089c3845475837e087a9f9c69103824fcaa39c19101da04726b2c0a71ac951c60c99188a8df08248ba4dfb804237eaa36c36f004d5166a2c8c41097e316aa2cc4bb28b14d4e34b9352a8d710342ce836f0b8951a6147824e941b12ec5065467851e091c1ac946584e20882a31cbef16514716784800c9837306c26291c4a6b31a749ac546184ea07fa75ecebd275612d2a2fc2790ca93d561e68f54a8bb4eac28d51c597f62ffc25d8c069c5b38b48e25449a892197225ccacf15da12e4581545b8d86511c34a5459898a30f2a2bcaef25a22bea5f7cba504122fbaa2ac6c526f1514e5a684bb1691511e1519446a2f304648bc91f8a8a30b1434a544f96aa2e0c25c8b72a89b129c24f8694a897029c0548654a89310c42265447854a009aa22c42f0899510e13b81fea7cf4f9c50d84c919294f9e26184bb143d43de35390f6a1ab42a486a82e920814b3e35392ce996314ac2be4a51996229449f38d0c9a4b33ac1fc8d2488f7189423d54418d8a11a41528694a87f180c5414c6398c61e145ea543da38a50ee362869305b138b608a84f098471a747164be197c2308aa1cc2ab06e550de07480eb0d290dfe233837ea86b3ed494b487d90fa40aa6afc3211abd50ce2358408947f28fc25f84c313b528fe5a484cb13bd289651f84bf0986289251fcc9b099628fa431c6ab10c550c636085f4a85f35ec25a542d8b2e478a59ac1d7166941d682e90710c2641d2a15c5970c2d503e21b940ea8531b0c2fa4d1f8db61b7468f5425871a5092a13c55b240126d64da8868a84b0e2c647455f8abe1c7a991c33726460bfaa10c29728423472a11d16306b9508625b942109293a9634c8ea4a41f185c9078502a55b1b7429292aca84303dc89747eb8fd616c2973c6c10d2a168497354138c461b7434c81d70f3a45944109412a83f075c239541d89862722a0dc6730a014cde315941a9cdf17fc7654cf790b2215c40190f519ee140243bc6a710ed24ee3118699266d218e0eb862b0d3224ec22781d70d560a5c15687a50f52204443185b51cde45ca937d26f1f31506e34c81d7280e1e7238cc53d0e31501e410916505660ab407b8671280e1262a0cc4d51cf9505e027898ea82b18ac3118b909dcb19249008d5d0cb911e62ff8afe88e711e423984751dc9504e7cc847705655046315862316e11fe63fc847e90e321c440e4e158542385498d493b852e24eaa07c07f016d50360eb8a7ca817135c73e54098a5203f45b15407870216d2a02c5970c312c9636e8b24a80712e41c592d09eff075c9378f7ea8031b7c36e8d26924b1ec42cb8924a73b483c30b517d88fe4e748f64ea583ae45f220ac3f9082934d67528d34a7931a649e453ff808a042a9fec27724494fee07e81d4a7e716fc9f6c04f03c54ba637392e8a1ef45cc87b8710a7cf131c64e53e3816611325f1c6370a7a2f8a9edc467276d4f5e34b9336a79f119c34a49b590021402478c0fd11e226d29e6c53d0c2e18dc5f153c5a37a16fa16fc2df0da94ebe0279191a3220e9a20cc22b08314ce619293389aa31b6c36e8d50a75710d4204482390be208c2f153818b364e0238cc6370e31461e3609186a7470a5c897539f837e4cf218cc4c306314e162cd85c2a7030f0496d52058c624a328acc1d1199718c42e0445588aa332a708c6bd258d11ee22883f909720e1c9e7847a985714f49004bc3a2b245ca5accb590c5a18945b84b5999a2189c5ac4b2798562f0c5934e0f9da61ddc18f92049a03005c01283a69997) (q (ReplayFast.packedGroup 6 0x39dc57e49ed81fe1eaa427c67105591eae17386a30f56045454e47ab896e5514173884f0cf619dc33f86fb0d3e1a8c33e82b52a9e27b45e98113096a1aac29e86cb10ae43d43d589f513e22f548bb831510fa2e8c31b82ff2a124e8460d8bd093e31bec1ac867713e21c6a4fac6a30d3e2f4c355830f1eae0af45ea829b064a2e8a4f6c9ed0d3e1a8c57649f184da0ff24f6c2972a8a1aac365885910ae1e843d582bd061e377c97a89ed0d4629ba4f6c6a10d462eca427c84f2a8a1a8c2578ae51c6215d4785484f896e1be42c88573095e213c173811f2a8a38c46cb8ef1005a03041e9914500b9213e1739545026e3aea3fdd1d30ff50b9e173884f09861a8c07c8a86909f03ecaa942e785ce1a7c3518475948203fc4fd42e7aaa2551425b86a10cfe1bec34f86a32ace27c499289f713ea11dc2388475097e469c4f789fd2aca1a9c29e855113e6551c4fc92971eae213c42c8cf7100627b41738500aacf03fc35189c4aacb19dc33e955b0969558e0f694dca53f4a7c3d3534f8c564d3a8d3c6f91b06219c8d3956184f2062ca52445b88b60042395c72b0b5d557e39d805aaabb03346fc555b87be3b8a592c623164955662b68d98a6a332ac9a88c96aaaf52ec5a4555580860eaa685cd0b099228f2aa9c69f0d462f4c07c8a40949b12ec2618a4caaa31a8c443554f8cfe1becaa6d0610459551625b95452a9a12fcaa286a12a9e03fc54695470bfe2a3aaa7c0ff1505553625b95450d3e03fc54955478cee19ec1e085f30cfa12d421e81990bf219342249546aa971934a5255498c9a1972aa3c6a3016e0b3408a8886aa8b1a8433d86770d3e1a8c33e8ae711662bb430285ff15862ba41e085f3096a066421e864d2737112405b5103a41e0fe4881866f2735483e31283f90a4a483aaa1c29904120bcaaa0c18f031220ba287c2fd0a1e4ba2a9fc531225d54f613a9224aa770c941aa52eba5d614528a9c63722a54d3e0eb87ea9d273a4c9a75539842e0c12a9bc63726292ace00b8ab2a037406c73e5533aa6654d625085f6aa6709d41639224aa63192435d83c10be554be195877eaa5b18d48c954558c6a170287cd455004d1dce21e90f884ff1af42b7871c83b3030c12981b5005e089413f877303b154ae24f9224aa5306f46f8552790da4bda59ac6a70c562cd2a76d4ed065648cc1ad81a91c7d549635186e50a6e1c0aa91c5412055548629a815eaa3f1bf4380824aaa3b47141b7800ca4eb117473e9275092521c629184510b2e0e3496b83f910e15466747853909a6406e026849285db0c5414d82ec9f03546480d8f80aa3701f413994a4aa3305bc7c0532f884e4cba1c9c03106c610441c994fd8176017a80fc2730441405ea4f871c9fe71a6c29887c09f2b17542ee90169f0b3e140b581651f293e167c2816f203d3f7e00c80689f233dcc7ef81671fe5212e7b68f631ede109c0d983610796212a7c0cf9102ca3e0280dc16b20353f867fa8f7702ce3f8281dcb0b1c4a2a4a819c041228526964d288eb03ae244a79bc90111ba075c4bc42cda07602da0e3c20303fe0b340e34f338042041210cc1cb04311d463a88e8e8ffb13cc0af47519e6e463c0b38679033a14e435195190ffa0c243a847fd8a721ff48c781671e6e0674247859125d6546c1a084af1e66059ca7e83d32065546e29c819d0d46463c0b386791e6e1d44a8cc3431ad93cde3fe8167231e067429c951906ae0c24747848f0b224bac79b84af206554667479275809a214279bcf3707a60f4479c4f379e6e0f548204679a4ea19e23fec7fd0dfe0674747951906b21d463a8835ca28b45143a04b2f965e146aa8cc7fd0dfe1bc429c86a31ad91ff6747804d1e6a1ff28a2c7cd09993cd608f91448ffb14e405e819d1d1e123c2c886a3240601342b9846f0ffa54543a087cd10a21334a7e47fd8a7202f48c78167033a3a3c24785910d46480c97586790e0615cc2378f371e6a05fc0d1876d0ffa1332a8bc365083e0ed279acf3506823ccaa8ac02b00b9544e04389e6aa1b0054a86551185360bbaa87d1fb264113de0da822509ed543601183a8a87300940119438aa17094c1424db981a636e2889c199222554260e2826f03f9541e01f810aaa0b0f9403455038ba2490c3c087ed0c0d540670083b50fbf002400787228c871f7c32142bf80aa0afa2e9c6330ba553fe29a85550a2d53f60b78167200e4bac81b483d8a6e4c0a3f5c83d0cc61faa41ec83d0d9553ee061886d00bd46961e086c10b3640bc90283a1234a17e2a7cc52d206953de29880fb090153d62d083c30bf153ce34785170a360df49d554efa9de278425d89dea9e32dcc5c184bd13cd53be26484c316d553b60d2832906b553ae184830306b20624a5254e98d2e14cc9aa54bb8b2e204441494bb0b614bd618692f4a9cf013c7d849258d322492a72cd490c5233ea6e6c0531b99538e03e8079048a228aa70c4252495537e03e826f016d537620f83650765536e07682f4a9b310ac8f380190811535e0c58133035d0d161a28702a9ab0fb406985832889534e066842b23ce006478252ed8a6e4bb2a68c32b05c5533e319913aa99b030c02f538f8a524e3aa65d16702e5532629587c0a98f03fc7e854c585320bba814c4c92051530e1ce9288a98306842be54bf8a6212028c5c7a10dc20a6439887c10a3e) (ReplayFast.packedGroup 6 0x4ec2578f131ee63dbc1e9891b24521dac92c491b8f320d1c142c2851ecd245e09b8f68921f17741b084270775233e36e88ce920f29449f393330996131451c49018986132468448f598c212f463948ed9f023f52182c30b0609239ea7794f091c308e452148dd91ba03e407d8b1e91bb277c07f89d4919f1b7c3708c6a91870d8477048a991523ada460c2e71d6d1d2e05d874a917b013408648b5808a04320b6c6a10d46005c0b648b384c648ba458cac309762b1a457c9bd01fe2712454c2e71bb5229e6c782e71acd0c16182819305fd228e2c6885c847303fc11c489da7e6079244dc0cd2889100e2b88403016d22560a38db881e703cc0ae488d88ee0f2c50d46118d3a4732307cbad251e31022bdc0d1028e01b22bcc04300d111fe2988533199d0b36009801d2031042e47e810b059a004c00e81e3240a2302166c10b0c62004c00e88fd059a3cfc59b42cd859a23f445188c308fe22c41fc86250b3215e434b86111159151622e93c08a170f7c2df410b91fa228c085847f117a15e447e85450dbe004c03e801d114e075c0f588c30af6142c769905b115915ee16d850b8a1622a22bcc4f312c51516311862b11cd11fe00d801308fe3e4c086447f859a1a5c03f807b08fe067445a83132a8a23f44b5822f1236119428e853d0a8a24044838bf10976183a2a2c07f00f6119428e853d123625ac16686970af2151425d889b0af515e64b58313059a1a5c4cd897512ca238436e88948a8b0c4c2bc888d102a1b6c44d876112e21514476489b86261b6c7df889b1309225673a8544911b1a5c307d0350a5614a44b04545810e03fc0bc447f916a0b34189822f112a11fc487892d0a8a183c309888d1236245a446c6dd0d2e1a9c47e88cf04121f0447a887b271a223244dc325111911fe47e8631062608bc1668697125a151423f889b0dba183c68e87c30f3a1fdc8b2889d01fe4d24750489d80fa237449082091da624da44dc313059a4f4c4be447f80f60c4c11782cd0d2e226c23f897d09764de44cd489586262254453889b81fe22ca44ac8c30a8a24b4189822f059a183c30988b30dba1a5c03f807b1fe61f0c43d87f7123611949bc851d0a7a40ac4b889a9133e0e349b6488d80fe01f403d8303060e1c04349851a8e9b03fca9f462f9f1e228a308c2091d0116a6104807f00f201f403d80871f563df41fc81511281042e08588a688273e2c7c8422f8a6214cc4b0410b821601ec28f807f235e258a085c8af0036004c0858313020a151444680130216006c0828e8f01f20b340858013003604144578545112a24b405180791136266c0d08c0f1ebe08bc20985a90c5e1d3430880651e5116a6009801d0b4e16a40f48fe4913703e49ce82cc912b0c4c166888d09923a3c4c4899b07f22592446c895111a0fe444e454580fe01e403d8545132635dc811410b8026006c0858c33115e221c1668697125a264c9c9889b17121b7430787c10f8644bc3ce88590fee0a6414b916526be24dc49082b31fb63cda619d393059a22bc009801b0216221c34b847f171325f4261889c88ff264c4968631015e02b403c807b0dba184c30787c3186644bc3ce87f70ce60a6414b91650566074490285c70caa0e0423f8937171224829c9c2cd115e221caa3939312f9551e009801b0216221c9cec993125a183c607499380fe01e403d85451fb925e607c8c0e9137226c2618978915f02ac05188af035d260626493d6915f26041668445115e181445e4981815e007c350863111fa264c1168981273a0d2c1a891c5223d4e7631880af015a004c00e865d0caa40660f1920493271b9c184911e9303161c8f2496b92d6406453642cd859a231a478c0af01461132466c39d265922161fc8625273a13fa201c6e5015e02ac03f807b08050b36166898100fe01f403d92810bbe2334421822d227a127425084d7052a147445388b9110a22cc47888b4930324c44b789811325551603d9378966f0c2483049818a5e14944c0499391fa23ac4b789b100f64de44c983f90c4a244c34e8b36a7430cac6c152118d3248429b2c02b0c1653f43f68744932f021c20d48cd861208b2166c8c7250208b405580af014602b494082cd00f2006c009807d00f63cf419292e10d0e265c36982e10692195408288c3119a230445388850c7203e46195363a452537249cc93904122642992c2a120c13f6e03e807b05420c127cbd20500263e1e00e88fd03c53cfe0f186910b813c767cb8fb69e373e1c7ed4f199e363cfc78c82251e393cfe113822b1e7d4c2e318865c932f1a1c98549479ec216ac7b648d1928e265c4b888d111d926069928980a0b7082482d42b182d60ac25c4c07d00f60cd45c44f43815a02bc32a4f3d80fa01ec18483029e373c6c79e82311e854c961898992a3df119428e51a7804a008c15551458dba189429987c09cdb1b8c35d8e6c9eaf47b45b788270cce4d92793c24d25f2093a73bc6e30e05399e31a83a326c533de12680cb23cd306e2b288d297a314b43e049ff871a47b211ec23d23dd27d64fa8bd293d727ac07f89fe976710ec0dc4ba3864a0cac11649f789f62f6a4fac38d178916ce40f8f270ce216ca4f6cedd0be91eae3558e671bbd0b9e3d582e70266551475d47abaa8a1a8435187ab08ee27b422283a51dc527b63d589ed0d3e2a2c25d8a9293e3))) (q (ReplayFast.packedGroup 6 0x1e6e90a84b10d290a1601180ef01e2243c3a080ed1eba060c03985ef0be23d8c02a8c7309ea006c055841d016e35dc7ba879b07fa0a126bbcda11b3e10947b785eb1aee48d2639c01b015602e4929490f81da3d742f88f63003602ac7bc890f017202dc216842f08563dbc7ba8f7109f631ca6b8c6071ec931ce8928f7d108d243e7bc80ed1eba060c2f88f6300aa01cc2f78bb309ea48b43e89229022231cc7b7890f22423db41e48f551b5e3c4a639c0ed1eba12bc7ba884709e613ec8a48f70976710a42138f75133712bc7b746078442494410d45f1930a181a2f4c5e90be21a524cac2e5044125066cf8da10e463de421385c900e63ddc1ea89412455181e01081fc8bdf181c128802103fa181c2f78f7904ca3b622f7c4310c0e094400d8021015602dc4ca82211eca09747b581ff0bde31ca4cac01b04a2181c0118015004236846cf82a908d207fc391c5e72925181e7b1826313363de22f6c09b030e18ec1648f6a8bcb0a94078946c8af710ec055826d0eb630ca24ec26d24a50846060812700b904e609c849c82f722547b4413981a610bc2578f6f02d23d7c0558f7702160f4405b81391ece03140bd827704e63d8c7b285d5246e496c3cc950a82f73ddc0698f6f1ef2463c1b38210827310bc06980ab1eee042c05b8f6f1dba09b47b18f950bee2b2a08bc0ab04a209646198f66815704e47b380ab1e263da40bd8f77022e3d8c05281971ae204dc7b58f6100ca09840d980190bca07ca0bdc1391ece02ac78987810fb605ec2f6857b1ee517b63c087db02f63ddc0558f13022e3d8c052918f00d217b400c85e48bdb02ac78981391ece1f6c0bd87470fda3ddc7b6894707ae181a0bdcf7701563c4c08b8f6307920f941f48f6f1eda175498341399eee02ac78981691ebe045c7b1817b04aa031409c83c907ca3dbc2ea8f8b2a0117962e485d522223dba09ccf7701563c4c052918f00da0d9c7b6894722622b241eb81391ee512767c78f6881573ddc05580c1176502ae2f681171ec605ec0558f6f0baa0f54a8082611fa902ae05584a51e5102ae7c98f7100ee045c7b181991eea17b40bd80ab1b42367c4ca8f791fb63dcc7ef92e525ee016c7b68f610052000c1b691190d8212742e485e50d2a1c8c92b82a904b63d9c8798f649fbf045c7b1805502f61cec4cd911c9fb7045c7b181991eea0f74031876b222e3f560cb8f6a933709544cd4fbf84c600027c9c375016610222f6c1991eea10942f68f6e9f1710947c54d6184423c141728d608bdb17b47c5c1991ee917b605984211ee20dd420441c9818a030c7af81691e25045e08b8f13130a3e2a08bc0b11b42367c08b81c91e523de47b482cb040617b4a954117822e062c7af80c100a606647ba81971ed605ec058805b0e861dac8fd898503fa54240de8f651ec213f45288f67085219647bc4117816202ac6d08d9f005e00c47b08f6d037a07fc0fe86c305a6045c51c4f9187ba3dda7c7c8951ee53e2e05280b103fa005c0898064922f245c0324f81a9c215347bec7d10fad3ca67b98127176507267bb81c91767062c7af41c9824e3da47b98d2f0c6e02c45d98f63059607f410181c9094a4b6a697c42708523dbc2508f749767098c0bd818b1ebe030400083d5094a3dba4cdc6591ecd265602982630ba21c8c40d80032abd21d608580b71dee094413a826b1eca3d8c7b381b710ea07cc3c087ff1a5e184c2198f7092eb110476e463f821618fc7b5899512ea3d9231fc25704ca18fa4cac25304be18fe7b38f7901b210c476e42119eda0d8431f4169842205a47b4499384ee2eca1f0c3e51fbe4442108cf631eee033c4cd8f7907c23d9c4c9821100da01947b083c900863ca21f0c993132a3dbc7bb80cf00da23541e483e11ec23ca64a3950293373d8c7bb80cf13363d9c4ca8f6f1e52264c03688d507c2251c89889a8932b264c7bb8f3f1ee6463c7b6836107a2175412a88d51ec206cc4ca4f3f828a36e279bc3c907b60f1c1b68f6c9e5310ec067807d04e606e243ac10b0baa17447b788751ef13bb617481549dc305fc76cc2d51ed517be2f780d31e2517be2f78f6f1eee02e401783d500be1d0c06c91fb1ece3a8612992fc9ceb094c11295269b5f0f547bb4d77879202e406b80d307c63d7c7898f73024e018a667c1cb044131ce7b491e91ec131862e88f769867034405b4b8987a6160c7b94b3782fe095c40d4a5180ea09749164a3986e63bb250bc4a31ee515ee2bd8f6893bf17547bb49d581a6005ca8249a99eca3d847b38245044a29d24cfcf6713370d4c7b4499382863da24c4c273086e102492480250a1a08848dd821a930b0b2c7b4463f8b9e3db44a383cd1dc218fc303497da3323d824bad50912e30b1c7b4496580ea4a9a4b1c0ed221d1dc6069877107920d9a3b8c771018a3d7c1fa8f688ee3098c3b889618bba109c914925b076a003c91e48b39d123db2003c0c50302001a3adc10b1eed08fe2889148800f174411f807500e6001c7b28f5d142e0bec1388223043908fe12a80550e464b348d581b1036e3d841118f65047e3b643ad82f71c1500062e888b30002001c6d749418c763da249bc4a31ee60f447bb492d9ed2248609b813b1e260f4c7b9491b8e2e517a31dc91b1ebe18ec0768f5d03060d247b5491b82fa06040bf8f5d1eea3daca39811f026e) (q (ReplayFast.packedGroup 6 0x4c4c9868f67048a3d841128a76822f001c7bb86370216036c2fb8117008206f401385a125b5045e31b80070bee03848c780d301564e1408b844129bd045e7bb918f128e0384069810b015625d44d440e19eee001c7b7918f1eda0f340bd8f73084e0d841da87d70fa2034c0b48f5f02723dd40c085750a9a1c347b58d751ed1001e2168f77021602ac0038f6301c23d9c0688edc81c3001c7b189d501c23dd41f2813881c33ddc085811702d23d7c0d880e11ed506c6214870d2642191c3ee8794800f3ddc085811702d23d7c2578f750302001c7b585ef1ece07240d89320800f10a47bb810b02d23d7c05580071ece09ac61941b180aa3ddc08580db0f321e5492d8dff03e6490c7b881b11ec20dd402080268bdf3ddc08580ab01a24be46198f6504d648dc7b5877d25b21f447b48137050917a60c08f5e8a9f061c76c44fd8156442227ac0a722563d843a191fb09ea3dac16590ef1eca035c27e8f5e89eb029c8958f6101720b1c8778e751ec9127601784398172017a001c2550392036c055876b24b6018c89f800286d704ec08e849f094e514218ec2b91e250a1606d80ab023a12bc15a8f750e1a4884423824305ca13cc14242b981823d7c0e4899e856f474ca6e4285a3123d72100c0ab0e8647ec08580b71dba09dc7b38f79039249720fac575034507c606c849c830b277c70087df077505562188f7881c309d44b881fc8007533400181f081b717bc06d802301da3d7403980e1030a05547bc826d04f209cc13b8f671ed63d947b181c905d201540fa8f6f095e3dd49878f71244610848e841f581c205547bc82771ec607d41398f65036e17bc4ef81f283eb03840aa8f7904ee3d8c02a80ed1eba09e47b582731eca0ba41368f670392061405a80730bde036c011877924b6477415b922c82ab03841008f6704ce09a47b28f6302aa1de40fa85c9246d07d60aa877901c208047b382691ec6099c7b281b703ea48f47b741f581c208047b382691ec603b47ae826b1ed6099c7b282e901de0c1c31b84af0e3e3dd47bb870d0ba231f20aac0ed1eba03841008f6704d63dac1338f6505d209a47b181b7030a02d42f780db004648ec8ee821302aa184c0fa420181e203bc0108da11b3e0a147b182b91ede17a408c820085730a147b181c905723c4c7b480ed1eba03bc07885ef00420b2c4a08200857303840538015122d0a160e4818501c203b47ae80730bde0a147ba842905723c4c63081691ebe01540e487b323f625947b2827126423daa15cc18500aa03b47ae80730bde48b491487b3237e0ae47b785dd24c648f215cc18505723ddc25283dd1ee50ae67df8f76850b2ecc02a81c9030a03840768f5d00e617bc3d991fb237e0ae47b582851e2605a49908f5e850b061402a80ed1eba01cc2f7922d095e3dbc1428960857309c47b281b7247a266a0c2c0e1014e03b47ae85ef003602540c2817d03063dd47af8f6b1ab605a413a8f791e263d8c2578f6f265e0a161e98a1681c3006c05582b9016e18ec21c8f79176603b47ae817d050a03847b8801b01560ae405b80b90be23d8c02a80730bde036c011802109ea1d744b28d611ec90a1621c8f790be231847b140e188723de400d80ab057202dc05c85f11ec601540768f5d00e617bc06d8021084603847b785dd01ae3d7c0be84f50a9e25943ae8f75050a3d92070c0e10e0a10e47bc8423003602ac15c80b7017217c47b1805501da3d7403985ef095e3dd40c2831c81c310e47bc8423003602ac15c80b7017203847b585f11ec601540768f5d00e617bc06d836b1ede0464257833f1eea0b940c291d124450dae21c8f790be23d8c2ee836a887310e415c80e11ed603c407780231b42367ca2f85c90bd63dbc1b584091ee10dae00d80ab057202dc05c80e11ed617c47b180ed1eba17bc06d841f06d63dd42a7817d0c77035c7af454f926e54021b5c05500e606141b584f5056a1d7419f82e5244510e600d80ab057202dc05c80e11ed617c47b1805501da3d7403985ef00461c1438b8f75030a10247b88421063b13ec27a87d10a9d0ae618e82b91eca107405480e11ed617c47b180ed1eba17bc00d842d0bae10bc7b78f791eea17740c28964863b17c407680f118e610bc215851d1eba10ac7b8842f1eea13ec2168f790bee3d8c2168f6f0bba2bd215cc41d01c23dac2f782b91ed20b2431d42b9857210d4010808504410ae60768f5d00e617bc20e85f11ec6015427a875d05723de4916922901b600847b8822105ca488c7ba84391ede17741b2893707690ae606d8021087a10dc7ba8f71050b265491140e181da3d7407780db00420c3c48782850eba038421e84371aee3dd2070c2850eba243c63980ed1eba0c3c2f88f6301e203bc0108da11b3e03842e485eb1ede35c40c185ef01b6008c1748965056f055420f81f589e63c147b840e1850a1d740768f5d03060c3c07780db004600846d780e11ee2181c8968f6509e63bb2070c023121e36bc63980ed1eba01cc2f781830be23d8c02a80ef01e21e6c3d98789050a4b643ae830f01b600846d08d9d1b3e181c32a8f650e0a1c540db82e9063a212434a80e102aa0ae415b85930c4e07d26d7c0ed1eba008c07782850eba0c3c06d80211eea10246bbcf7124460ba46b8479b8f363dd4210930f1ee11e6e6d08d9f095e3dbc3cd841f1ee1) (ReplayFast.packedGroup 6 0x1ec4740819f02ce20a440986170a7e097c32387ff11921d6218bc6250d2e0c5c20b831d0cca2dfa18ec6251df2059c95643178c4a1a5c42a42ed89762dfa0a0c14123e501ae020806a8573066c3bf42b78c462492158c0ed1ba10a16334910084df199433085311cbd098e2d083c30be5092629880fb1cbd08de01192dc842703ec07c8bc8841f29346854007800e3ecc7d282251f5d080637f835483eb0c241ab41f3851e0d520e4c189035d06de14c862303ae550c10482b11c65061626c8e7c82a718b49fc41398c5a021c299823681c318d42e240db84120bb2055c6910d060b6202fc0472435003e13c90fe8013039c0af4007800e424c1159062800f08c4113905e800b024c00c93f080070d8c2004001800203640028f6f094a3dcc0038f131f22001c7898f6700123d8c001876d000a3dbc2578f75094a3dcc0038f13000202e406b8f5f024e06040fa40059ece00247b1825500be1cec8e991e1000a277c0f9800f076d001602f873b1ece00247b18255000e3c4c1e98f7313be128c0028f7480bf001c78980010172036c055805f023a047c496806280bf001c7898f6700123d8c00080b90146036c6d08d9f0d8a03847ba84ab09463dcc1e9849d00be018c7b080310402070c51c8f6c81c30954000842501c2060431d40e1800202e40c2400981b602ac00489850239002600080a71b42367c08a80091ede12b425992248013045408f80010172029c0038f1300121cec97b897c8013045408f8f67000202e405380071e26474c7b48921233253747b08f7125ee13d42e493071165001621291d3000202e40038f1300a60eec00480d70bd2206a000c139000a3dbc07081531ec609540038f130392014c055842d00023ddc08580b704e63d9403a81b7245a25943b585c9076244647b641b7800200147b7842d01563ddc08580b704f23dac25781871ee900060a980051ede03847bc81b71ed604e47b18255000e3c4c0e484a5095e3dcc7ba81871eee0f74000420181b602ac08f811d058a3da20dbc0051ede10b409c80ab10ea3dda09cc0051ede001c78980e102a63d8c06d80ab1b42367c09c811d056a12b425284af1ee63dd421484211ef23dc47bb875b06ea48241ee82731eca07dc8f0873b299a0ec40148f6d288e37bc88c4139813a00147b780071e2603840a98f630392047c25284af1ee63dd47bb83dd00061db47b4813303ea3d7a002c005000e3c4c07081c902a63d8c12a89df02723dda002c41f084a3dc47ba842f000e3c4c0559209000a0f245c4844c800b03840a98f6304aa001c78981c9265e3de47bb82730baa3d9491b878123c21f6c39d83b7000a53320bdc50902bd05a602992aa82a705a4070817b04a209dc7bc826f1eca09d47b58153016a07240db926100ea07240038f1300a602ac93687c90fba206c59b8645030e060c7af8705062e3dd47ae85870ae2084c96f84f3001e10147b841b784a209dc7bc80071e2607242138f6f07be3ddc7b681b18e7e0ec20a9c0071e2607241e480db0c263dc47448f6d0062017c3a191fb26423da40a98f5e82f705a41378f6504ee3de407081c9000e3c4c7bb817b1ec2083c75086130f323dc43b58e8907623db20bdc0e102d209dc7bc8f77000e3c4c0e480db037a05eca738f6d07621d0c8fd925c82f706f407080071e2605a41378f6504ee3de405a80ad01b63dc4309820107623db4027802706da3dbc1ea8acc82d302ac9048f7102f605a47b7417b815610b40bd4169815605a47ba842f02f71d6c05b41699eee107c07081c9000e3c4c055810b016e10c47bc85cf04b21e0c2f68f6881c33d9c0708f76822f558c02f40e1800e3c4c08580e10b9205a47b184fd229a045c7b0802f085a3dbc2e783d51ef2017c21b873b056e3dc20b4c0e1021602ac2e885d51ef23dbc136824881c303847bc810b000e3c4c0558169036e3d8c2fb817b25f202dc7b2831d04d601d491b8f6b0efa496c8f092d90fa21cec0d880071e260f747b984a11a5e445c7ba41b782d2042c0038f1301563b7420e83c51ede10ac217863f1ee23dd40db92991ec20ae413141b7800e3c4c03b83d50a9e0ae49154169821602ac0db8f6309fa09a48a68f61022e05a4131c0071e260f54017841d1bd106de0708f790216001c78980ab04c605ec97c80b71eca0c7413592371ed61df48f092d90fa21cec0db8f6f084e04e20dbc0071e263cdc0038f130363018c08f828482f7098c08580071e2602ac05a841d022e04e40b4c4071edd04e61ea872e822f001c18e40e1821602ac0f8400781a63ddc09c80071ef2042c05580e103e23d9a070cf63000e3de47bb810b0156494c7bb80e11ede17540038f7902d23d7c13982791eca3dac08b923682ab010c0324139800e3de47bb810b015609dc06980b7000e0552070c0d3000e3de42bd8f6708763ddc08581691ebe02ac05b825104ee09cc13c8f631eca3dac0db80e10b9207cc08bd25b0f324c82003cf77000e17242e78f6f01c3034c1f04007800e463c0bd8f73022e03844258f6081c3001c7b784271eee463c7b683cd06c20ed43ec91bf01c2045c7b180d301561dc47b38139246e3d9209cc44125f1045e08b88bf01c2001c7b784271eee463c7b683cd06c20ed43ed80d300ae042c0b48f5f0156453c7b2825f02723b843ac81c912ea3d9a09cd14f1eca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a4c2fc93fd03dd3dbe65b8733169d293652682af0cda19cc9c342df8d720b7a7b6c6a10dce2e4c9bd4f6b89d63a1a7b4c6a3286e12244b24f678b3e06f42e0433d867a09fa2bdc57b293e371a7b2d1ed1d6a50aa100c2010cb927c64f88a8a9ec701ec9ab4f619f7605bc8264f5f8df60d723d7c7af0cb93d7603880771f113cde77091889e5301d403880771f553c4e29c849a9e1f4f3c87c4f0d9922125a1cac47700720e5277fc6e50d2a3bf6236846b004d3be688d800c9ddb011c0f44c818db61b846404ee182be0c1a76ec07d264d21b6061886d07613b667da86c89d8f0c9475cc30905fd3aa60428c329d4312fc25d8b4c9d27075c3d14e8ba81a2a5273ac5331911350e29893e89a43348425e8d429cbf065c0c583569c97065c08e4e47805a0304090805a9c6f01d4129922c9c6729341574e2f95422aa425d8a9c8a9f075c2a74d778c6a35dc7ce91bc9a931a1c34885f4971750545c586271a91384e3148a6c9c031a6459244478f6a200c1778673088d37fe0ca91b09bdf03dc0c24ce18d7a0db467083c69bd31a5c94d418d831a09fa6d7d43f151d368625b8e7d120d367e2a085488f0755743c14d9d83f61934a184d779aee16fa470c23911c203e45ea4d99821224e4082410d804600640864d8b8df61bd4902859b073650dc4b24d779ca207842e34d759f3a4f122a4c1510a4e15225e9d155117927ce05d8d8a8427084c51b80ff13e525ce933897288eb11d407d80f917a533f62698cfd1d1d092607c8531049219cc8974d7181e645a40ae4d619b924c0a6a7d50d09310986130825d20ed34ce2518d2f9b92391a692cbaf1972267c6554d0b933e344a67ed3790aa236fa67ccdc9107933ae343867f0d1a1a4c6674ce18ada3c3a29fc53f0a3532460808103004d31fe9a3916a909714dc42545458d46151263ec5311c6d236e27588da84c71b04131489b8afe226a345d1db0d1531ce05d95148ba70a3c2e94c61805653f261cc6c129e930de26a8e8693ab18cc4ea4c338a6e392a0a0c3ed0281306635e955892731174a8c489f832246c2007c18d01ae1b9413c940f001e042c77e807b1c261b8c88a8f0d09f61b9c1a58ea90dea01e4378951b0496227c49c8e8a866f0cdc9914bb38c66519a5c4c1bf29152e0634e8b8094c31a5c7174a4d8d364f82524c531186d28f62988eb8946b0c34a4d4a178c4e3dfa4fcc62b1c65277e37291f693ab0c34a3449b586124ce223dc52308f526a61518fe6933f14c49fb499b8c0a4efa4cac1e503d206fca8f4985819237e24bec6970d3a2f6a4bac3df18a525c622e94bd02bd2596025917e92c30414084804d1d81251e09f91f2928301241b783a8926f064c77b417b832a039c0bd492d86861c0a461c3cd118524961b691b2924314ac1c684bb1d25245e264915722e113b62b28537260a10cc72542df89da0b7a487c1ff229a167c2e045698ad236622f6c633051e17b4a3446b58d6a4e2c92f928d04ee466246fc14b0a35236e081839f092d232629381511369092634d824891670f04360845d096921d607d873490ab1a5c9aa484b9d823a24725484983564a42423c6a124fd003e218800e886f10dc43348178a7244ca409c6a31d8d1ffe5938cec83e70c340f947fb81fe52fa3efd20707021e9c42c918b10ad1f76426811c8fb3050c03647d18d321a6c64b479b8d3e1adc9e5478981de0aaa3c1c24f048a0c2c80f477d8c5a2f423bcc58f10b91dce7448dc28ee337ec81246158c2a16423b6c0e5285d1d76026848f295d1d6e3d4933a8e5f09d410247159fa22c6a334c69b1cbd191e35586458d2e4a822a6c3250a9a4b1a31fc3092a7518ee31581d7103e1e8442785b08be31a74a0445ef9f6a395a2f6c1e503d218cc96945e987d60e922bbc52b0aed168634882a5054615f68de92888af7527c13f8e3e8a9f17fc35492448a9b0d5c1aa87730e3515268bb887b0f6a200ca0d82ee8a7f05740b081950a29000e211800289eb13d456c84fda29613d41c38ac889eb34b48a5449d893a03ec07f89f8893b28f407c8bce89070324048443b884a15d41d987fb0999105e2d58061250a0e52200c4210aea15221f0c4211dfd0eee1c6917c876f18a43128d4a876b0c343199524863b4bac8d743178312057a0cfc0c902e701148f340838106135c58c40838a6e120c29c851f0de612dc0418d4119fa34cc26c8a61034205cc40a881709aa207c3b0885b198a44348c28c391a9e067c63f92a52305067e150845311be164c8f18d4a82e712dc2be40838a6e122c29c86fd096e020c692831719c2136451a81a109aa32440cf86cf10b221843b0881922e213ec28f817301f22f1a0cfc605033e33ca18bc53707f20c5c1fc86250a6e147c25b897917b9020e041831d09aa1364514431d863a135425b851f0c4a25e45db431d89aa3242041c53719ce122c29c851f0dfa12dc0418ceb063a188c679902f033e3f8c364886110321364a608a34863b122c28f84b7063a33cc30284b726690c7629b8ce10d2e147c37e819f0f862dfc40486650d563f8c2828c190b3605442298c58833f180c2df859b19f1020e34b853719ce147c25b8625033e020c77c81a1062f1364524419f8a722c12041c53719ce122c28f86fd096e0c5c04186050b2616fc5864083862e180c312869711b6189403880831df2) (ReplayFast.packedGroup 6 0x194419591e511fa06ec97a4383955a0bbc34b898907060544293882d10d2493ca88830f0efe473c41fc9891762238c5a8454f85362d345d681d70a9e456c41f482d93122e5c7498b2c8a9f2d34656854f17590e0e55682ef0d2e00443518989299e147c0a8882d0d562564a67828f061a18cc371838292b3262433a8644905b0a3c18686330d2e26245cb88691846493c1038c3b29890e0e35d92010efe0e0c196844f113620b22b5cb4f0c4e32da177cc071886256434b801113122ebc3e88cab05de2d3c2968869249e27bc6228ca308be15a429b9421180115a635f91e505b615a42b5916329d931160a89543196d27be655852d144227bc4bc42ef853200443518989076a18cc186828f299e328c28f815110d2308c927820705de30ee2e9824b061e4fbc06483589857185c603cc890c4a32da5fdc52d0c891f7e2ca86a90fbd2f8e1c080f71d051f7e34b87de96ab05446514b498d7a38a259dc2092809218e2cb886296630cac98a82db03e20d6a40ec81d101e5012592c45d25cd27be65c93b91955254e29c845f1d3653fc2aa8dbe92a3149c2998c84929f4ba4919483d829620f24a5c52d17fd25262968c409133149c61f48718a6614b46434867a03e092a416cccf049520ae2b680b690130cac116949e900f50e41d4480597ea2cec9b48ba08feb070c9ba45eb8bd648d23e8d213002300443e3c3251e7a0c2460c827f0af6458c98b455f8526157a3cdc633223e4bd22bdcc190af5157e8b18e3f0abd1ce638d86871d8d1a162aa86848e67032c048472b8c663b92358c0ff01f627ba15bc38d1431004600882b70d6615a434f86e308ca159460d934324021ac428e9215086610243cd93050046138c1688e4a8d63064c0ae846d1ae117362aa94ff2866146215bcaad00221f444c485cd12a6325c6418c9d0c5214cc3d88c9b0d7a159460c8c1b202e480431b82931932358415b85ff0dfa1c0410495568b9b004429886b11a4a159490089890fa2185c3ce885b0b9a1f447ca8cc31ee62c922e6c9890e561734a3b86468e5747f456546b1802214d46b046178c52188c64645e3a94e2eb22f0c0f50a31173648384ff822a2f8222cc56523c90e3e297838d1242198c3328b3125ad0e16656952f17fd0e0e61588c885d7088480f82710e350a7e7728ca4853b18ac3118b52836726243ce94f910b614f48fe8c4480232b0456180110fa206cc5628739159906ce29786b31312328c6218cb708a218941fc829d0a7a13fc40287f3053e16640d988852a6e300214fccb50da61d3c1708fb4853b262490091e5196a30040d9c59905361ac44168d9b106e4f32008c7d10366320c6428451191230ec4c48011240214f464686231191004664784510a4632244a589491312322c2ca85ff0d52323431193c9164a1f0c43490471faa0bac01d838510121f1c14f829d0c6e004428285e10fb653720d9c3a50fa21fd430b81b30c9248043bf9315061e398c1c18ca719262ff4297829b29721ccc5a543838efe0cb4197830f0c924c5429283831936254c5fd829b183215ec8b18733169218cc18680cd13aa475412543838a4a480429e864908a20e0c66183f909fe201ca5c882911310e0e228838d0a4a1dfc19692010a7a192498a89892972087456683f90b2e13fc84e880504122cb414d86ab105906ce30b81b312aa324c6548ca50bfe1aa449094ad194106ce30b87d10a4a173464d8c9d193217fc35481b3262a2fec14d8dc7061e1ccca5c8b488367326c2cb83f9129e2544314863710ce50ac1c1838f106e20844158ecb0bc2178c0d9872b08b200443ed83b3084a1fbe0a8920e8e5714944c487ef110917364c484510e56330c65f859710e22f8c31b85cd262a52e46038b5505364d6c4974be38b2e0fe42928989110a50ac29e883723ca301c14d86b1105921c62cb8451071a26248f68871103a1a9435f87310536301a395c67508a21cac35e88708e570e343148989197a1654354872b12420a6c65793a1180919d62ff8aca8c2f1f446518c970a4a32dc30b8cb50c921dfc98a830f18020a6ca5c8f6e8c2f0fe43128451197226242cc86a90c2e18dc98a8c01053619d4414861d041252e45a7461787f218942928989110a185c29e883723ca20b414d8c00913324bc5aa486787f23d923facc43189230fc61e838d0a5e18a462383f91132219c90847ef905a14f414d91e517f51ce61fc8525071a114494e84b725a21fd43f78829100250ac5f184fe85d7165c4c48fd50e7218dc17582b690e30fe41c688710e323d92433c63710cd3f6e0a880871ef5219e43394589fab26241768867190d3efe186835c9f6b2ebc25b8b1d14413316354864493131b6c4c486dd19893e9604991b5008a12627cacc9d284a32e27c8c4d91d35262636f89890dba329a4c4c5651c223e42342d2c70cee1a14192871f06124c74417853513121452622d20118893e4e2b293429f231b8436e8c469bdf14dc6f74f8f85f646c27c5c1f928511cd6330866b0e693e2629e93769f0703f480e4f7f8c4a3e0a73bc6a30a7239da746c5371d193df63508635223d3de636f94b0924318a449048238b2a208a7bbc1d127693dd640e8827249e1e4c3d481b685fb117c3aa42198d2a0bf410c454d86120c949a3854c9ee72b3c585860116213dc635486ab154907be34886870d1a)) (q (ReplayFast.packedGroup 6 0x17d213dced3063e0a8436184490eee0b6408d94d7188907261848ed3063e0a8431985ed042e11240e441cf890e54bc0858c65180e111422584431276311c0f281cf125e15747049163064e310a0e7c44b0886311c08581a7016e458caa5832703f609ec6a481cf043d24be69a84450d2e31dc2c889ef0a3e14d443488d7144a28fc4078aad15922b144978ac098ef34d422284b713dd311e08594b90c9a02dc1948c4693df27bc9eb4c6f821652e431b864d21ee02dc1878c47834e4bd2603d52f18ca121c603893b116217b42fac6a71a6a17d2603cc070236168a2fad3f519d917b69f185ec8b47042c5f48c4502162fa422086c31696458caa581fb04f617d42d1821e988b11040858b4b22c6310e32687ae980f042c5f48449180d30fe08d8b4a9847370c3db4a579b9247ba11cc2391ca5121e7478c2327c6121c2f6ca57051e0c3431980170bda0334a244c3d896e2542243c4871d06121c7468d352a5e308c49d86a70db612dc3db8950839f168c0e74a098232009a43bc30d0bd9121e611952f127654342438e8f085e14f408593e30ae221748b1845f0a6e3a6c25b88771d120c3c28d8e7906b1121e7478c230d86042c9f18a091cfa1c0424384b5078a458c42e942318770b241ac4a5782160a3ca5c830d0c6621d432694a5291a0c7c97a4a0998462acc35184b70916282414794b90c66295c721948c92a333b44a88605151a272ca508ab6941334d4a97893b14124f5a611cc23176311745d84c23916654bc22283e71d36444a0e7c1f91f16058c0e74c07a5ea2fd60c581ae97d30ca41938b4a83930a3ca5c887525ea19340e48606916713544594bb189aa125a5d5c6a30d2a1bcc24a4b558d461b9422f8694969f076c3454b4d8d461184a2d4b4b88824e6a52bc63314ad0cce37f865c86630cc41994b2f9a6a4f5a199c333016d2c8e186824c94af0c3443a4a0999c6181443849ef900218144accad90a5e2b9a4a4c51f185621a243ac2471dda092a2f9c93909a621d2254c68f095217ca49dcad10c0a2c3247ccb231521179e49c887485a7179c08d82d313be48fa46fc119020922c645888d78c0a12fc57348c98d4e22662908541178521d61d48ec4907b259424c48398a620c62418cbb70c0a2fa2416cc9f0c0a345a402ca570c0a28a23fcc19b016d1f7e29993d08fa3479421e93148f6f4e546e847158aa24daa0fac31f03e91c4e25d8ae68caf1b6c36e8d4a8c2b1b7463b460f865202da2a7c6fd0925119e23392e68a93130c43a445185521512223c315293a15040a8844710f50af629184510ff24a3a14fc69713122a6432b82bd0a9e12dc2a48aad0c2a0a7c1da82f11d361e7c07b8fd10e2621a4296860e8e2718ac58d429f958a0c5434b89891b3e0a7c3148c868c2b0c5425b8cab1b3e328c5d782f11d361e7c75545499532195c15e854f0a722ab430a854919fa25422a4c4b70d2e26242a483b505e23a6c3cf886901ee18ac38a4549958a0c542a44615862a185429c8cfc8c2b328c2a4c5490a7a176a2a7ce5710b2215c3da8615062a544417881510a9e2d5230acc430c2a0ed44024615913224ec62345e389a63b122edc5391d1e134c30a42bd8cae2a643898aad0bb64d443ef829b062a1aac34b85e30fa20af22f1c29b062a1aac25d82bd0f42178a2edcaad0bb61edc400c5330a62320a3dbc3150d2e1edc4008c930a6a1f4443d88310a7a34ba3e8c7d110c9200634b8989053e1f463148c828f6f1a5c3db87a110ca531c3118a908f6f0a6c18a86ab057b1eb415e45db992e176c41c87b722ca1f42389c65715321c4c18a829b0e6d1f7e298852d19291f46a638bae8e272a6432b8e5710b21e8461e94c71741195e0088ad08c2f117c59745db82964de45aa45b18dfa19722a7c3151cae21643da8bab0bde4da463781d10a9e2d2a2b4c6232975153e10385d2870b130c7c142f1862a43d492788310a7a0bc4a8843838a821c4a178c14b25d90a7e0a88527053d0bbe07f90e2853f21a49278838841714c42938c9280771a641784011802200ec0d9c4d7253900ee56780110d4600ec18483250366082c35f91e5262a37442878ed2841700ec0088c2b064a1dfc0d9829f159221c44c486970f3a216c3d3883f04150a7e35185390d0a26d414f875502be00246a7429f864a0c2437185612a821c7c32b8358836706cc01d420b8d2e262494f8c0283670c9497a80110d4646ec60c88a280770bbc30b82ef0d2e26243e8803b04160ad48f2882d053e14b443487b10f3a493c2ed916503660e0c2b28bab036e329a1c1d1e50aca2d2a0d9c2b5053e14b44998c3f0ad206ca14fcc41169a0e145d68caf0b2a17fc0eb8f750b61082e01d87d105de1a5c0088989053e153c105852d10d2493c3ef829b0706238c5d5845f0a6e2a442cb82091d020bcc1f888de87072d2c29b83828fbf26245fe8b97165a117c29b9336841732841058bfe8a9f262461f8bf51742252422f84578a6e50820d9c6971882282426481a103650a7e1168011076a18cc61f8bab0fbe0a7a1c1c98916362d2c22f9420841720f42a7403b85de1a5c4c48aad07060cac8f293150efe14f431b882d02a2149c43487b11192200492788110cde19cc28182f300ee00ec47c8a91197a075c737403b8cde235c5a98b510416483c2ff928b08ae00ec2d8482da62a) (q (ReplayFast.packedGroup 6 0x3a3c3cdc939022a237a345c6dd0f8245143138a6c8473080411c8acb0d161e6c9be47839f3a1e0c2e3479b81ce18c4350830d13360b6c6038be90986311c97a879b0b1e1ca2565cc6301cd1c3e34b860314ee473456d447f9002180c23f44818896110c6c6423981ce0804631868b0c62120468082390032078c4ab423981ce080463193f11b86320c345848107021b6c08a8be90d2e2b2c30184cb093a08e2240c11b0896042c22180b70d4e1b6c0738c63022a18c434b85bf226216749f881d11b4a370c9ca828b0cba18dc2eb92b5190612049cb853d259e1c3c5128a3f178221ea240c4b70901320e40085310c063082631c59b1b3a1b142fa810b0896046c05b42398d2e08e442c91731cae199c3548b67225e2fb24ecc10b237a39442df448189024f5c5938b590bde03f48a089d889031a9c9eb93bd164d08e63f887c109022d62100c20101ce18c408a8239157230da11cc201088208e2530c1ff28863faa2d0c6310216171ca4391bc8473039c100810b047204646bb423981ce08042d08c8303a2112408a8a49021618c408d9163016e19741398ed3047129265248ae509922712524c4bb283908e69fa823916b24f5c53087a918c508e6632823916ba4f5c7fb8cec847331945248b67047129269eb8a49164d320e318810b0b8e17041d086c3823239422d0c0e70b363674100863123ae110408585a10892073c6fc83290d8618c4a5c828f061a3e7413d860704951b0e31891d70742481436181e31ece465a63bcb5d09762d62621c625152130fe31892891aae1702242c4850d292cbe26484cb158d2ae607281050096308a33ac4c512b5158e9d58084892b180c4ad8a8f27ee2ba2162d3ef049508060738631022a2cbc1628201188a0b2497a85630d1e12546bf85bb092d125607382d38232308a100c0e705a6045459782c513361a2c34b85630d1e1a44341859f04020c3c18f867501ca3a6c61f84948ceb039c2cf86830d221a2434786310d42042c6118a391885158e31892890b820e8c9f98dfb020a0b3e362845d17550b1659780e70c62045460382d30d161b1c350810b06e2241c3948ab9188e311497a82cf058a1a542ce859f04ce3b4c6e4867502363af42b14675a7ea19d22b1d4f30a3a1c042b1916306b1099e10d8267014e5122622d13710b92ae64cd8c451a024fb46228d0101ce0b4c597863106e24fd434586970b821a44341859d04020c3c18f83291b922ae2622c0e705a62cbc31883710b7e1a44341859d0b3e080418f83291b920c3c34193f50d161a5c55ccebd1572042ca79851d0e02158c42e9422965f039c3188115180e0b4c34586c70d4212dc278845d165e31146238d7f0236046463b848b0b76480c6998ef906d531de74684990a3e19d634b8acb0c0619d44ad4c47861e0d1c94a90f6988b18c435085c70b82122c3448d8728f52cbe362845d01ce18c44b486a10216266c08c8c2327e6310c245804f0b7646d49018d33165e45e488d8b4f05b1310e073863112d2042c611899b27e61a8434b85bf0d12167c72889650402341424c830f063e30fe28f8ab995722b2a61ec969021616fc347859f1e192b2e36d8ac115962b344978ac49573180c4ad8ab91b3e2bd2611c10b0b8e17041d18e5093df1a444f74c0780d63d542e34be99382180c4e6420185b207fca21828b04012cbe3188f67288652e40f149efa7e617024cdd18d02162606a5c956103e525862cf8c9092b7180c57f468ba9062b42169c6c701ce40bc902804f0b361b0c31886a1021617d408a82d312d21174a2d951d0652458c0e780d3019a1a2a169c6c30d420e9c1b884f11872098c1e182d3096925460888026925f18941fc895a920318a43118cf491634584a2047af8c5253223bbcefd0a39185e29a87028c2b189467645ed8bfe11e425d8ae883cf009400c81e684f710c432c84491ec60d62073c27b01ce11140e445a38b462c3213dc10b04f6039c2f645e78dc2185213dc0e70392045413d86170bce4bd4224811b035d185e0858651067a2d2a2f3c0e7022a179c5868ad913962bf4264852b165d179e2ff84790b46185c2f38981139919d64648af48c2f17fc3158a768be732ec3018d4684f709ec073810b0bdb2fa40e44435a5da10d418e45e78bfe14cc56d45a38bfe2c4a13dc0e704f60724224844105b6042c08d9163035e1eba243c20f0bfe0bf648089ca84f7080414580e7021630fc0e4c99b0cea266c56440e7822a0724073827b1da611142258443188e1ddc61c85f3021109ee13d8109039109eea978c6501ce0724222844b088624ec62386a7046e168c25b85e681cf072408484871ba20c7c07393e303124bd413d40e78392121c37386a31ba2039c76982a10d860bf40048695076a2584754877b0eee54d2243c11b090d168e69a823712a2102418ec45f0a6e0c72243c1c9021211742d185ed039254bc49d86a70d8634d4632810b021e185c8b1885d090e12dc08c810520361c041ac82c906b9121e0e4823727e2043ca9785a312761a9c69a8c65090e2544246851a8c2f117421783c525da30f425a44878b4634d4a978c65090e07222d1c4410892168c31981ce8beb192c8ff448792a2043c29b8616839f042c8b19549016d07260e78ed30392112c2218c470eee30e49f88c228393073c243952f039209ec49d88b10db6) (ReplayFast.packedGroup 6 0xa3c17bcb89053f1e2ca2440f381b603cc22a86a301ce1b1c14f82f70a3e46ea17bc0e708aa03cc06d82f70d5603cc00880db01ce1b1c3198455053e0c2c373881313121a8c34b94b9237618dc325885d0e5630ac4a492f503a21bbc87a830f0f521c446ef883085ef00443638633053e0c2c373881313121a5c6008c0512962ffc604862310d243d41da94b917fa18dca9140db85ee115490286310d46039c06d85390acd11ee18e8e9a81b7042c17b94a901e61154242920503a240bc1d183810c6225a4073869710e2036c23d4485890a2d1c3128b52890b189c3168c8c81b7166c4c4869710d21bbc92787a91bbe2a4458d8bb701b61b0422e8f6d174111ee4c48b2d239a2fe217bc0f3090a0bdc2998ac085ef26245648a6b11c62a0a14ec29d0ad503ce22a80e70d8e042c079863305ee14e423d8f9d12d22f042308c830c0b0b8c4cd447b81e60bdc30284550a7218cc23d86a302160ed414794b92272192c2258233039e00340d38d5b23b6064c2c88817247220d425b8c6f1a551e2e066824a85ef201407986331f3a40bc085830d051e52e4325864d2aba217412592f5268a0bdc3c548998d462c9241cd0c907aa3d2a416cc91030920160798455076a11ec3028c1315fa24ec57986ab098a2262395d4b90c962754066844c8e53136417140f388aa03cc29c88390c62481435180e70acf480ca3a85668beb08240438faa8bdf14cc2938c0c8acf1a8c3188539240640bc1d18969240a042ca54859b0d823a3c2ed8cfd187e17d47b492730aba193434692e12a3903ce41c902f07021a5c39480f3099613144f08a2d11ae293a079c83908aa40bc1d1863112d2166c08584511072042ca5480f3240a0744073880481e7115408594a901ce166c9f1920503a240bc1d1863112d21b0461f85f50c9a49e4079833f238a15142f782950e5503ce22e85370a2a146c5aa856701e51ca641c902f0702115408594a9184e319439484c515ae20b45394c3fa40a18c42cd94311ece078a613d02f074618c44b4859b02161142394c7291071114637384508e531154902902f0c62166c360845d09b21ca49f98baa8e5318c44b4810b1ed2463c3944baf8a4e336241cc60510720f5c34b8a3b94ea2c2456c88d78dba473241cc605107229d45848a8d0dba189c68e883d8a662b6241cc605182520b634b91cc900b2aac2318a948f171b9c902902f009e166c35086c10f151cae9eb8e571e622c9a22ac455240a40bc027810b0c62166c35080e70d821cac7ce830d051e52e4326955d2332092c61c934509f24dea3c5c37326f51d560c987548e5711542cd9205232630fa223cb1716022aec2238af6858b0b14123449581ce2a6222ac4950022181422a84bf098a509c684447b82161caa22ac49500221814073810b1dca1924a13862118361154a008f11183a30bc6138c1108f6309224ac83d092a20b441888391009125641e878b107a28ec72b88590f42125241ec93b107a321436d80e71926235c64b8c47175d324e60084bf1839321636d80e70c0a2a0c54c8ac3188f30ac597c2970e9920f641e830d165d304e0738aa2965f18cc08594b913360a3c3268c4706b20694a524a3b8db6039c3028a8315322b0c56682970c461d3244dc4cb097e28ea41ec93b0d4e1b6c41e8605090a2a345738b0914ea0a5c313874c907b2a0c2428ac9158629ac566941f11c51e2e46b8c8513811256242878b151912160738a990c0a2a8a169c6a10b761212100c6e10dba2d02065c0cb02e5045e8a78c1281cf039c10086e30d7e125422e86a1021618c44b482d30386045c35083a30b7643e208bc201067a0cec0858b4b01ce0804371849505a61afc11c9213022a2fa4597832b022d0b4e31882d284731174350810b0b3626a4a208238892b20f4100832b0929045e10086bf0e3a30640738631022e16fc2ce8115078e01ac2518f51150512561008c930d7e1c742b28d83022e115424a8a82822f045c41ec201021611fe19e8c1906764e6a08bc2010dc6039c0858631022e25a423f83a30d87511c36191f888ff046410086e301ce1a8408b845d0d7e44c431889690216259474184a323c9045e10093a11926080423f8ce126fa306419e810b067602dc05c80e70c621b1ca3b8d0106e23acc8aa8e2d107a255c014804d008604542788be901fa4044796900f07aa045a41ec2010676306419e86bf0dc6039c350810b009e078c51c830d108e39141508ceb1136547a23fc0e70402324c60c92890b3a0f1c347937d0d7e20f42ad939917d211fc18c483d81ce324c318820118321a8437191312512167475983c70d1e4df435f86c7021651dc7168565022a301c2788be902323d4407e896515824e3c8088ca107f232ba19dc33b0ca248ca11cc83d073608e241ec59b270a16fca96883c9927042c10094a901cd323e2b28dd2990f18d489c47159b8610cc38a4c858986132c56149d9804a27622a7c5c30b8e1a3c2a74b138c6a35d257fc6dd162d2bd65898b0f15b62bd457f8e0d15d127660118019232618d44ec4c1383fe09a41234b4d8d522e3a2f7cbbd182617bc627483d8d42042c2df86f10dfa20f2565c4d91b4508e62cd83a316990806100844504022b2c11c4c8399224c025e0c01507462f046114c63997a189c5a84bc192d21a8408585bf0d1e1a24341883c9597)))) (q (q (ReplayFast.packedGroup 6 0x1f7e34e93a88f471b843d1474d8e9a513a3d6d34726dd1e4e0c48dfc8eab149c5dd474da8a63a842628b6a8e6318cc4094435863a1024059810f08691cae1c5838914551c4e900832d03751c3e25f84cb14851a4e63293348a9300dc37086610cd61b7462f854914251a2e6328953119d080637086dd040237140438c5489cb139476246758a6633ca30ac29d21e24e02302c533175d180e07b8e8c8be7149c66445ed8a6214cc5dc45a38a624f922d0c533182113ae0728148892b14cc5174479873a44c2239c6930d0e48946a440df8ade234a01bc0370892037c220803688c74b8c69b4461861a18cc16241578616008c00a936f26ba08540ab80b681bf042c2bd80df01ce1b1c230860483df19fc0f7446181be0c34319828f29721cac08981ce88b709fc71f8dc681bf00dc06f810b088f11242bd42958dc21b7455d41b7867209fa09cc4331d120fba06fc0df088a00da06fc447006e0a5409c84b701be06dc68c8478852b037c0db85a281bf111c0db803708b612dc06f8139a9860e74743859f106644c206fc4b70d2e115406f8295070204e42ff8a3a852b1a5c36d8ec1027217fc5848ad9125e2bca09cc6db151e2c1c4718a7681bf34d406f81390529116e0db845501ce30d4230444f8dba347c25d8d40888f11cc2318473088e0c2437381b7006e116c31883af0a3e14ec2d081d127e631dc36d80e70d8e1a5c3e0886910f6203c24a8ed51c5e113c5484495892a113c27545a19996521c2d0869102b6382a275cbdf179d125661484bb183d11ce0db847327ea11e60738c350d162c5a239c0e7036e30d49fa8461a7ae1a2c56e862d14f1111e230844708c72c1425d8aee888f039c0db846108b631dc9fa8a4918ca1a5c23187c110f6111a231c037088251fc31881b70216118c08991630cba517c4af44639b9246ba223d3f50d8e38bc2238af50c72441c18a8a8115624fdc55a445b8bda1c4c22d4461836e4fd463280e7186a1a5c8b988590f824fd45938b5927ee2d7222dc47915f9115e298853319a91156299852d15ad114632685f6889f377c3d4869708c631dc377441989d63b021fbd41116da189c68941b7806e46940db42bf8a6214cc605429d8d82465a0e9c62715b906de0db81d30a6629b20e9c1d3107a0a7415f853315090afe355851f0dd6075c431847327a90a762998adc83a7039c2998a9a836f34d40db82950d5600dc073869714ea074c5328a790f3a21a414b859722ca1d343988fd314de113c4dd94210de60fda14ac0e714cd06de0db8295006e1a5c0e9879d053a45945468fd313950a7634b87c111c621644de910d05390a5614a8ded036e00dc15f841903a60a5c25b80e70d2e1e748b282af01ee0fdc3798e7c883312dc0738a85010e0fdc37992751b6d0fde351810b08ba0f0446d81ef02224b9a15fc037057e2c245488add15d60a5c07f838d1c650afe34b86dd0f3a459415f8a8711c62b9a15fc2bf298e2a3215fc4bb28260a762228a8a852b06dc78881d38dc21b741338abb064a1dfa0dbc03701be039c09c829d14fe25e44df41398dba1a5c37787bd0f261e74410916501ce12dc15f81d30dba29fc5518a9b03ae165c0db8139055a16d41598a97040e0a541c080f7061244f417f84971d821d5215fc0e714fe504c551429d8dba1a5c3ce87f303ca039c14e81d309d637b453f8aa31536075c0438fa2853b039c53f8aa315360e343fd42678db62bfa0e9c0e71539037e0738aa681b730143138b2c806f036c6d784611312115406d80370c66116c24a8ac10a662b3431281d30a72037a0e9c533092a0a5c3558ac703a640a45f441d3892a25a47ce89890216347425b8c3d0746254201bc0370a6611845604037853a115401b853908ae1184242898901bf1a5c3ce942122ca1a3c8ac8dde806f1184566846110e2115c14b848508aa0a74318896908a21aa44c4846f0d2e34743e0879d225e457425b87ad22ca03dc06f844f057e377c74d849703a200dc2068381236a332c611859f04ce3ca42f981d301f204444ed41d393121a5c3e187e903a60fdc20c937e8be703e40888a1888af118424a429d88a217fc230898908aa036c073869700220a7465b8c010be60a5c73a8c8922ba24bc227845719451146230898908aa036c0738697180632f45a88c63052e11443188c8b0a66180c25b912f01ee03e474d8a23194a30f41fc838102a5180e23080db191614cc0738c0318c6262468e445196a2300c4c48cb508a2147c431446181b636bc301845501b6039c085870f0c66185429c845b1f3a25a45e08461161e2a9456d8c830dba1aac312853317d2132c676461581b619d430180e712b62c3c5528adb0a5a1b7435586148e1f036c3ef83d70c062c3c36e870e8fbf036c41886ab0c06036c5878a7715b61b7431387de8d171a5c8b9868b10b120c630180e7154920160a58b6088ab036c402845526f9201606d8dae88ab11544c48495159a0a5c3a6862515811cae20582c48e2314c407f81d48acf527ca2f445b81b6072222ac0db1b5e036c9be80db01ce180c25f90d915491146601883f19690fde1fc83f708b503ce35191ba81b7042c073845501b603cc31a8f9d0b3651544b48e6708c21c4422885668e231a8c3638539190644e4171806b0141159e06d80f30b3618d42b394548ad703241254567861a) (q (ReplayFast.packedGroup 6 0x1b7c37086dd0dd20e044cb8ad513c22aba5b5c6e10dbe2bc455a89e1861254923b2c03704022ef4593855f8d2e1b3c42c855f0f811d4626284848dd33a3457b41d38d2e2d740e989e114f1074e374877d03a51a2e5638a6b0efa2b022b0c6450abf1b745484557a66a191c55084c51531153e3be8a84840311e429c8201061a18d442386890b810806345854f240a08022a7c53901a201b42bc806909d22daa1fece511995080634587330a7200dc3508f710c62480c145822d0ac2205c2748e8f1aba0ff42a780f70402157c2ab83810ec9158631886a10a7200dc36382e3014236a489887511f75157e2af856129551a2e902868a96d7040c24d468b8c621a8429c920316d613a440b842f28fe11ec345822d006e3a3c07b8103020239442e18381242630d43b2cba717ba46045708afb0eca29f25eec94b0bdd2e9e593875510aa2e9c5e38b2b17ba1d960a8876496d700dc36382e30bc646d466b8fbb16d643424a6c1a71299336e31a824e8bdf1b2c42c87a10bde191266bcfbb20ce42bc11889bb099629aa664cf5500da47cc067830b06b90c0631a86a124060c344c281a7035a0d240708dd90d220c02661c381132d21c64c48871266932fe0ca80b6997b1b0432f4cbba5a21fec5444cb98d8e11545028855098a2c122f7c5ef1fa21d5265ac2311f6d32be2998d54982312ec6084cad8d8a1a54655c2c90019329e61e8173014e088264fd39524a131666518e5096b7097462c8b5925a22d6c3128b7a94532d9c99a470f8e1e327c2618a28966f121425f8b5893cb27744f24a758a82245a178c605166e256417885a094871a9c36d92970c8a216453a8b331c25252e4a591411485145e29a851694eb29d43168ad8994b2c0c4e884bd15d9083e1079334994701f465148ad9ca23bfa317c62f1159328e08580791945083e662820e88d31afc234943a98db315c1fc8c6c9947001ca714c99948e0fe45194c9789b23a0a64ac431085e1c7a649c9cb122e2bf20bdd25102f61c721bcc1c306f128362648a0c92432ac455a8921155d323695494e4904305444104c8b8dc6072c1754653865a194a507c4c3141d322631980a7051209c4162443f8a66149c66f4287850e10fa642c0d9089915f6728857c94932be45768a491579320e71f91630b6131be5d9835898c702cc0ae4c5996b218b431392d119b92bfe686838d19d12ace23293b690e730ac7ca472f8d3221ca13ac27508b50816102872f15fd168e6bd85a286e72acc1b985a48be7058c8db871a88d311a425585a3a4e21c7212ec69716fe1b242d185310be6216212dc25d04b6422a610cc210a4614bc66d4c238cc6308a5b4c5310a4e2da2623d4810665288622590ec856f286c15b8a20987b33dc1234c2b985630f468a4c3f8aa234ba5a2cc59010e2d1261ec387071633c2615c3890716334a52dd3f10a391cd61078a5a84df1cd41374c29a13642cc1138fc08c2f1b9430b4c278a4e14b466b4c238d324f1a60fd47310f20c02227c6db089d304e29892fe9823130c5294c0d9a42298a605c0a5067d300e1e181ee943b28745148541143d2ff60be8678841712fc1058bfc980315742ac916296a72d4c58a4b899ea2435c7a78b8897ff3c6c78a83cf1f0a00045ff81671fb1119e8478467004d2ffe7f683cf1fdd28fe51f8b730982279a5fec8550e1d2fa605991ca97bf124c37e85c497a32f444e884c513912f4626584c716052db688d800d23b6467c9f74a078c62167c2e24a0595822b3ca748ad0940714cc59949d796da434246cc8d92319260629c913892bb174c80f94b892ab0a2c1a3821b1d7125360d68e3e90d7447c4354933940a280c4eb8a070c4e4d4a46cc8fd130116a64ae894d126623642d48954978341647d3822b20ed2ede85690ab079e3d1a5d9c0a7016206ba5d7c23b273d2e86016802b00012e2686b8f5296db40847a64b6b8b1e1d463a8904c96ab034c0364b5395be0fe457c45cd8a6a17325a3c0b52499082e97f84cb04152d0672891788be745142f947558a661d5259ec5330a4e2d6a59bc53318a12cb6011815c964b14c42938bc8963714c42938d02961f117c517836f0a3509be1378b7e960f1b843ce41538702054a57fc2770e352bd69648de895b703dc61b42bb8576307255dc6230c4a3042552c6e10c8d0bbe35582ee849b01f403c824c953b3e847a047738ee6178a54bc6272669293e319900a949305447024a438c4a2cf2185c7010dfe4ada182c30b20c20c146484a3b86160c124a9c6dd12a50c161538217227a0c140044a2f88be51749764a2d9d363b0407b83811ead2776313862513b90bbe14b82ee9447012c9774a1995ba3de457b4a138b3615124f0c62514d9276e2969334905715bc415499b879e3d324bcc52b0c8d0c1e303830692bf40547ad812120a9256e04382091f5d254e3138bd0929745045a0494985b653b20abc01b02ad24ee34e914489531b042544809864a20221c7c4bb071d07260e48f72850b1984142419383263e3a487c0111975238e0398f5c8a1f1a7494f42fb85f6143a46bc05323e1197e373937a8a533cf4a754417805e105a1ddc6290775054e299815284df197c13742ed8a520bb219bc0b1066d22161868bb290f709a448742858dd20a12200c1810801218e0628b36907f10947c048318a4a2212410c5252205) (ReplayFast.packedGroup 6 0x36c01980d5057e17b4084821d0e661a84318948705260a2c2e281ff00da1a242ce80ab125a0d2c6e4853504850c2e1ab86ff0b8d0afe10e86c701b600cc6e4873305b604241a982bf09e2104a15fc21d01aa036c2e180330d4237242ce859f05b604241a683530e6618c4149861700da090e20984a50232157a06ac6c701aa00cc2f684f122aa2f4c10e829317ea036c399841302360572117c22f0b51035615f81ab22aa08746dd803301aa0d4c1a583511a020e04a40873301b60ad401b86a10c620a2c30b857903fe233c88d84f703b60ebc2c0858b23ca425c85e861d1782090c81b42bf8ac2340410e803301b60a2c0ff82bf068602ac66542bf8c620e0406d80370d420d5c30b832b119e13dc22b8115006e127210ec03301b63b4c99e81f59a02281a019d2050065045e15089df0f6d00ce01980db043a045c0fa830b0c6a0c3412381f3057e281ca32430b85b618d4186824f188a2214aae8a0683eb0c340fa81dc822f18d435086e7130218d4186824f022e1a0caae80e0843b00cc06d830b0bda087419591e506d21ba210ec6a101b600cc18585ed0f2e18c43ba8cc9188a0d74380886b1a660d6c10e8ded056a00dc438861d20ba3c643cc8a0728c22f0425280dd176d1e669ca875d11d91e5e06d803303ba17b608a80da88a70b6c9928ed31ba24e540ad853708a621ac72893310f310c2e06d82db00660c2c8f285ed0e02036c374c4a310d517b63e8832b296a228c1ac430b8c621ba435080db05b61dd42f680330f2e20bc185421d9aca0872185c0370c3a319406d88ad061603dc36788590f4208bc99a8bbd251e313a438c48510e1187630e86a7169922b61d1811918b2332a435c45d1cfa219680d88de905f11ec3ccc4a318651e5e06d82db0dd231141ac82c901b51dd63738309063e37441ac8765831221aa374c0db05b60774019461d98ca2cf42d486448bdb10aca3f45a9964e252ca5089e4845f189c3168adc83bb3a3c49c88de83b30c7ca3241b5930a4bd2019c1d901b608bc0198635061a091c08a9487110a2ecc11040338d8e036c0ec822f022a13c4a43821f1bda042401b85a71f5a23740008ffb1ffe400401981b504a602fc14187990f2e1dd491d81dd1e2e4ae2117c6c5061208bc31a824f022f3b4c10b863505620c24992831f05421a8408b931b193e22b404594d725e908be3628dd11da60c2418f8e1505b64e542328b9318de086a0ecc63103b2036c35085c50d12167c2f6822f061a091c89c94650b1a0d62117c0db0232036c08a822e8abf01440138bff0b5108be2af81d90d42036c2f693a1021217142ce859f006e37b4225806d00a2009c117896b26a623422afc6a10abe036a2f6c3090c2e1eda0fac2db206107662258df913aa036c9d086a10c62157c5e991551a0237b42b081f5043e058408a8f5503b2163c476456181b64e8431886a10abe0e0401b82db19ce13dc22b849d893a1aa436488590fe2515a24ec49d1a361d945f644f78d4e476442c87f116b5076601b8fad11ba40047968ffb1ffe030c0ec84f7230229f22afc6170a6a1c541848d3285df045448342bf861a093c4c2835c83eb480c6e881f5034e54820e9d4c91509064e14d82f281b7074c15f92050326036c68780370d962164569893b15d50afe06d9205032618c435086c7179e2ee415f830d13aa23245d48bcb0c2e2f2454885570c4a0fe44d08bd4857f064c06d8bb90bda48146878037163e18b42b041d383a6174c103830d006e48140c980db1a1e1b2442c91ad0c621a845758ad30dba18944ed8ae915ca166430b861d07f22b8a0e9c2bf240a064c06d8d0f15a614cc01b8ad30d92216434b81d305de2b944a98aea85df24ec5b841d3806e1b2442c8b5910b61a5c0e942bf8326036c2f68bb9152218942af40db832600dc17782bf0dd220bc25f80db13aa23244c48865040123262248df9226121965fc86251809036e41784bb097e064c17782bf006e1b1c06d885510ca112422289290af61b82432cbe10aae302206dc0db088a2d72417c6e903260bbc15f93d28fc703fc3b2d1eb27221b22374c2ef0dd212fc25d8b97088a2e72374c2ef17322a443128193057e157a177c2ef0dd22a443128a848e6f00dc99a455f806e157a374c2ef006e064c37487370bda157a39bc4bb15151ba617786ab0c6200dc35086e90d9221643f88445150a2a0c1c38cbb0a6a480c61f46e9897e111454146e190aa2c122abcd831832112c40442ef806e0bba100c0ff1bd1074e3ce88650dba341c68f868518bd064e23c819281a303441274193806e064c10092051ee21b2c42c868b098a074c2ab468b958224ec56641d3a40a3dc401b86cb032621643d081d313aa3f4407b868b1fa6270caae8c968d17074c0c98201006e48147b886cb052e218440c8cb1033a4bd418787368403080401b8aa115ae1aac365885912762c020c9c20108aa074c01b86a123822a2c53f8a850d9e1aac4308bc3103214f4658819d0ba60ed497a8a890326232454a882f08ba1af464541d38402074c01b8631240a3dc422a86970d96216437084c513121a2a370cb5d16d61f020e9c765006e48147b886c910b2074c536893b14f1074e01b92051ee21b2442c876503a6155e54d893b154d074e1008765006e48147b886c910b2074c3d08fd101ee1f8c31884550aae))) (q (ReplayFast.packedGroup 6 0xbc48f2853d022a324a178c03303a6338c07982011a6a2adc5528aa284031b1c0dbc3251e7a0c2435e8c190af606dc2a6916305c606a41ac41d38aae03ce01b80f306320bc40198d19161a2b841338b05162e0d341db89db1c0237a4264838101ee325c4e940f384020c6417881d3070a03cc6328ae10c520e3a079c53901e50e3e2998af4870b080418c82f1069b115c5708aef162e03fc4ff83bb0eb6209a100c31905e200cc67983b70cae19d457a86570402345a18cc385252e21643da82f103a600cc36385d313aa081c1a6846305c6114c18c8413076a0e3c3148434882711ec209431986320ed494b88590f6a1e8424a928f1c4203e49604495942231c453a8c6688a708542294463a31a07cc89b80c923bd114e18f8dd125ea44dc3c9434d870a0d341c7c45510a90d361c7834d03a6174c1038385252e21643da82f10c52104c1da8435955e4ec456a4413a52e21643d086a715a6529c490438f869a074c2e98207070a4a5c42c87b505e200cc6718855086a0ed41c78c51276233621c7c62516110d360e983850d4e1b6c178838f0d4646ec28f834d0c8a188c3148adc869b074c17883850ba6113c1c786a32376147c1da8215252e218440c885721ea1a9c36d86450066118c56c88fd0c4a30bc6938541293a104c1878cb7069a4bd21c7c6a70db64fd422986450c460e3a229d3f50d4e1b6c01984350c89113e16d831f03e510d62318d0b133e2faa1c2d29710b21e8417881d3061a18cc2e989d5011e10d42278453070a204c1da8679155e054456a43858d4e12545698385155d125650594a71455114e22981d305e24a5c42d88590d2e18a423d83b51276286223dc62927d62152229c1d305e2174c4ea8435089e023c319830d00660c6440983b50cf22adc0a88af286332564905918114220c6462e444f8d8e085422782e3063e374497a9217031206b46fe80151bb210ac0af91bb0aa619f428a444fa31a069c2218dfc886b23f42e981ab25ea09c424042f185e22a521a1c0a706850e3e5808add071e2baa1a1cc0b06b10bc601b81d305e22a4494b834310bd0d360d28b4a86870c34319828f252a15a2178c03700662efc62194e883a7074c1788343069a039c9a78a7c86af0a146118644869b2a541a1c2f103a60d0c0738b3514da18a4a74434383a60bc453280e7150a4a5c42c86db14050bc60198b0d03a600cc07386a70db634d441e864483a700dc17880330d2e0d0c69a844f0db64a5c42c81d30db629cc536897914cd0d0e21a844e85e300cc1788357089d0bc61a1844f1a6a1a9c94b834d08a6216442b8381103e290c74782f101ee16bc338853321c62a121a1c47b15de29f45868ae115562a541c683431fae16da23dd3eb1485114e29c86a70db613a4760849b01ee17ba1a6c8171f120d320e9cb3503a62a2a227ca7d161a4d3c54a443595fa2b642958a42882713142bb4369810e2f1a1abcd35252e21643d086db06ae0da431d8a0315090da64dd8a651fa6299a1a6c1ab0a721a8c1a64357a52e21643d088550b4212547e98d10869b0c24901865b06b10d0e53e8b0d21fa2a52177c0d3289108be8d39218841f0c248b18d5f06a9082e0228ca683ff117426c8f0c822f0e0489840db8d121712019c03308f217b408b81ff068e036c18f8327006600dc31888c9051e4d1417741ff81b6045c01983270652328c5a54117806611e4902820b0066036c08b84590a761b8c3508631089215ec1a18d871945045e1058117069a113c9fa8033006e23244ea8c77041d045e10593f501b61a841ab81ff0b364a3431081170a921cda0ffc3570066036c01b822f23ca2324a43833b13aa086c25181fe845f0d5c10593f50066036c01b86a10c62332c464948706861a444ea822f12aa1dd21abc35709c200ca1abc20b27ea00dc1a6928d1e06188499a434d81b60b6c1a1c6311996521c53080aa85df042490688dd2011082e222803381b6035498a8659240a18c410580db01aa4c5419586e3006612dc35086c705de17b4445877509da21ac18587011d060d6407b823723e6067491a8b89068613244e0434399423104a518bac8417036c9d080d584160a3c06a4301898a0c02185c119057d035601980d5043a00dc65c43018996294a15fc3a307362d02121c47b1d363b041b7843481ab035406d81150a7200cc25b886a8417082c01984b701b617b4121886b0e0231141ae8c4510d61c0461d42438bda036c0ee820a843b1d445ae420b81aa18d418682470066036c3638115120e082c31a86a1061a185ca359487110a51940068f7c841718d4186824f063e0d54180835881ab1b1c06d803305de036c0198b37096e00dc08a87150e1e2154105880080674814019828f01aa00cc06d86a10c620a4c10e86e3065647943e89131199621ec1d186910b3e02ac4aa83531b0e21440cc862f190508762f68033052601b431880d501b600dc3508243043a08bc28f80a1125a36a415f422f845e1a4a15fc0370bda00cc06d80d50c62090c10e830b06ae0e8c1cd86f50e0221ac3ae81190c5e2d02117cb670d4e08ba121c6310d420d1c1a6952517ca339c00687030a3e090c15f86a714510afe1178b7e84870d34229421d86123744a92939481ab00cc147803700661ccc10e94810bda1b1c06a84f103ff042485490731f9e405411588dc81ab) (q (ReplayFast.packedGroup 6 0x3ac2f544ab85ae035c82280cd1f4e02942558167257640b2255c0d72106411456384af0aea421216bc4a520fe0ba484482d70873128c37442d78e76474c1d994dd06be4c3c84041cd81a63d0402980cd1f4e00ac03880d7208a036483c80a50146396472e811f024e048442290831ffa039425284a320fe1ba48428181095610e439d876b23a6218c3998d59076641ec83b907d06be0b5c0e6804d004d12ae0698f4101ae41140939083023e04847fe84a501ca38748d142e99036420c43880d7208a06040668fa701a63d0421480d920f2206c84184ab00a6489c31b922905d212948d142e9894a0ba483f481b895641f406c907904b2034c7a08053019a3e9c015807101ae411405c83d904221cec42b90850852060440d485781a603347d380d7208a12ac83e8f4100560f64108885710d7059c81648578e7a1d2439d84ab20fa036483c80d31e82014c0668fa7005601c406b90450172215c431907b01da022420894db210102260448227221e41da42bc427084641fc11f90808957036483c825901a63d0402980cd1f4e00ac03880d7208a02e472c8e5d10ae41fc213886b21060f4c108873b0e86474c431881b23f641ec0c0817d210a40b4168923120b10b4607680d301ae028c2558dc10d8a0b4439b8a38895703b405184b109560ecc1af896490d7035c822886b030221c6251908490d7215c83f842701b241e412c80d31e82014c0668fa7005601c406b904501720294913876b11ae391c08f88451ffa046470e485f82de3ff242bc4a5095e034c7a080d7208a420c06c907904b2014c0668fa700e202e48428575085206040a7816709e64e548164845a08a3d0409091cb1ff920d66fa8df30e05058e0b18c46904716b41aa47f9867602da358c6b1143603e45d447d9950e03e44e24753969e003236ccbfd0db11a6e34d8a4c8d5f52243814383864a52e4218945e862b1abc18a83828bdf14b407c8fd3034217ba0ccc33b0fa2479417585f3033206fc97a8dfd13a91c96905846108e91c2606787d88d9b10bc3fc46418d52208c3d345dd83424b122e1c0171e650ee603a8d6885d335641dc90c50bba41f2114c5c3165107f683490b104623ef20edc0371089038e0798b52803f006400f86e70dc64eb407181fd001a076c8cf8b47248209e46c641fd8032008c01283f11f621d4c39283cd0c79038e00c93ad01421b9c5568019275a009442b81fd0e0e1b943448681106a0d1c07181db0452190438491490ea60ba42fc85d5051e1b341048b50906b00649d686f50dca1b8c37886e70046007c012865d203e1c2454c8acd15a22b14104831514d61904125919f28e2356c90f883483fb1bc4951949703f9215e00c93ad0c79214600f8c0308cd1e1e37787870c891fc63d087f110a1115e3f887a11fe614c422b41f3902e07ca428c2af0ce62c7241ec62704124244947482f81ce2cd2410c03710a9205e17181a925e9204e0f081df004d1ebe5d0805c89c30c5427088f50f5d20062878c0c8fd72dd40438cd486d30da459547898c6221fa0e0c1c10f111ebe531831514290b0e97a830d0ad5032606493ee83df4a242ce93f0838f09dc0e38723058607ba3ccc05700ee107c9164797809e0124a42464b8c9617f23c9c0e706ad1e0e01b86a70c89106e314838d1f360744a5c85d313aa18dc1038081280a39c420d43bb8a4a0eea3bac69d16c51d76a1a875b83a203ca3a8c0370d951cde25584b103851cce05f8e368e5748649f847158c661c5238fc53113891c560a680d100d91c4e02980571e911ba683f842521091a4e08c91bc80a301442e246798c6a167c0ef85c48ad715ac16245f1a2c6252225ecbdb16522f145d28a9117de208208bc69d0f861fdc2f884bd24f6074408b46759bf64aba338c63129863dac4b489608c5f16fc2e0804f1e1d01460288e508c3b1a643d745efa2ce05e22f6c0ff15d9170e07f8b728b6f270c1c689c48ac315844dd42d7893e0b5a2d7c0f913cd16b6125824f037e07622d4c6ff06b9162e2ca872e8b0337f41254579839630f22bbc533184d15a629389c68ac3075c4de455fa6a627f22a9c07d00f2092a2a4c0b101661952287cc11185914064b284f7804a4dc2270ca0d141e316a24ec1e501e511ee2a0847b0a0108062e9820113a912560f98fb925e911ee0b28e9c88c7008c0af4461806e118c23080f303a21fac31187ab1829118e5428461806e14cc31480f303a20d5a105c20b2909115e07f82b30b5a4f620bdc3350d7e0a84996845702f63a0a22bc6a3066a1afc150845d265a1c044a7445598862efa137c0ff04dd0ade39582b688a737a4330866d21c510d638f858706b5105e29b8b0e882714dc51743bb8dba24ba1dbcd8b205d0e3e389877e870b18d43c1434d9572042210cd27d04310c66147846084731b0411c42fb87b6105a178c45d26310ac659693f081e700dc0794295897e1f8a0e9c6a3267d03ce07981d313aa23f4066857a84030c9410a92f52a8232546fe41d381e600cc17881d3040254bc69a82b108aa0a5417d934f0a1e29da17dccc5151d0ac68f293150d7e0c249928ed31ba206641588e3f05f64ca40af86f9191d080607993a103a7074c17880f3006608041a68d3508aa0c621a6c0f30066074c1008bbd1a6a2a045528a7e86334d3c5348aa514cd0bc6079803303a6) (ReplayFast.packedGroup 6 0xc7fe908320fa11dc84383d7029e41fc1f285b10936326a0a7c8c30b9e190a074c0031ffa557405e40bfa642218c3ca40bd82de3e9a04ac0bd01822a747d3405b80b6411405f8081825e3e9a02dc02b00b653647d3405b80b63cfc040805b1e8202ec2528f41012a41f402d8003023e41fc8d187af0e76474c21c8d58812b025402dc05b1f4e02fe01594d880b7000c7fe80e900063ff405c80bf1e82047c841814f20fe0f4c63987410f9a1cf43e2873b23a60fc402d908500063ff4288911b20fa11dc1b0924b260e133c1ca84270bfe19020a7c3f1017e016c842814f047e40b20a7c00302d63ff205fc43320fe02fc84180031ffa047c015813100ce010c83e8e83111902fe83f908300063ff408f83c9017e41f484384770262053c84294e10fae1f340b584cf205a039ca39414f8b0e449a02dcf41017642040018ffd1e8200b408f802b0856016c22683c900ba1cec8e98e89210641f4a70843320fd016e2b9908300063ff47a0802d023e016c3a087cd1d123bcc83e409baac6017204ac3e7086610ac04a87792089025683f842b0056053c04d8f4107da53542269085012a023a04dc14f20fe000c7fe805901361cec8e9816f1f4e534caae851120fa468c1af409b8182000c7fe802d20fe047c04d805c829f000c01a8ffc817f0dbc02183e925850256212842b0ae601fc001811f0056020409790450b1e06247b1908304a202fc04a818720f609c488280ed20ee41e4113815d05ca0cc42e58f4107a61ebc39d926d23a6351495c40bfa10601c4215807f029e02fc83c81f1220a422483d870d107e3a2483e414f884a015c916814f245213cca70911b20f904be001885e820f000c7fe818f032a411401ac1652059000e083800302ce178c072810720fa00d484192f31e820f640974167820e41f401a9083000615cc08f87410f9a178c9798f4107b2134408380030bc6039481280f2825f047c17a410d80620842083c10709220732083c10720fe00d4841918f1e820f4c8c78f412aba3e9c026811f18e61d043e6810d08de4bc2086c0352106000c2b9811f0999041e07288bd09124464360804d1cba24941d78365076d00d600184dd0955000e01a8003021a4fc2001c2f120fa08d41e4803500564204072820d1e82000c841812f210e041c022804b091e3e9a001c00309d63e9a001d087021600ac01a820d05e212dc11a83ef1e8241f484083630792047c63980bb08221cec3a592870f92088c2d385ab20b2012c89192ef208a41dc0b38227000640b483c9089032209b420344eb808a00d4978448fa0b216ac1c9443b8822023e0478fa687973d0408f806086cb042c8434235846a0d9401a938886cb08d401a812f09e10d7e3748d58846b00d436b9083179603dc01a86d72106396c1af83650e9a00ac3b891f520b208d47d34365a10600d436b8907025246321afc90727ea4e8c27f42f598e622d47d342f1806a073607288bc806b047c01581cd20fa0bd48408363006a314c2269445210a30cc17881412346136460c8a1c85e3421483f846f023e420c1e5843b05e2411201ac1cd05ea42041e4907d06c611bc08f890d1f4e00d420883910f961f3c8e9874529ba31cc83f83e51e810bd6015842b089a0bd426a908285eb00ac215844d039a11bc25b8ec11e0a4524011835f121a3e9c83f84b70792047c1f7813d208a10ec17a9084839b3a240e683e91e8200ac4ba907f091e420c0269081023e048c5bc8fa6839b00ac4ba907f091e420c026811f27c63594904908116f23e9c09180691e81048e1e98365083e4a0c639411f8056047c0919045031606bc27581cd1e82420c0928ffd023e03946cc44fd8cb241e2275c123208a00ac08f858f17e9073608f8db9024641142758587210a420c08f828120fa07341f2908720fe53843e987c5027a23547fe94b320b113ae0919127208912ae269810886eb220428042e984e6086a16bc4a520fd073608f82d68247047c0e68f411b7207347a0802b2106048c1068ffc85af00ac03641cd824e420c25281211ffa039408f81cd205a041402281671f4d0736093908309461ba40e69085030204847fe80e50182014c08f802b00f606443ee81731f4e01c40d09395221e13cc83b814f04be175c84441cd839a3e9c16b82a102ce372481642d7839a3e9c08f947310d507360908ffd008a3cd2074c16f208902e60b5902c805703340698fa71e8207344f980d31e82035c82280cd1f4e00ac1e48089210605bc7fe80b901d241f4168c3db210d03a6247836d009a0e9a05ccf4120fe026e1ea908681130f74843402b8e7a1d2439d91d324da034c7a080cd1f4e00ac06b904501b241e405c8e591cba03a404d809d030205fc0be908520f640b46e4896301da536c172907701124204774841120b241f416880eb895e41fa074c0d7208a03347d3885f05ae034c074813901b241e40668fa701a63d041749089039a1cf43a480e906ea03ac16b876b00a6035c82280b9138213ac25590771c6e1ba417ac16705ea40b2255c0a924923a249948ec120fa13f431a8eb286eb1d2c86d8223044e416470c907681d70dd4174930f211103a639e874901a63d040668fa701b241e4840956320fe03a41ef907d082237841c990db0446089c2d39059144641da074d0812ac641fc17490891cb23974255802301d2))))) (q (q (q (ReplayFast.packedGroup 6 0x3d0c0d394a4822f18fc08b894d274208b208bc6e30c621a8421a858d0689041e299862d0f3903b60768fc707a63c92076c3d107ba3c82075d513146503a61919268818f1a849e140bd837e470a05cca7f14ce075c55140ad9d162c32055d03b1c81026e2b089ca812f14c43f1409581f603e45cd408f8d42321a046c1d10f25022601b8b6e81030cd41508ee080ff1a3c2dd849880cb0ddc25a4061a3ae016e94686b5009e2cfa014c28f0c660c3419587d123ca1afc19d92f5031e06642c0401b94f62c5455e903b28de2a4a001c05b053a00f400d854b0d420f2415a81190142000c03f808900ca039c4ec8b110baa023c549808d1f523c7c7db81f701024784013873b0052012c0308c37000203f4576408f80b6046401e807f00ca276440986c5037e087c8a8931a811b016c00d806501ce000c15a85a7079202347a281f70f021fb4305408d80ca039c2d383c926c9020636284ad03850196044805b00060ad400d83c91e9a02040328fba8113006c050803d00fe046436286a1008e3944589919303c6511c0e1944d095a46d41f7408180363d3401e807f0b4e0f240df92cb0d263eec861839303de433a03fc05b00060ad400d83c900fa01e40858fbb1e9a019684c893d18c1016e01e801b079206f402d85c907821854389806500f601f403c807f02163eec7a69099219e432c81c80bb2a2e107c91482d5217e060c52840658d42016c2cd803d037a185400d80a1288246f4817405b807a4c3489580ad037a1a4c944803d037a45342dc94430cb900f689883a11996152c01988c71ca211e45768b15088a2c0c56f852f0c4a1b7454981170222274201ac30d19b5006e01e80330a9644c4665847907420fac00d8e510232044407282e308ea11146529006803700f431880330a9601f400d807902162c8c01a88eb026e483201ec03d0082016c72883e92511016e0208f86807b0104069811100c900d62e385c1074205540518e508057029c13689ec800700d4040800307be41f2001c0350792000c7fe80891e8200b4015873d079500ae0018ffd007a420c23b811f01123d0402d908106c600d401683c9210e0bec82c802b0f8a0e4420893ef1f4d00f601a83e3010100d60448f41007a41f41688081094a00f483e8081006a411402d908100063ff408f802b21063a0c23b8a1b096602342088fa718a61b5464e80c901e5023608f8003007a3a0c7fe907d210611dc50d80890222044c02d9081011a421421083631e8200b41c887cb0f920ffc1f084f302be40b2046c4af010100f60409119085a421c085836d00063ff40448f41005a00d4822805b210201dc08f802b031612bc252803d0372421436b82510842023483d8187011e07c483c80c311ad023e83d9085010244d484494310e421c342cd80ab198e1184487408d810210b4843810b006a411402d802b0bae477c8d08acc811302041f28035208a016c0018ffd0262449c91c8dc31f4e4e5405c4081a0fe00d4822805b2102000c7fe811f010215cc2c785870b1a420c8428089011a04c47a0812307a63e9ca6e955d0fae41f43e68eee811b016c84080031ffa51cc73e8dc3205a13ec1094089806a41140408587022a000c2c7858d1ffa39f4a1e8887064e1202040c035208a062c02d908120fe000c7fe811f0056449c0d78f41026a420c09183d31f4e5374aae87d720fa1f3423b84cf27de03ca02ec43d123500e62c39444806b00d40c0805b2102000c7fe811f01d241f401c8081011202341e483ed07c63d0483f80c100ba1dac3cc408d80063ff405e808901d2023c83f808d25f6468a047c4a50111023604080350302016c840809526c61e62044c0031ffa0594816808909e64e52044d08300b6420401a80e920fa01dc2108181010203b47a0836308022034984843b07fd020604b80031ffa03a483e803900b6420408f80811e82022404684a520fe468c04d408d9e8241f401a819d00063ff408f9083029215d423b83d9143e3c4c50d408980063ff4074907d0072016c84080350842047c1e4805d0e761d048e987cd1ab241fc1f190830aea3bba040c08120f2022483b825f0cb24222044c08120f2000c7fe816f047a3e9a040c02b04ae094c12c907b20ee422403e85d6807b0f741ea82d7210500d6842805b210200d420f80ea806b21c4841803501123d040a78080806b023c84480c720f605fc4389083210a016c840807700063ff401580351e8200b4060816704c2041c76e4035811e4224063907b210a000c7fe802b011a04bc01e82611dba065401a412fa10a015c075408d818a13f201ed085011e422421e80c720f605fc02d908100ee000c7fe802b0f6647ec0978fa700f200f40b2808d205a088c0ca80b704da0a0c83c416780a6059a047c08f0101059e8d48210811f023caae907c811f031c83d826502fe21c4841805b210201dc0018ffd01da3d040b7808e829f0f247d040ed80a60f6406091a90219031e4389083210a067402d908100063ff4015819b085e3bdc83b80e920fa00e423b8363018e3d040a4805307b20304086873b0e7a1dac3e487c5072210447d380791ab642241dc840502fa13cc816889f01da0cc46bd40c780063ff4842814f2112031c05e414f800603a4842819b005610bc77b8871033a053c6ae807b00f223b20a7d07704be016c84086130c6e) (q (ReplayFast.packedGroup 6 0x7445608989039a2b4456680370c4a076431a913b0a3e076e34b878683b300dc18481d115061eac54c93151c3236420e6cacf006e2b3c94b88590d162a0a0dccacf01e6074456085a708c200440738ad10d4e4b542cb8acc835b039c94b41a5a622057a02dc05b1f3a23f431a8183089235dca5c84311f3a23f431a856702af0054218828f061a4bd40ab921710cd060ea5c84311aca4f8c42e80f525ea1e3c1c1833e80b7236431a902f0b36060c17186b50a1645b402d418391b2060c1708b02830723f40c181ad295252e431b81a525ea0c3c0ed8b04834b0694aa541ad83061b1c0dc81ad051e52e41c281e108623e7447e830d0c6a4dcca2483191aee09cc01180b709f24c3c0d2884725ea14ec36689370eed06b67ce88d90d8e18d42248817035a03d20dccf9d051e23f431a8671289203d40f981ad87061e3c8ce4199806e4a5a0c8d3f5052a2b920c1c6c702ff0b8c46c417d8b323dfa0b3c06b0e29058e312891c82ab0134898414f9676454ca3e412f863e023a091cec10e5a3a3207ac30d051e0a7a076cef1079e3b8a048c0ed0d0a155429a80f5014a02442e640f5825e03b605985550d0a14d421b85e081d700dc58840bf8b2e1cba05ad5092336091a048c2b101e9003e3508631001e185c6e1830d088651fa015c02b084210a4870402ba1be108c873400f926202d45a9863110fe02d409180ed0056003c048817d021211d479540918c6221fc05a81230056003c048817d021211d47f840918056111409180b5012203b4318887f0e4e02fc075800f0d420484093814f19522ed40be8109193a40444b98589240631220a7c3d502fa042480884a5201903ae21f8a2714be28cc52389fb14c60f6c1ee8625082a1f943f087f3101e1fec6f28a41162208e42ed40bf812218c443f80b5024611140079427017e41240758a2707b60f548608ce1218d03ae090834d200902fe091802b029d02460bf800f0c6221fc05f905301da3d6422580b502460b8c0488f9d25ea076418c409181223f340758121024e404c25590ea817f03b401580bf001e048c0b181551e5d058e79d8165272a3ce205fc123016a059c015800f017e048482b9395204e03e44fb40bf801e02fc7fa81230056055205fc123016a059c0bf80ed0c7a112c09380bf0a7216240849014817f18c435083af24060d046c3830d00a601dc048816303062d9467d8cdf18ae082461483fb017e424a0c1c05300ee060c6988b9107e6021c61480bf1f65060e63683f912b62df20bfc0ed0c6221fc05a81230056003c7a6904d219e059c09081552011059e64c8a5e82ab05f408440b58246003c3188033016a463418692f5051e0b8c9b985ac829f479417140b58886112c05a812f9012360a05ac033024619d40a78155186a11140768037024600ac007812f02fe02d42c8895f0a3e132c387848510a902d6019827d19ce074401b84b70d9221643d08167016905fe007817d8a7238ea097c14f02aa30d4222803303a2048c01585db006e304c0be870f025e28920bec0370d9224cc42c87a11bbe2c9c2af4155829e00ac2ed8154816b00dc05a800105660da20aac6310b3605248178033088a46420a7c44501da00dc31e8033024618c435081550b3640bc0a49441020a053a0aac4450c6200cc05e8ed301da048c007867502aa18c41b8803304fa00dc31e86a11bf6464c44e81611b4a1b1434a85bb17fe1ac47f0416784ba2d6407e8b2682ab048c01986751d1d053e74793ae825f277442a412389ba18c409181490056111400c812e829351e42e04123888a18c4015800f0b2214e42258957029216fc680812303c50526222802b0b3a04be2cd8da5272d048e47e94b90bae4bd2076c4450056003c31886a101da048c2e091310d121a4434180431b5614e4274859082471114020844b00d103b62228a21050244c206ac6271041023e1508c9e8057156c06a808f025e14f409180371802003c2ac802b2616517c43e8b67088a00cc8c983c70c62112c350857f240651d41b389311bfe02442c1814921aa28141ad84bf01da49d43f54149968a312c0768fce825f24c406a86a10c62023c015857f2406048c29e8b1124ee12f42c18b150b3204bc30c8837107645943f48abd087e4a3c3c280f703a22b7c73e9131198608a2097c599157a08245b287ef16f900ae2ac855d0c62166c3608e090c9a00ac32e408f889615642ae8e450c621a842bf808e81ab24c42ad8445014601f418c8013003a078c06a88c68247048c31b86310cba004c00e812f25624812097c9310ab6004c00e812f256200ca097c9ab137218e44d84123980218dc98540b5a52e21643d082b30eaa2c9c42a408f861a1abc77b82c4801f18c42c686a110fe003c37a8345011d003e31886a1223e02d400794950cb9023e0d5834f0c621c04221844b011e1a840d3835111b2480c32e8123045a02dc13b8dfb113a1f72091c8d90c62227442681bd28863e5caa5408f811e18c42c78eac823f16742e2408f8356023a08bc69d0775023e047834b06a202d2047c1170066023a08bc349069e02d635086310c2e110c2c686ae811f11140d6806d240a2c4408b80b50b1a02840478ded162a2c6453d863903f902d69028117035a2c440d386371e86047c05a8273041e174c58a8a9313a229ec55e859901f220f208fd205022e) (ReplayFast.packedGroup 6 0x33fc02386fd025e058414785ad10ea4bd45d9925480871174351803500061b146348008806b0454004804300ca002408a845d0de6000c03580a1006a54a4163951d093100d6004811508ba1bcc02180030092008c03580250d121bc437386c5061a17f46a9901f1be2092c24c89410069012602480658d121b1405490ed01420b2c32540499e120464035803480871bcc22e83c300861294249404388ba00243798cff00060ea2004c1150012010c26a845d10ca002402184d5000608dc362830d08ba1a8c37e86f30a7214dc24891f9008a05ec51d80490b4a444c0324049a22622ca021c4d5000608dc362830d08ba1a8ca0c80e317620b3c37e86f3073e046412688990545002622e86a30012010c02484991d1a1bcc4d4812f12b90126021823708ba1a8c02481f900fe1b9c4ae40498086000c61c83a900922752021c30d046e002474780030d8a117435186330086126474686f323f222c415180191aca4f8c61e815f1ba2333a021c0090006224411b80670392010a033c6c50d460dcc8fc4043861a117437886f30c7a12640218066801318cc004407f8e4652e2004c00900a3013446f4045852a082a01ac0a124e20032004c11b061a00d400488df002e01146e89484806b14dc76084a31d5234ca001c237061a1a8c31a82a523f2167c2ce8003022a0144126811924e22d0403f8045290a00d404785371b0d01fe11b82a523f204540288635061a093408c82bf0b3a2d0449c800324e2046c2cf8e8d011e521404581af25e9014611b82a523f2167408c88fd1025000e001830d04ba0c3411b82a523f2167c08a859d023201fc29c88f11412059c40982bf023618d4028808b035e463203fc23708ba0a9408c91f90c6a0c340aa849900fe093415f415582320454082804b02a90a9634486f31cce233415284d9292232ac372863517190a9637988cd0d12399c372823708ba1a8c249911b195a02848ca8068854716941bc8295802e15e211bc237231a0b0497a423785420a8c11b829509b224e43488e670c660a3c15842958032004c186845d20361bf43cb81ff1d061d5c1054237854a0a8c47e8027052a3a3c08a8236852b0c3415182a1052a18cc08a8bb319d607a461e42b185460a8434686c5061a117435188751766333a14ac8fd0d1a0c3415282a10d2218d415f85c501920a5416d835317660ad214ac6910c6a23f4152868d057e171418680c9051e208a068ce45049d019e91c80d100cd038e1cb8bb081b3159452b408198320b4493c80810aca4f7c52b40818562028c1688631046a036406682d705d600cc06b8381067a1b8c32e8ccb0ef60c2c8aa808125022cc4071829514910bae371804f232637ec15f83a685af1afc37186a1061a00d442381df2a3e16ec31782a105d50b562ce837e85a30ac405182d1046a034c19593dd09462e240e642d1814652a460c82b119c20f1c2ce9288857b2be45768abd057a2a4a15acceb049505ae08584f1120e05aa051c0a318321134158c47f053f23f4188803c853b44bc14c8abc852b241c01e83a10732511c37186c50d4216f42dd862f0d2a06f4195846885074acc1ae42819bb63774381426d831e44a204dc9f10342026a12cc26d04b1075614b838d03a9025604a89ea84db08dc5f483c684b309640844265804200548b0865e84c3102429f425f8dba076a12ec633051e46340cf882284b70a844aa8e0e84b311743b642538dde1cbc3d4884e84931e1455a423fa5ea21dc8ce91e6847b2a4401b929282d701ec03c90411f9e08f40b59014847b434403e90a905960b2412d807b21aa01e47e782b51afe423483988531dd108e69b38408846b306419e87f8843f039c365421390b61d42108c6230f05083e07d87d8811b0234448821e811b023438f820f096e274410989d31cae216440f8211139613540e689cf285a270a109c08d0426024429689c8843f1c7c046420f93a2023410889cb139e00dc10789d30d4e2dbc1c0871f011a3b042b4420f842226f44e589d1006e273c1078a2d042715a4046420f811a27149fa8523041d023604682111396087c2db89c5138618a44de869b0422272c4e18629042612dc94e89d30db61a64434821f138a26f4238874f0da2273435c85950fbe26fa10fc891011b274410889cb138618a4230808d01e5084e10f8213112222ba10fc9d1137a08444e589c30c521d6c5c04213842608444e589c30c5226f4607889113a1084e10889cb138618a44de89c50b6e1a6a108c00f0422084c10f854b039a12dc4e29281137a26fc14b89c3070e1c4210fc8430421084e448821193922744108821317a207344e18037186e14ac07b89d1137a273c3128452842727444de821f04262162114c1d10065087e8b986cf0d56039c4df4213938624ec4e7421193a227144e4899f1379083e04889c683fb14cc0fe41f78a4a07da106c62d195d04361ec810c8073035c01c42098dca2db20fec62d132d07de312841483e72d7c48341f1879228fa0f7c0f90a5a144a0a4c6e70b361a8431a8f9d029232f423382a110a10766372801f291d073654181cd1586076425b81b91312138c4e082491582189456641d9908606e20e6c89103732a0c56780f303a206e4556878522ca2b0434b8acd006e1894a1a87a31ef22b442958ac501222b1a0dccacf03722b243508a8301e6))) (q (ReplayFast.packedGroup 6 0x31f44bd411180e601c44848c7d12ed01de42c8803235a0254088807708c1044603980751316268c4b390fb0cde058a03bc095006e01dc0e891ad0f6a207c74b823d02e618ec6e888e526220c5c51a407781e60252037c11102f6064c0cd806f012a00cc007863100ee090407a40778d4218c4901815b00ee238a0adc507010901de3188095006e1a84901807700e214347e6406f812a00dc019806f00e601c42248d7727de056c7c6419b90b2200c35086312406147c007819300b606a404a803303a2066a0d4c07300ee240c28185410a7a384448a419b90061e8403980771bbe248c9d3850483270254318817f032602f40194193812a00dc03b8075214d05fe666856282f70254007817500660c7c7698309175e385c1aa82db01a105d63508dd1063e18c418486e725ea113c3b24111915621640bd800f10b21ed49958a8b0ec201cc038852d02ea0684088417b8f6a01cc03a88ab2656064c477417395224cac49f4167a5263ad474b41558336100a07dc23327e211ac28b4095812a24c44624095812a059c46288430bbe05cc07d815509ae223a0aac0fb02aa148403b807302f6140c282866f1cd614f4421807700ea135c35b8983258e234c49a863726561ee4414861f12f505ee039880b0ed207ba07dc843096e39940bd80fb137905ee42184b701fe39920b9c5df00e2240c44992810bde248a0b3c095133a261c42184b709ae177c5458ae5112e03f47324095812a059c2ef808c82e3177c4de4167a502210c25b807300e2059c23793f502e6137c0d080fb02e21d8c8b287f329ee11f433982af11ee0e1c47d417380e601c45458b61124d059e42181672502210c26b807111fe17bc48f416789ae2b920aac84309ae23fa04ac911133a14b404a89b70db601cc038869d02ce23a40b986ef0f8628f43b487e912fe05dc0aa860282e723a431389ae82cf02544db86db02ce0ed44bf416780e601c451e896d0c4a26ba04ac07300e222dc04a89111c56250c99587b90f761f9c3b3852d18fa05dc3c8897f01ee3a340aa86a30a6e44ec4744155870201dc106896c812b02542ef852d00e601c403a89bd034205d43af924f02aa23cc179829b08b223ba04ac6b300e601dc296879102ce177c0b98891021205ec94092c70c36025428485071fb905ee22c891882e7059c2ef807326561eec3b381ef250222220b3c0710bde177c4414155864a3e4a097c4c9022304544de41018efe34f2071c75b08c2039c9a7862b177a0d5a068c321176649a2065c6a309e2241c75b408b864e183a03fc69d2775009e0d9807f004e1af41868e11064a15942b7856d268e0cdc722882b035249aa013c07f09b21af43718009000611743518c8b01a2022c59181c30196040c0808375045a009a065c6a30d7a1b8c64b804f100e16ec0e081d281171364068808b051a032c6fc8c9681a31af437180090006117435186fd0c6a406c403849281171b8c18680790d7a000c22e86a3058a091c04581c310ea0444013c6a3004e0aac72893da81930c34319828f11fa1e2c2bd407f80060b8c03f40a78f5a118c181407f861a1af422e86a30a9a322c319828f0ad64632021c30d0c663064068400980860024001817e808b4b4c127404389aa210a006c23b28ca31bc11040098012000c186845d0d46236c006932d1762106437e810104660a3c2a9804303fe19e451d86fd061a01144ca837527de032403f4045861a093c0228173033e01fe35e834280871bf418683bd05aa13dc486824e801b003402181b513a9010e0068397073a117446d830d00864d043d6404380120e7422e88db0d4631a408886b70d4a135412188cf061a000c006804303a20e5c1ce845d11b6009c0df93b300fe323408986c10d6e2c4421f86bd073a0e04001830d014e06ac1438358814f162c05340678c66019a053cc311a7234a46a6831518f101fe4678461006e1814322862100cf0a3c1614043a68e08b2006c39d08ba236c00486a3001a1af463484d5001a13b435e8397073a117446d8009061a1a8c02183bf0782019c527807f014e333c2e9407f9bf2363413582710489019e35e830d0672293c132815f00c9010e26a800d09da0e5c1ce845d11b60c3408893950086293c032c027055254e2021c00d0d7a117426a84b50ada065c46d8003061a1a8c645822d187a1bf4a0c9275228e019a006c003032e010c0328b47001901961cb8197008601941ce830d149e124426a8197072e117446d830d1922085c51d8c3d24ea451c19085a900ce0a349048dd480cf39142d4406588ba236c001830d28321bf41268c3d04e20cfc10b89508087065c1ce845d11b6000c186804328323e4437e939503d236540df919d1d9e0b12021c39d08ba0404351800906ea1a1c1ce845d11b607a426a83970012000c35181290e6e212c182823e801b46747678df91dee0912004c4d500060c3422e86e70de21b8c34086890d1a1b943798bab265a446c0068b47233e00240b981971e4d0026372911b001a1b8c3738209032e3b3a001c45d0d8a08dc0018009022a00d426a80430d1221045d5404380121a8c0018115006a010c362845d0fe9010e5d8804b11bd00d608a86a308ba1b1411b8003001200d4448804303920126035863c808713dc1bc4035822a002400186c5061a117435180350386010c00a89391a0a) (q (ReplayFast.packedGroup 6 0x19c6b2806725ea003c47e93e302f5019e186806725ea23f42248789297209cc13d826d23dd010e0c98b4911fa0cb419783250085064e013800f0d4214eca67415da8ca47540fa40df832e09fa052d12f0ce619a2023c047070218c44f7807101021b8c35086bd00ee08b42bd844910fe36ac8aa80d9009e00cc05281110579029635e92650bbe168a023c199032618c400786a10b8e16fc1888dfb23261a3c3418e512ab2037c02380a503360f241e3885d00ee05745ff40a5814a15ea0cdc6310b8e0c442df8683033611240e6419baab202dc71f865d04d61c6a0ccc6310d7a463c37186a10b8e16fc347903283270b34a54412f9ca21702080c6310b82003c3a382ee81031af404083a308ba306403b889124f217cc67c80930d4204040198b5315be2af458a85f514f5020631886e30d421af422e80811b66171a06fc04b0201020600780df0c9e01dc040822d0af6112442e845d09323a0c26b8c97001e01dc040822d0af60a4c171904a81bf18c40578a4b01be0c9439c40dfa62a08b43188c1901be4d32080c6e3228503c63ff8ed912964cd2057c32d0ca2371a01dc01110b2039c34b87c110aa1b7c57d4023898a2b92008c0e70d9e4a5c011801100760454222870e8077000c0c980228023008c00780e70d9e087c35486610cc60244a13844524260454008889b0996308415b89010075008e07386cf043e1aa43328663015e0cac8f293152a5e020422c853d0c6e03c40118101099204bc08a821f0d52199c07386cf0d8e1cd452c8a550006285c4f14101820220c467240f1815e0cf4a9787d1043e1aa407386cf098a132c4cc85f1139102be07386cf252e02bc08a8301011a132465940af81e2066407386cf043e1aa494b83c9015e34fc2648a5d198226b433840f18332000c07386cf043e1aa494b80f1098a066c0578b8f01c6351a0cdcac901c62d5a078cd3b01c62e12057c8b3078203c408d8b4b015e0c4c2b8419981ce1b3c94b81150a1d064e007849c82f75294a5c41698d46070ca0b916f092d057e55e8ab701c629a203bc6bd061238444da83251c560cdc2b7815f05f201da037c06f02d105ce0378dcc82cf01bc88b416580de1d620b1c06f245904c603791aa8243430c4cd90ca81e307ec22840d38612227417f40c9a4ca1acc36886e30d3e48043bf8649095254ca051c2b92401010e2bd80c9019a4754021409f89824fea047c4e71085017e57d805f011e00442a58af8813b550493540998ca20a2432e408f839a003c0478447014608b2047c4410892202479e857a80bf1b1c0dc8023006e017c079857703a2023c2238905132225ac12f408f8c62110422488fd29723e74a4f81571aed008e02f802308c20cac04c808f005102660718a70804700dc07981d10aee2f6466c8d272802008a02fc00f088a0042015c0370d9621643d0878518d624ec6264025834a3742011c62503b5006607e87f08017002c11582311ce5002e71c82271c79001601186590056129c212842100321294111805f004a001404c800b013a127c0e3409d8a7a002c21284210032129402f8223004a001404c813b013a17e404f944d01de0dac2d18548813f0b242f293dd0a920daa04ec4250842485400c40999b7a39fc1138e98804b09cc10d8025261d017e11190ad00be38640028cb520c9017e8568223212a3c74112827d20c9006663d84a5216a006400a80ef01e2129c773800b04461a543bd909f044e024c7e14019894a42d400c805f0016129485a8ee70446127c2538099213e089c1128fc320d601e4023917e8133129c24f813b094a3b9c3bd827300da0864827903d02120594806405f80161294773822309a6135402f909f0ef64f8c1b5405f8446089c1128fc304fa41aa00cc02500161294111849f094e0064174909e803300647738223044e08947e1906b236a0b544c7402b8842088c01590bb01a63f2c03c80cd0262175c80890d30132414403690a5044a017c83840998842026404e809f02ca0484723903f0e761d043df876f1b92068c1728543063504c611180d310de3f2a069c2230462089c8388e19214901b60c5951a80571094210843300d9008e212853d084200ac2198023044614f42148425084200ac0028fc92146089c11590b908521094837865b27e24d840f340238a7a10a42128421001600ac069841d044610cc86690e508120094011837d043602c41b5402b805631d2069cf07094a3bd2015c4a5005501b611190dd216e01b47e28231044e41b470c90a080db088c00240698b9200dc304403f81a601a401f806d1f4240240988f6082b711d40738724822317b454940a7a32637ec1304095885e32fa03bd1b102be00540534075a7ea1e8a039cbc5010e2ca2038c00f010101be04a806f00e600dc0388077274a24aa038c095006e01d4037846102ce06b403889b280eb01cc04a807508c224ac355806f0ea101d60378095035a01dc03a891500e354bc0384077812a01bc0d680e700e6269ca97807680eb07440eb809500de06b446588a1040200a2039c06f012a01cc01b920500ed01ce0e8806f012a01cc0cc88ca80e7003c04a86c700e601d404088a5036e45d445540778d961aa445f40718f4e22fa037c85900de01dc08883b5117646b43c6807100ea3a5c47289f9114904468d6876102223a5c03980711522) (ReplayFast.packedGroup 6 0xa0a031ce4d00af1a8434f903b0052015a02cc71704f2055202bc87d0159014e2578004809b01340298058809b015c0e6805907ba013202cc05703260b9c6b3812d1af9015e02c8d8f00ae0734031815680b30014257805280af12840024053839a1a8435183a500b1001602b8005039a014c034817502d501a600280638d421a8c1d24053800a1a8c35083a5000a015c252805903990016062805700ee1bdc224806307ce19740028ea31dbe3c2c06183b10e8647ec03b8ea300d21764766400580ee1bdc32e83e707c612dc2228449079201a40028e951d323a441b08425076648a402980c129ae386a029c18700a601dc52881671ce60b2ca84400580a6030c002842500da3b8c7688d59030e095c048406d884a01b475f8d5903da0ec2036c4250186061c12b806e800b030c0298ed71de23b0c1d8818704ae1dac436800502c5018e33b867d096a01dc37b865d07be1124062805700d2018c7518edf1e163b340618257036101a6164954f0bad018e02b80c50892111403b86f70cba018c33b871d00d2535c711406980ae0314224844500ee1bdc32e80630792061c06e803100d23a7c061825729f600140b94069888a1124062806929ae38c2034c057006201dc37b865d088a11241e480c50cfe1a7c351810b00d2386c099806d13262004092921d1ce63954270819f01762632034c031030e030c12b83b102e61d0c3ea8069021a0b9c0c1410d8d421a7c3518801090e150c57f860a81bb0f7c03b867f0d3e1a8caad8e951db6389c085813300da264c400921d1cf6398427080dc80c70f7c1e4807701820434aad8e951db6042c09385d700c63afca878742821b01dc0868e9f1e02042c1d885d70e86543c764410d8aea049c08687410ede0602062c05700ee3d7c0628129088a01dc7af80d70df60d540cb81ae818b01dc7af86a10d3e1a8c0e681350196163c1d280c51d6d04d603b8f5f02531be437d86f7025204d44608280818b0f6475740579b2601dc6bc869f0d461bdc09d81931b1e12946c48057084a066427883c9089211041f3865d1b2e36140858d590bae1f6c6c08257030e05940628d6b031652940e78277006e06346b941998d421a8c22281cd074a055e0ab8d96832701dc6bc86fb0d3e1a8c37b82e71ace03949ff8efb1ac6093c6b7823111ce07c422281cc827735f409d812d114d059e03b818702ce058c12b8e54825301dc09681291ebd060e09681331b9506060c092bc82f701dc35086fb0dee06f40c1400b80ee002c6d88da7044a36b2026c6f90df61bdc0e6817502f601341738834817701dc06180bb1b6106362ea8b10824b01dc6eb81250119060e43a81e482f71a8435183df075503b602786a10d4613dc1d6405980b2055c076417587ba0f64771416b9db60f6c780415782ae4afc6c44157879a0f546c240ab81ce0b8a048c7db02c901de048867f02ae19dc05582d906a6046c08a80770df219ec34f86a3230e17e41e284a5095e16440b59162815702441a380aa82af0244165809101573aec073828f0d421a7c0f280aa81230a4caa7828b0cf601dca4c8091016d038e35086a305fa038ca774099a076373a048c6fb0d3e044c08d82e31cbd01de03b86a1051e079434f8659093a2c4481d8e351c9a17447274077a29a09a4101809101ce01da048c28f0d421a7c81d82cb1c8101de1658eba804712fc011406796d22c949a78b1a8073019c2a5803880cf4d0c1a4926480bf03e4545402980be0034014405f808e00a604c802900121272014c157006e01dc048870501320f2402f86df0d2e4fd40ba8011005221643d080670f8223e41fb84bb012d019e4f8806682eb026403b815d845a111a0abc445013101de03b8e110ada0c9479e856f1c8a0c2404886bd066e02746e34099893a0c343198a4f051e52e404c8431013a055c97a949f08960bdc0794157893a18cc04c830d149e06340bd409d864a14a4935809d2a3505263ad87aa814f1924a5c40918aca479423080a70122055c0a4814b25da4fd401b80f303a21eac61782bb183a2aec13741498d7a055c71591e508c2029c048871d061e00dc0798ce3029207443d58abb185d055e8f28461014e38ac5cf86ab0bce02445458bbf0a56115401b82ed16fe2f3425b84ec8293179c34b86ef0f7a00dc32394c517ed029e35084591c56306c2b28a57006648540e08ab2811714dc22f91931bf6029c6318412804f009c040406180c2128c42140618bbe152c8af80610d4218c49408c070292361c421800f09ae0dc4a39808a829302841a381d880c3210c2a592810c62135c030800d008e18c432e8431001e359432a408b8a76296c9b0851c80cf09245454043858a407c00b91e70089003602188fd0c6a3e74a5c8431001a35dc224808b02ad003602188d902ea52e416d8f9d051e0c340078067001a0e12021c63502ba52e40218f9d001e23f40a4818282bb010c033c635001e03d2021c4490632010ca5c843111fa35dc00a844900ce0a3c186863504e6003c35091e709f21c0c29d94b70ca9019e147830d11fa18d40338c8902ba35dc2248b4b1f3a52e423682c506520c8ca46819282bb18d400780f5061a019c64483b5033205d40ae4199a9720664902846503250666a5c88fd03c2077c77e819302930524a4641938086019c701805d0a3a10aca2f4067801e)))) (q (q (ReplayFast.packedGroup 6 0x1e142fd80fd18aa113c51840bd903e4a4c2d98a908177000c05cc5a7093902be28a8024815b4bb4012403b80520094008885b0d2e3de401d852315a502ae20b8e8c813f1a7443440998db633ba04bc20f115d0016002822e812b0014a0b4091800a1caa045c0050c2d0226002847281030014a674077800a39b2037c0052a7901b600291ba80d700146c34069800a480a033c0050395018e0028d6c80bb00140e14059800a1c0a02bc0050d2900fe3ba93a3017100c65488be728c6381c9a54023809a073400780310052008c9fa8037001a015c5f8803f2669015e01b802900464fd404b8d1f15d62a5c53740539522254c532403f801a2c9a018c04d007e18c44f780310b3600dc080863d142500c6026863112d21b1c01f8081039a00cc01b8da500a600c41b385bb17121ca40904031809a18c401f80810066014c05e89691b4a00dc0e88c35001e07342df81010c7a512401880d3011631942bb80f1098a08743704031800a0d1c496803109164342029c293289500fe006804c806301340e684b7007e00c2026c04d08c200a432b803701e607443d58c2f0b422aec0ed404d88c22a3201fc037006601ac09b803e8083003c0e4403193ae20e41e883dd1e9100be26381cc805b0e041c484e5039900ae3158ea4804b00c4578800f00562a24012802f15f200a457d86a7005a039c020803b00ce178c1c08089009a2dda015ca89004a00bc57c802d00522bec007802a809b20bc579402b96f620bc6934025805a00ac0268dd1005e2be40798a350312003c012402b805600345ec802f15f200a40168755177618a401d404d80622a2c016802f15f200440148afb0db621640068d2308ae000c57240318ae600bc57c802915f61a9c36d802d01ce00c45eb8a9117f608443138bd9001a2c82018c0310055010637686db04222e1a015c02f15f200a457d86a70eb600aa018c7b70059006600c8814805f4a04016ca89005e00b42308c25006e0522016c02d005f00bc57c402d80522bec017897d001a00dc94b802d10b100be42184db0bbe210c26b93f500622a24017854b039a2a7c57182970716027a018c84309ae152c0e684b7137a28dc50082970e220e2c0308a44805f0184579402d94e22bdc007895315e1002e0078df6800b01a400286f70df600b400586a103ca01046f38077081e0112005c02f000a0fb4018800b005a01dc35086fb0d3e1a8c37b805300ae39240268aed152640ec07e8247011a0b6ca84405785ce00c2029c02f07ca0012026ce691e0219ec33b869f1dd617e40c640318d4600c408486f700ee1bec026824f00161a8434f8098809b00c40a68004806300b409b8004805f00140168137001600b400280770d421bec34f86a30dee01ac91c824f08ea00c404c400b800a002c026802f07da3c02017c02d000a00bc0a1869f0155013601680050e1200ba005c00b005a0014017814316aa12dc00286770cfa471a005c02d000a00bc1fa8143019e18dc03b86fb0dee14f40c78edd048e002c967858701c5002e03b86fb0dee00b4002802f07ea033c0c78edd048e050c351804d00a6151c0054053805227a42618b74809b014c002802f009a04f46f5404d805a0014026802e80a700b4002802f07ea033c0c78edd0a7a050c02b8053009b16141f6804c80af18dc17392ce80a701dc37d86f7048e1a8c01482e71d3e3924742822513d22dd407e8b2a805f00dc02982e7005e14f4014802d0c6e001443e8057028e3c0202bc6a311c1014e01686f90df61bdc0188037106900be00286770cfa00bc1f691c680630014351813f021100be0178030809b001434f86a3028e13c2018c6a3039a008c0168005128e04dc350869f0d4613c4780815b1bd500be01680050df222542c8402d800a00b41f6802f000a04ac454402f800a1a8c45480e52a0d00b675d81cd000a1a84351802d1d620f441e68eb70bd23aba016c02d0d3e032c0e680050df21bec37b802f1d5e0f5c75b8141028a0a0470f816f1f4236d2017c0050d421a8caaa402d8d421a7c3518445039a3aec1d28eaf006e30aa002c02d009a001403b86f90dee1974217844508920162016c02d009a001437c867d005e146c2518138805f01dc37d80050c1a013403b84490d42116c4408ca2805b0014016807b009a11242228095015e4b7a016c02d00f6013400280770dee19742248273012900b6002819500a619ec33b80630bf21be4350867f0df61a7c33e80690c6e017417f802d1b1235cc037806d000a14f403b86fb0dee35bc1238056805b1bec33f80530cf619dc03185f9000a01a402e82ff006201ec002804d08920254128816d07ce11140ca83c900ee1a8437d869f0d461bdc0768875005a46d400594fb14e629bc53d84bb1d3d00b6016802f021e373a036d3110a7e3cda018c005032a1bec33f804d00a619ec33b80630bf201a402e82ff006201ec03b869f08920254128806d1d323a9c72a806f8baa03aa018c02d0062043c6f1406d818601341e4873f299901a603b86f70cb9018e0348063009a112433d867701be54c4102801d04ea2d2a034c04d088a1124002842f00ee1be437d86f70cba09dc02c8403031e0d62031c0770dee197402684450892001421786f90cfe09dc02c806300fa071404a860680c7001413b86370a7a01dc37d86f702f6091c031810b0376) (q (ReplayFast.packedGroup 6 0x48142cd918f006a227474487530a8901064488041000a033a020c06d11220104069406d912201b40e4800d0db60e04047c057009a1844023406d8db6224409a8381073a00442ca808f0216015c295806c811f224401a4041888a023c02040238d8a008a016c0df001e0044016812281430f4c0e6409f89e6103204ec4f302c1009628c80248137146c01240978aa20092048c5370049022629a80248103119401240778dca0092038c00d02fd01be297841a809f17748bd94f6808b009c313803500a500ce01980f280734e8c073402ba66e0042014c10d02521dcc293802480370e240e640058f8e00149408039004a1b7c3e380050d7e013c2ab8135004e00a400893b30c46006c022806f156a02f4290802b013e19cc407808102fa1c64885406f8f8e001435f80270052004400d804500de0132022c039004a155c545852100361f1c09680050d7e00a4013801126960fe4040401b80361f1c0028071067a1f1c00280290022009c02781350072009419d855716960734001804480e30c34801401b8f8e001403887c7000a4a0403b801a8103038c060806f01bd01de3e3800505220c34527823480371f1c01c80250aae057c0a8801a80db04cc39740398aca1f1c8f2800580da210c26b806d00c2057401c86b3000a155c29d808103ca0e9436982e109ea025c0848ff901363fb2002c06d01b21acc3718005047101be0eb87850f4a1e7c414924f0532053a022c1210c020112036c057005201b401a813280db004431493b30aae01b48b280d300b614ac583406d808e1e1402d404f8192029c324804f261604cc0f2877f1746028c3298b4b06560c9435d92010aae1b8c2d88333071e022401385f306ba0244a6886bb0dc6098c254806f00ee17dc41684a1027241d202ac0532746022a027c77f1746028c60c916280870fc41fc8025063a02aa01ac633061a00d447e828f29724e0c221844b04e602dc0d380e9008501168f688250fd21fdc0fb80eb2806037201ac01f001a02740908011051e18cc01380330b2e52e407a94490c6e081c06686191eee275200fc09d006a0ed41868633008a14e43988e7700da009c04e8495003e0094186828f0c66088c8ed8b47016a3e8478280a10e161c1c393834904aa01541fd92470db204c2022c30d11fa0a3c00686330276033406b89d5008a21dc7df84f7009e07fc171413b851e02743199448813b52e409d830d11fa0a3c31984410892159c97a856b0086085404e840a827718cc22494b90c9a23f422080b7051e111446c830d0086535c074401180222c2a018c0110061002e008800a8273004425c4073802201ca088c011022104de008829c8037004400d413580222c42099c011207504b60089462825300446fb4127802216ba092c0111c49048e00889f482430044439410f80223202086c0111a85042e0088b8a820f004423a41018022269207fc0111aa103ce008927681e300444b740ed8022244a075c01119a5039e0088c1681c700445b240df80222f1206ec01119d103560088ba481a7004458140cf80222c62065c011170503160088b948187004447540c18022315a05ec011168502ee0088944817300445f9408b80222ce202dc0111579015e0088ade80a70044594404d802229ea023c011152500f60088aa8807700445764033802200ca01bcfd301f2532a019c00d191900a60068046804f004458a40238dce0a8402b40118052009c01e803700461a5c1338b1714fa189c4a98bfb10b21aac0088aaa804700ec0068022804f003401d40238d4e1b6c01d803d0d2e14b4026803303a2009c0e68023098a004442c88610f42200c0298819133e4ef41568b590ce6016c23d802480b703e46f7808c804f00ec01981d1009a1b6c01e8697004e00dc94b885900b62d641ce812300a5016e01b929710b200f436d8697133e014e2a78a64804f00dc01e80250a8201344b586210076009c2b98917011a19c429d8068809b00f42968820807700dc01d804d154600a458680f303a24a5c42c87a11bbe2a32026c03b15b2004442c8b0912762a32013c053004e004402640278076014c01380b9156d014e01380530046004442c87a10176016c0148abe80b7009c0298023002221643d0803d01761a5c36d8aaf0efa0034534405380a6009c02d808b006e1b3c05cc8590f421d6c3c2408b804e00f44cf8ab080b7014c01380370066074456d815880a700f426284c9039a0234029829f0ce1014e01e84bb004e2ac401b8029007a12ec3ae8aee804f00f4296805b004e2a540068a6501aa2a42013c05b004e014a02dc03b1519014e01d8a8d00522a5401e8a8709761a5c72b8859001a014a01ec03d0116016c00888590f4202e45458ab5017708a43c240b9801e022a01ec08b00b6004442c87a101ce003c54580b903222b940e680ff0566074401e40b98116003c02d8a8b002221643d080f303a20acc07b80f9011a22e437384d906163a0a045c03b151a016c008885915b224ec584405b811600ec05c805b15f9022e04580b9801e0132045c0290d2e29cc5508b050d561b6c109810715ad00ee23080bb08c203cc05c830d0c66004442c881f01ce074494980bd19a218a4060808b00750306008885903a2039c40f9293017a3344142861d15c902f60e880b901ce004442c80bd071a207c94987a1047a) (ReplayFast.packedGroup 6 0x34d4052400b9262000a003c00300022a1c42184db151605c42a584b700c2001a004d15f0005001e5468d2d009d000e00080350066011c001805b000e002c08891b8800f00d4001805b008e00cc0998075006a00cc05f8029008e001406786db02661dd2001c0330002011c0028003007a00ec07f8b2e80071b9c3628dd11da6046408d87fd0102000c033802a8007022404b8849001d000644880090002007c00180110266028a001c02d0021000631880131d1e0024000845d0006325c898902f2512126400d859f015202cca24811d002a4ac2001c01d1122005c26c848b0c62002400280131d1e000422e84a7023a0084077802319961a240068fa501e6000c6b2804104364834035800680470b4c0368048803b004c747800927c5005e0098e7d1122005a00dc0051aca321432a85b0802f024436f8381006a023a009c891002e004c01a86748027001400b8013159616f41c08891006a01a4087808e802f000400b801b020603940098891004e00742cf8e5100f6008a00ec0130002005c00d8acb0736044c08180e508ba007403d8f6d096201c44b8401d9122009c0098001002e006c565839b020604ac26c80290dce039407b800908ba008c00e82a7172601940e980c7096212cc8da80f3026a02b404f8025005e1b7401c80de805f0fe40438fcb1e4602847e140259122014c062811701c5008e36e8acb0736224422e882d1f6201f4078809b07f2008c0618635061a30f2011c0ed0d3a054a00dc0e528e621e48e580b10b8604141d183070d22171407086ff18fd005e00b86ff000208b4072812f002e1bfc1d185c6802f005c000822d01ca0e8c1fe40178c62004c012805880270024000845d0dfa1c04248848d00262f7c08f86910d06167c2cd8017045a324412c40178002307c83081fe8027039424887010dfa000402585bf0d22553472840098002002461b88cd298611e438086910b3e012c072954d0af900264488005000200240858011026600a402380cf0db613540538be3007d000e06286db00a900060008061022a0004001801700260e741cd8f5503ba46d4478801b00ee027c3a9401b80020e6c3614013800218c422e80030d8a000400b801b0bc6009c36e808d0b8a167c2cd8135002600ac017803100463a0a018c01711bd004e22e80030052009c36e849901ee01a400940258de2036a00dcdfb03c6041402e86f30931005e000801b00020e8c8178135000624e400b802b000a03fc046845d19fe20cc741802f004702440028029004e03cc0418013004e02dc02f80430d59006e1d19130802701343138137008d000644880010042005c22e80230de6000c04986c500ba019c0488ed3013a0092000c0230006042c9d980130de61b1422e801b03a2079c13e809502d245bc0ff84b7011a000c04886df0a72147c3e180011032177402f401b8046000c29c801b005f3724015c1151da6096c068821a8037008c001810b276600440188483236a21bc74184b7192e023400180910dbe14e428f87c31032006c2ee80ca8037024436f851f0f3a459464b808d005600bc00d402b81be02dc7f4401b8a7200ac00d8a8b0342410a018c003004b04cc012402f8dbe1f0c3b381d7010e00bc07b801b239100ae04886df0a3e00aa017c17702a2374406a40258046000c085801101221b7c29c851f004a014c071802b8eea029c07b801a804b00440128dd101aa2ad40608f9f00560b6c046402b834203e406991671fd1009608581511ef61e8c039401380460244380800300f600740098079264a07ac44880c3017603c40808fda8047008c01290e905be0142012c115004601442f1802b03e602340128005021e00a4001801108ba00bc5999337102a1774545402f805203dc02980bd021646e2015c02b00450096011879b00460094015d32d022a0142012d3b308ba00940228a8b022a02340178030804b001400180292766009406580c5022a1b6c046802f00fe18840344025800a00a4008845d0c56075ca0380c88047000c22e8e8f281650640c2849900224ecc0468da107020014012862b005200ac01185930062075c2da882710221ea47f4931f016900c60148005151602e404c853d0a820214057402b8052004431580052766043c01b802b01722ccc0d08099102a3a7429e80af07e200c2015c005021e00aa01bc01115162ad40eb829924de009a012d40b08ba12641c08003000a031436d80530022042c09280aa80370e045d8801a801f009c0448069001e0092016c01b00ad003e6e8814b0dba00a431080bf001e004409980371f321dd401640378052209441387670f5205dc1598072804b009403986dd005202240348621017e025c066814b02ee1da42ed802926b21bba012c097011a00f417180290612022403b8037004a0674031835c806f00a4046880501990096045803706f6052c01240d3a30603040bc40cd811203ec012408b8116021c07340c981fe1e72060c0bd010e030205fd2c9017e04442778842817f4b244988106816f03e406f40b581f202e2020c06d22da0102000c02900021dd4039405580520152055c0290d321ec405387e701be07f402940a78d32094a02ac053024e0152051c0270b2e188c00280cf0db600a4397406d800a01b400880cf0db60e0401a804d026618ac0138029017d01b6020955d0c62))) (q (ReplayFast.packedGroup 2 0x14003800905c2023407e80110a5e018442184b70019002e00180050a5e001c00482e1011a03f403082dd108612dc55381d51611001600093eb00060004004800515de002c572806115ce18a436d82e1011a210c00384b700fd004600186eb0cda19ac003890b1085003e0018007108612dc00c85dc801b) (q (ReplayFast.packedGroup 1 0x16002800b001a0c34a5c8633051e4e0c31b8207000e207403740078006002c3128005000e0024170808d01fa0044297806105ba4e8c551400d8006) (ReplayFast.packedGroup 0 0x3126200140008ad30006002400093f5000a0b84046800f15ad)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38559 : (runProg 6 (evenMask 217) (s38559,get4 s38559 0) p38559).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3934 := (m.poolC true [41] [2, 4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h14 h20 h28 h30 h64 h75 h78 h84 h90 h96 h102 h104 h107 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u96 Z3305 96) 120) 126)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s38559 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3733,Z7124,(R u1 Z4 1)⟩,⟨(R (R Z967 u67 67) u84 84),Z4805,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1894,Z5448,Z1894,Z1894⟩,⟨Z2669,Z6248,Z2669,Z2669⟩⟩,⟨⟨Z247,Z3934,(R Z7591 u28 28),Z247⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R (R Z5074 u20 20) u84 84) u90 90),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2162,Z5586,Z2162,Z2162⟩,⟨(R u121 Z2954 121),Z6468,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z470,(R Z4276 u90 90),Z470,Z470⟩,⟨Z1496,(R (R (R Z5174 u20 20) u84 84) u117 117),Z1496,Z1496⟩,⟨Z2318,Z5761,Z2318,Z2318⟩,⟨(R u126 Z3209 126),(R Z6694 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z714 7),Z4584,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1712,(R Z5294 u117 117),Z1712,Z1712⟩,⟨Z2484,Z5994,Z2484,Z2484⟩,⟨Z3506,(R Z6922 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3778,Z7300,(R u65 Z31 65)⟩,⟨(R Z1075 u117 117),Z4843,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1992 7),(R Z5469 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2772,(R Z6312 u28 28),Z2772,Z2772⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4123 u20 20) u84 84),Z7669,(R u7 Z317 7)⟩,⟨(R u121 Z1274 121),(R (R Z5095 u20 20) u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u107 Z2220 107),Z5680,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6520,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z557,Z4332,Z557,Z557⟩,⟨(R u96 Z1581 96),(R Z5200 u90 90),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u62 Z2351 62),Z5788,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3263,Z6724,Z3263,Z3263⟩⟩,⟨⟨(R u14 Z771 14),(R Z4677 u117 117),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1754,(R Z5328 u90 90),Z1754,Z1754⟩,⟨(R u121 Z2547 121),Z6032,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3564,Z6953,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3818,(R Z7393 u116 116),(R u65 Z64 65)⟩,⟨Z1108,Z4866,Z1108,Z1108⟩,⟨(R u120 (R u104 Z2062 104) 120),Z5525,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨Z2842,(R Z6362 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4172 u20 20) u84 84),(R Z7742 u28 28),(R u7 Z339 7)⟩,⟨Z1368,(R (R (R Z5127 u20 20) u84 84) u102 102),Z1368,Z1368⟩,⟨Z2257,Z5701,Z2257,Z2257⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6572,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z587,(R Z4408 u117 117),Z587,Z587⟩,⟨(R u96 Z1633 96),(R Z5231 u117 117),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2404,(R Z5849 u117 117),Z2404,Z2404⟩,⟨Z3355,(R Z6808 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4756 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u107 Z1799 107),(R (R Z5368 u90 90) u102 102),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2608 u116 116),Z6080,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3609,(R Z7007 u116 116),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3863,Z7518,(R Z165 u20 20)⟩,⟨(R u7 Z1146 7),(R Z4900 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2117 121),Z5549,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2938 57),Z6418,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u1 Z404 1),Z4228,Z7822,(R u1 Z404 1)⟩,⟨(R u96 Z1439 96),(R (R (R Z5147 u20 20) u84 84) u102 102),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u107 Z2277 107),(R Z5731 u102 102),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6620,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4516 u102 102),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u1 Z1663 1),(R Z5263 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2437,Z5950,Z2437,Z2437⟩,⟨Z3452,Z6887,Z3452,Z3452⟩⟩,⟨⟨Z909,Z4777,Z909,Z909⟩,⟨Z1848,(R Z5401 u90 90),Z1848,Z1848⟩,⟨Z2634,Z6136,Z2634,Z2634⟩,⟨Z3671,(R Z7066 u116 116),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3739,(R (R Z7135 u28 28) u116 116),(R u1 Z14 1)⟩,⟨Z1032,Z4814,Z1032,Z1032⟩,⟨(R (R Z1920 u102 102) u117 117),Z5453,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R (R Z2691 u20 20) u56 56),Z6264,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨Z270,Z3991,(R Z7596 u28 28),Z270⟩,⟨(R u120 Z1212 120),(R (R (R Z5080 u20 20) u84 84) u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2171,(R Z5657 u102 102),Z2171,Z2171⟩,⟨(R u121 Z2958 121),Z6484,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z4291 u90 90),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R u126 (R u96 Z1530 96) 126),(R (R (R Z5179 u20 20) u84 84) u117 117),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2325,Z5768,Z2325,Z2325⟩,⟨Z3229,Z6700,Z3229,Z3229⟩⟩,⟨⟨(R u71 Z733 71),Z4624,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1724,(R Z5299 u117 117),Z1724,Z1724⟩,⟨(R u104 Z2491 104),Z6002,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3524,Z6926,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z35,Z3784,Z7308,Z35⟩,⟨Z1080,Z4848,Z1080,Z1080⟩,⟨(R u7 Z1997 7),Z5489,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z2789 62),Z6320,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4132 u20 20) u84 84),(R Z7683 u116 116),(R u71 Z322 71)⟩,⟨(R u121 Z1280 121),(R (R Z5100 u20 20) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 Z2226 107),Z5685,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u57 Z3020 57),(R Z6528 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u75 Z573 75),Z4344,(R u75 Z573 75),(R u75 Z573 75)⟩,⟨(R u96 Z1585 96),(R Z5206 u90 90),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u62 Z2360 62),Z5826,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3320,Z6733,Z3320,Z3320⟩⟩,⟨⟨(R u96 Z801 96),Z4692,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R Z1761 u102 102),(R Z5353 u90 90),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2573,Z6048,Z2573,Z2573⟩,⟨Z3570,(R Z6972 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3825,(R Z7447 u28 28),(R u65 Z68 65)⟩,⟨Z1125,Z4882,Z1125,Z1125⟩,⟨(R u120 (R u104 Z2075 104) 120),Z5530,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u120 Z2856 120),Z6386,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4185 u20 20) u84 84),(R Z7750 u28 28),(R u71 Z362 71)⟩,⟨(R u75 Z1373 75),(R (R Z5132 u20 20) u84 84),(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨Z2261,(R Z5709 u102 102),Z2261,Z2261⟩,⟨(R Z3092 u64 64),Z6586,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z598,(R Z4469 u102 102),Z598,Z598⟩,⟨(R u96 Z1638 96),Z5248,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R Z2423 u43 43),(R Z5858 u117 117),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3373,(R Z6841 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4761 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1818,(R Z5374 u90 90),Z1818,Z1818⟩,⟨Z2613,Z6108,Z2613,Z2613⟩,⟨Z3620,Z7021,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z3873,(R Z7530 u28 28),(R (R Z190 u67 67) u84 84)⟩,⟨(R u71 Z1161 71),(R (R Z5059 u20 20) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5561,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u57 Z2942 57),Z6434,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4247,Z7837,(R u65 Z421 65)⟩,⟨Z1461,(R (R Z5152 u20 20) u84 84),Z1461,Z1461⟩,⟨Z2281,(R Z5736 u102 102),Z2281,Z2281⟩,⟨(R u62 Z3181 62),Z6632,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u14 Z656 14),(R (R Z4539 u102 102) u117 117),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R u1 Z1677 1),Z5269,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2441,Z5968,Z2441,Z2441⟩,⟨Z3458,(R Z6891 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z4783,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u104 Z1857 104),(R Z5407 u90 90),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2655,Z6148,Z2655,Z2655⟩,⟨Z3677,(R Z7072 u28 28),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3756,Z7159,(R u1 Z18 1)⟩,⟨Z1047,Z4820,Z1047,Z1047⟩,⟨Z1931,(R Z5458 u102 102),Z1931,Z1931⟩,⟨Z2732,Z6284,Z2732,Z2732⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4012,Z7639,(R (R Z297 u78 78) u102 102)⟩,⟨(R u120 Z1224 120),(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2180,(R Z5662 u102 102),Z2180,Z2180⟩,⟨(R u121 Z2962 121),Z6498,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u107 (R u75 Z523 75) 107),(R Z4307 u90 90),(R u107 (R u75 Z523 75) 107),(R u107 (R u75 Z523 75) 107)⟩,⟨Z1564,(R (R Z5185 u20 20) u84 84),Z1564,Z1564⟩,⟨Z2336,Z5774,Z2336,Z2336⟩,⟨(R Z3233 u64 64),(R Z6712 u116 116),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R Z4636 u117 117),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨Z1734,(R Z5308 u117 117),Z1734,Z1734⟩,⟨(R Z2503 u128 128),Z6016,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3533,(R Z6936 u28 28),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3800,(R Z7353 u28 28),(R u1 Z39 1)⟩,⟨Z1088,(R (R Z4855 u102 102) u117 117),Z1088,Z1088⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5497,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6342 u116 116),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4148 u20 20) u84 84) u102 102),(R Z7696 u28 28),(R u71 Z330 71)⟩,⟨(R Z1312 u28 28),(R (R Z5105 u20 20) u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u107 (R u75 Z2234 75) 107),Z5691,(R u107 (R u75 Z2234 75) 107),(R u107 (R u75 Z2234 75) 107)⟩,⟨(R u57 Z3033 57),(R Z6542 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u75 Z577 75),Z4364,(R u75 Z577 75),(R u75 Z577 75)⟩,⟨Z1590,Z5212,Z1590,Z1590⟩,⟨(R u62 (R u14 Z2367 14) 62),(R Z5833 u117 117),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3327,Z6764,Z3327,Z3327⟩⟩,⟨⟨Z811,(R Z4716 u117 117),Z811,Z811⟩,⟨Z1765,(R Z5358 u90 90),Z1765,Z1765⟩,⟨Z2582,Z6058,Z2582,Z2582⟩,⟨Z3579,Z6988,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z87,Z3837,Z7475,Z87⟩,⟨Z1129,Z4887,Z1129,Z1129⟩,⟨(R u57 Z2089 57),(R Z5536 u102 102),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u120 Z2860 120),Z6400,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 Z366 71),Z4196,(R (R Z7764 u28 28) u116 116),(R u71 Z366 71)⟩,⟨(R u75 Z1379 75),(R (R Z5137 u20 20) u84 84),(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨(R Z2267 u43 43),(R (R Z5713 u102 102) u117 117),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6594 u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u14 Z609 14),Z4475,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u96 Z1646 96),Z5253,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u107 Z2428 107),(R Z5871 u117 117),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3384,Z6859,Z3384,Z3384⟩⟩,⟨⟨Z864,(R (R Z4766 u20 20) u84 84),Z864,Z864⟩,⟨Z1826,(R (R Z5378 u90 90) u117 117),Z1826,Z1826⟩,⟨Z2620,Z6118,Z2620,Z2620⟩,⟨Z3642,Z7053,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3877,Z7553,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1169 71),(R (R Z5065 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2140,Z5566,Z2140,Z2140⟩,⟨(R u57 Z2946 57),Z6448,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R Z4256 u90 90),(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨(R Z1471 u30 30),(R (R Z5165 u20 20) u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2294,(R Z5741 u102 102),Z2294,Z2294⟩,⟨(R u126 Z3197 126),(R Z6646 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u14 Z674 14),(R Z4552 u102 102),(R u14 Z674 14),(R u14 Z674 14)⟩,⟨(R u65 Z1694 65),(R Z5273 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2451,Z5976,Z2451,Z2451⟩,⟨Z3488,Z6895,Z3488,Z3488⟩⟩,⟨⟨(R Z938 u20 20),(R Z4789 u90 90),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1871,(R (R Z5414 u90 90) u117 117),Z1871,Z1871⟩,⟨Z2659,Z6160,Z2659,Z2659⟩,⟨Z3708,Z7076,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,Z7295,(R u65 Z23 65)⟩,⟨Z1070,(R Z4838 u102 102),Z1070,Z1070⟩,⟨Z1949,(R Z5463 u102 102),Z1949,Z1949⟩,⟨Z2741,Z6304,Z2741,Z2741⟩⟩,⟨⟨(R u7 Z306 7),Z4024,(R (R Z7650 u28 28) u116 116),(R u7 Z306 7)⟩,⟨(R u57 Z1242 57),(R (R Z5090 u20 20) u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2187,Z5667,Z2187,Z2187⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6506,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u107 (R u75 Z535 75) 107),Z4315,(R u107 (R u75 Z535 75) 107),(R u107 (R u75 Z535 75) 107)⟩,⟨(R Z1574 u32 32),(R (R Z5192 u20 20) u84 84),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2345,(R Z5779 u117 117),Z2345,Z2345⟩,⟨(R Z3258 u128 128),Z6717,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u75 (R u71 Z749 71) 75),Z4656,(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨Z1741,(R (R Z5316 u90 90) u102 102),Z1741,Z1741⟩,⟨(R u57 Z2518 57),(R Z6024 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3547,Z6940,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3806,(R (R Z7360 u28 28) u116 116),(R u1 Z44 1)⟩,⟨(R Z1102 u30 30),Z4861,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2021 71),(R Z5505 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2836,Z6354,Z2836,Z2836⟩⟩,⟨⟨Z334,(R (R Z4164 u20 20) u84 84),Z7717,Z334⟩,⟨Z1359,(R (R Z5110 u20 20) u84 84),Z1359,Z1359⟩,⟨Z2253,Z5696,Z2253,Z2253⟩,⟨(R u121 Z3048 121),(R Z6560 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u75 Z581 75),Z4392,(R u75 Z581 75),(R u75 Z581 75)⟩,⟨Z1595,Z5220,Z1595,Z1595⟩,⟨(R u126 Z2386 126),Z5841,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3341,(R Z6777 u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u1 Z828 1),Z4732,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1790 u43 43),(R (R Z5363 u90 90) u102 102),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2593,Z6068,Z2593,Z2593⟩,⟨Z3594,(R Z6997 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z141,Z3859,(R Z7491 u28 28),Z141⟩,⟨(R u7 Z1139 7),(R Z4894 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2102 57),(R Z5541 u102 102),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u120 (R u104 Z2914 104) 120),(R Z6410 u28 28),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4208,(R Z7801 u116 116),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1389,(R (R (R Z5142 u20 20) u84 84) u102 102),Z1389,Z1389⟩,⟨(R u107 Z2272 107),(R Z5726 u102 102),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3124,Z6608,Z3124,Z3124⟩⟩,⟨⟨Z641,Z4492,Z641,Z641⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5258 u102 102),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R u107 Z2432 107),Z5910,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3390,(R Z6872 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R Z885 u20 20),Z4770,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1833,(R Z5391 u90 90),Z1833,Z1833⟩,⟨Z2629,Z6128,Z2629,Z2629⟩,⟨Z3649,Z7060,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3881,(R Z7578 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2154,Z5575,Z2154,Z2154⟩,⟨(R u121 Z2950 121),Z6460,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u14 Z452 14),(R Z4268 u90 90),(R u14 Z452 14),(R u14 Z452 14)⟩,⟨Z1485,(R (R Z5170 u20 20) u84 84),Z1485,Z1485⟩,⟨Z2308,(R Z5746 u102 102),Z2308,Z2308⟩,⟨(R u126 Z3205 126),Z6660,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R u14 Z678 14) u30 30),Z4568,(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,⟨(R u65 Z1701 65),Z5287,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2477 u64 64),Z5986,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3500,Z6900,Z3500,Z3500⟩⟩,⟨⟨Z958,(R Z4794 u90 90),Z958,Z958⟩,⟨Z1879,(R Z5443 u102 102),Z1879,Z1879⟩,⟨(R Z2663 u116 116),Z6168,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3715,Z7087,Z3715,Z3715⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3735,(R Z7128 u28 28),(R u1 Z6 1)⟩,⟨(R (R Z968 u67 67) u84 84),(R Z4809 u117 117),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1895,Z5449,Z1895,Z1895⟩,⟨Z2674,Z6252,Z2674,Z2674⟩⟩,⟨⟨(R u14 Z262 14),(R (R Z3979 u20 20) u84 84),(R Z7593 u28 28),(R u14 Z262 14)⟩,⟨(R (R Z1206 u32 32) u56 56),(R (R (R Z5076 u20 20) u84 84) u90 90),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨Z2163,(R Z5653 u102 102),Z2163,Z2163⟩,⟨(R u121 Z2955 121),Z6472,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z481,(R Z4283 u90 90),Z481,Z481⟩,⟨Z1497,(R (R Z5176 u20 20) u84 84),Z1497,Z1497⟩,⟨Z2319,Z5762,Z2319,Z2319⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z6695 u116 116),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u7 Z719 7),Z4587,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1718,Z5296,Z1718,Z1718⟩,⟨(R u104 Z2485 104),Z5996,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3517,Z6923,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3780,Z7301,(R u65 Z32 65)⟩,⟨Z1076,Z4844,Z1076,Z1076⟩,⟨(R u7 Z1993 7),Z5471,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z2777 62),Z6314,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4124 u20 20) u84 84),Z7672,(R u71 Z318 71)⟩,⟨(R u121 Z1276 121),(R (R Z5096 u20 20) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 (R u75 Z2222 75) 107),Z5681,(R u107 (R u75 Z2222 75) 107),(R u107 (R u75 Z2222 75) 107)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6522,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z559,Z4339,Z559,Z559⟩,⟨(R u96 Z1582 96),(R Z5202 u90 90),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u62 Z2354 62),Z5817,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3317,Z6725,Z3317,Z3317⟩⟩,⟨⟨(R Z783 u32 32),(R Z4679 u117 117),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1758,(R Z5330 u90 90),Z1758,Z1758⟩,⟨(R u121 Z2548 121),Z6040,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3566,Z6955,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3820,Z7403,(R u65 Z65 65)⟩,⟨Z1114,Z4867,Z1114,Z1114⟩,⟨(R u120 (R u104 Z2064 104) 120),Z5526,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R Z2848 u56 56),Z6368,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4176 u20 20) u84 84) u117 117),(R (R Z7746 u28 28) u116 116),(R u7 Z340 7)⟩,⟨Z1369,(R (R Z5128 u20 20) u84 84),Z1369,Z1369⟩,⟨Z2258,(R Z5703 u117 117),Z2258,Z2258⟩,⟨(R u121 Z3059 121),Z6574,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z589,Z4415,Z589,Z589⟩,⟨(R u96 Z1634 96),Z5233,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2409,Z5852,Z2409,Z2409⟩,⟨Z3357,Z6818,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4757 u20 20) u84 84) u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u107 Z1805 107),(R (R (R Z5369 u90 90) u102 102) u117 117),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2610 u116 116),Z6092,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3610,Z7016,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3864,(R Z7520 u116 116),(R Z166 u20 20)⟩,⟨(R u7 Z1148 7),Z4903,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2119 121),Z5550,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2939 57),Z6420,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z405 1),Z4233,(R Z7828 u116 116),(R u1 Z405 1)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5149 u20 20) u84 84),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u107 Z2278 107),(R Z5732 u102 102),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6622 u116 116),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z651,(R Z4524 u102 102),Z651,Z651⟩,⟨(R u1 Z1666 1),(R (R Z5264 u102 102) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u107 Z2438 107),Z5954,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3454,Z6888,Z3454,Z3454⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z4779,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u104 Z1849 104),(R Z5403 u90 90),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2635,Z6138,Z2635,Z2635⟩,⟨Z3672,Z7067,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3741,Z7141,(R u1 Z15 1)⟩,⟨Z1041,(R Z4815 u102 102),Z1041,Z1041⟩,⟨(R (R Z1921 u102 102) u117 117),(R Z5454 u102 102),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R (R Z2692 u20 20) u56 56),Z6268,(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩⟩,⟨⟨Z285,Z4004,Z7601,Z285⟩,⟨(R u120 (R u96 Z1217 96) 120),(R (R (R Z5081 u20 20) u84 84) u90 90),(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨Z2173,(R Z5658 u102 102),Z2173,Z2173⟩,⟨(R u121 Z2959 121),(R Z6488 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4292 u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u126 Z1535 126),(R (R Z5181 u20 20) u84 84),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2326,Z5769,Z2326,Z2326⟩,⟨Z3230,(R Z6702 u116 116),Z3230,Z3230⟩⟩,⟨⟨(R u75 (R u71 Z736 71) 75),Z4627,(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨Z1726,Z5301,Z1726,Z1726⟩,⟨Z2493,Z6004,Z2493,Z2493⟩,⟨Z3527,Z6928,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3787,Z7309,(R u1 Z36 1)⟩,⟨Z1082,(R Z4849 u102 102),Z1082,Z1082⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5490 u117 117),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u62 Z2790 62),Z6324,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4135 u20 20) u84 84),(R Z7689 u28 28),(R u71 Z324 71)⟩,⟨(R Z1282 u90 90),(R (R Z5101 u20 20) u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u107 (R u75 Z2228 75) 107),Z5687,(R u107 (R u75 Z2228 75) 107),(R u107 (R u75 Z2228 75) 107)⟩,⟨(R u57 Z3022 57),Z6532,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u75 Z574 75),Z4347,(R u75 Z574 75),(R u75 Z574 75)⟩,⟨(R u96 Z1586 96),(R Z5207 u90 90),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u62 Z2362 62),Z5827,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3322,Z6742,Z3322,Z3322⟩⟩,⟨⟨(R u96 Z803 96),Z4704,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1762,(R Z5355 u90 90),Z1762,Z1762⟩,⟨Z2576,Z6052,Z2576,Z2576⟩,⟨Z3572,Z6976,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3830,(R Z7449 u28 28),(R u65 Z69 65)⟩,⟨Z1126,Z4883,Z1126,Z1126⟩,⟨(R u120 (R u104 Z2076 104) 120),Z5531,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u120 Z2857 120),Z6392,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4187 u20 20) u84 84),(R (R Z7752 u28 28) u116 116),(R u71 Z363 71)⟩,⟨(R u75 Z1375 75),(R (R Z5133 u20 20) u84 84),(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨Z2262,(R Z5710 u102 102),Z2262,Z2262⟩,⟨(R (R Z3093 u28 28) u64 64),Z6588,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z599,(R Z4471 u102 102),Z599,Z599⟩,⟨(R u96 Z1640 96),Z5250,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2425,(R Z5859 u117 117),Z2425,Z2425⟩,⟨Z3375,(R Z6844 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4762 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1820,(R Z5375 u90 90),Z1820,Z1820⟩,⟨Z2617,Z6110,Z2617,Z2617⟩,⟨Z3632,Z7023,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),Z3874,Z7546,(R (R Z191 u67 67) u84 84)⟩,⟨(R u71 Z1163 71),(R (R Z5061 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2126 121),(R Z5562 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2943 57),Z6436,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4248,(R Z7838 u116 116),(R u65 Z422 65)⟩,⟨Z1464,(R (R (R Z5153 u20 20) u84 84) u117 117),Z1464,Z1464⟩,⟨Z2283,(R Z5737 u102 102),Z2283,Z2283⟩,⟨(R u62 Z3182 62),Z6638,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u14 Z657 14),(R (R Z4540 u102 102) u117 117),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u1 Z1678 1),Z5270,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2443,Z5970,Z2443,Z2443⟩,⟨Z3469,Z6892,Z3469,Z3469⟩⟩,⟨⟨(R Z915 u90 90),(R Z4784 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1859,(R (R Z5408 u90 90) u117 117),Z1859,Z1859⟩,⟨Z2656,Z6154,Z2656,Z2656⟩,⟨Z3679,Z7073,Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3758,(R Z7161 u116 116),(R u65 Z20 65)⟩,⟨Z1049,(R Z4822 u117 117),Z1049,Z1049⟩,⟨Z1934,(R Z5459 u102 102),Z1934,Z1934⟩,⟨Z2735,(R Z6288 u116 116),Z2735,Z2735⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4019,(R Z7641 u116 116),(R (R Z298 u78 78) u102 102)⟩,⟨(R u120 (R u96 Z1228 96) 120),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨Z2183,Z5664,Z2183,Z2183⟩,⟨(R u121 Z2963 121),Z6500,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u107 (R u75 Z526 75) 107),(R Z4308 u90 90),(R u107 (R u75 Z526 75) 107),(R u107 (R u75 Z526 75) 107)⟩,⟨Z1565,(R (R Z5186 u20 20) u84 84),Z1565,Z1565⟩,⟨Z2339,(R Z5775 u117 117),Z2339,Z2339⟩,⟨(R Z3234 u64 64),Z6713,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z745 71),Z4644,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1735,(R Z5309 u117 117),Z1735,Z1735⟩,⟨Z2507,Z6018,Z2507,Z2507⟩,⟨Z3534,Z6937,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3801,(R Z7355 u28 28),(R u1 Z41 1)⟩,⟨Z1089,(R Z4857 u102 102),Z1089,Z1089⟩,⟨(R u71 Z2016 71),(R Z5499 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6348,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4152 u20 20) u84 84),(R Z7703 u116 116),(R u71 Z331 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5107 u20 20) u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u107 (R u75 Z2235 75) 107),Z5692,(R u107 (R u75 Z2235 75) 107),(R u107 (R u75 Z2235 75) 107)⟩,⟨(R u121 Z3045 121),(R Z6544 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u75 Z578 75),Z4376,(R u75 Z578 75),(R u75 Z578 75)⟩,⟨Z1591,Z5216,Z1591,Z1591⟩,⟨(R u62 (R u14 Z2368 14) 62),(R Z5834 u117 117),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3333,(R Z6769 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u1 Z814 1),(R Z4719 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1787 u43 43),(R (R Z5359 u90 90) u117 117),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2584,Z6060,Z2584,Z2584⟩,⟨Z3589,(R Z6990 u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3839,(R Z7477 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1132 7),Z4888,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2091 57),(R Z5537 u102 102),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2869,Z6404,Z2869,Z2869⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4197,Z7783,(R u104 (R u71 Z367 71) 104)⟩,⟨(R u75 Z1381 75),(R (R (R Z5138 u20 20) u84 84) u102 102),(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨(R u107 Z2269 107),(R Z5715 u102 102),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6596 u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z615,Z4476,Z615,Z615⟩,⟨(R u96 Z1649 96),(R Z5254 u117 117),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2429,Z5878,Z2429,Z2429⟩,⟨Z3385,(R Z6861 u116 116),Z3385,Z3385⟩⟩,⟨⟨Z869,(R (R Z4767 u20 20) u84 84),Z869,Z869⟩,⟨Z1827,(R Z5380 u90 90),Z1827,Z1827⟩,⟨Z2622,Z6120,Z2622,Z2622⟩,⟨Z3644,Z7056,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3878,(R Z7562 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1171 71),(R (R Z5066 u20 20) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2147,Z5570,Z2147,Z2147⟩,⟨(R u57 Z2947 57),Z6450,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4259 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1472 u30 30),(R (R Z5166 u20 20) u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2295,(R Z5742 u102 102),Z2295,Z2295⟩,⟨(R u126 Z3198 126),(R Z6648 u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R u14 Z675 14) u30 30),Z4560,(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨(R u65 Z1695 65),Z5275,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2454,Z5978,Z2454,Z2454⟩,⟨Z3489,Z6897,Z3489,Z3489⟩⟩,⟨⟨(R Z940 u20 20),(R Z4791 u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1873,(R Z5417 u90 90),Z1873,Z1873⟩,⟨(R Z2660 u116 116),(R Z6162 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3710,Z7078,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3763,(R Z7297 u28 28),(R u65 Z28 65)⟩,⟨(R Z1072 u117 117),Z4839,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1950 u40 40),Z5466,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2743,Z6306,Z2743,Z2743⟩⟩,⟨⟨(R u7 Z314 7),Z4028,(R Z7658 u116 116),(R u7 Z314 7)⟩,⟨(R u57 Z1248 57),(R (R (R Z5091 u20 20) u84 84) u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2188,(R Z5668 u117 117),Z2188,Z2188⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6508,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u107 (R u75 Z538 75) 107),Z4324,(R u107 (R u75 Z538 75) 107),(R u107 (R u75 Z538 75) 107)⟩,⟨(R Z1577 u32 32),(R Z5196 u90 90),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2346,Z5782,Z2346,Z2346⟩,⟨(R Z3259 u128 128),Z6719,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4660 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1746,(R Z5317 u90 90),Z1746,Z1746⟩,⟨(R u121 Z2535 121),Z6028,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3548,Z6942,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3808,Z7366,(R u1 Z45 1)⟩,⟨Z1103,Z4862,Z1103,Z1103⟩,⟨(R u71 Z2022 71),(R Z5521 u102 102),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2837,Z6356,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4167 u20 20) u84 84),Z7719,(R u7 Z335 7)⟩,⟨(R Z1363 u28 28),(R (R (R Z5111 u20 20) u84 84) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2254,Z5697,Z2254,Z2254⟩,⟨(R u121 Z3055 121),(R (R Z6562 u28 28) u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u75 Z582 75),Z4404,(R u75 Z582 75),(R u75 Z582 75)⟩,⟨Z1597,Z5223,Z1597,Z1597⟩,⟨(R (R Z2396 u78 78) u102 102),Z5842,(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨Z3351,(R Z6791 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z4751 u20 20) u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1791 u43 43),(R (R Z5365 u90 90) u102 102),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2596,Z6072,Z2596,Z2596⟩,⟨Z3595,(R (R Z6999 u28 28) u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3860,(R Z7502 u28 28),(R Z162 u20 20)⟩,⟨(R u7 Z1141 7),Z4896,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2105 u43 43),Z5544,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u120 (R u104 Z2920 104) 120),(R Z6411 u28 28),(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩⟩,⟨⟨Z387,(R Z4211 u102 102),(R Z7813 u116 116),Z387⟩,⟨(R u96 Z1426 96),(R (R (R Z5143 u20 20) u84 84) u102 102),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u107 Z2274 107),(R Z5727 u102 102),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6614,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z644,(R Z4499 u117 117),Z644,Z644⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5260 u102 102),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u107 Z2433 107),Z5918,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3443,(R Z6879 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R Z887 u20 20),Z4772,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1834,(R Z5395 u90 90),Z1834,Z1834⟩,⟨Z2631,(R Z6130 u28 28),Z2631,Z2631⟩,⟨Z3651,Z7061,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3882,(R Z7588 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1177,(R (R Z5071 u20 20) u84 84),Z1177,Z1177⟩,⟨Z2157,(R Z5577 u117 117),Z2157,Z2157⟩,⟨(R u121 Z2951 121),Z6462,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u14 Z453 14),(R (R Z4271 u90 90) u102 102),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1487,(R (R Z5171 u20 20) u84 84),Z1487,Z1487⟩,⟨Z2310,(R (R Z5748 u102 102) u117 117),Z2310,Z2310⟩,⟨(R u126 Z3206 126),Z6664,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z705,(R Z4575 u117 117),Z705,Z705⟩,⟨(R u65 Z1703 65),(R Z5288 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2478 u40 40) u64 64),Z5988,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3501,Z6918,Z3501,Z3501⟩⟩,⟨⟨Z961,(R Z4797 u90 90),Z961,Z961⟩,⟨Z1885,Z5444,Z1885,Z1885⟩,⟨(R Z2664 u116 116),Z6236,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3725,Z7091,Z3725,Z3725⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3737,(R Z7131 u28 28),(R u1 Z7 1)⟩,⟨(R Z969 u67 67),Z4811,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1897,(R Z5450 u117 117),Z1897,Z1897⟩,⟨Z2680,(R Z6256 u28 28),Z2680,Z2680⟩⟩,⟨⟨(R u14 Z265 14),(R (R Z3980 u20 20) u84 84),(R Z7594 u28 28),(R u14 Z265 14)⟩,⟨(R (R (R Z1207 u20 20) u32 32) u56 56),(R (R (R (R Z5077 u20 20) u84 84) u90 90) u102 102),(R (R (R Z1207 u20 20) u32 32) u56 56),(R (R (R Z1207 u20 20) u32 32) u56 56)⟩,⟨Z2164,(R Z5655 u102 102),Z2164,Z2164⟩,⟨(R u121 Z2956 121),Z6478,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4284 u90 90),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1498,(R (R Z5177 u20 20) u84 84),Z1498,Z1498⟩,⟨Z2320,Z5763,Z2320,Z2320⟩,⟨Z3211,(R Z6696 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u7 Z720 7),Z4588,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1720,Z5297,Z1720,Z1720⟩,⟨Z2487,Z5998,Z2487,Z2487⟩,⟨Z3519,Z6924,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3782,Z7303,(R u65 Z33 65)⟩,⟨Z1077,(R Z4845 u117 117),Z1077,Z1077⟩,⟨(R u7 Z1995 7),Z5482,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2780 62),Z6316,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4127 u20 20) u84 84) u90 90),Z7674,(R u71 Z320 71)⟩,⟨(R u121 Z1277 121),(R (R Z5097 u20 20) u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 (R u75 Z2224 75) 107),Z5682,(R u107 (R u75 Z2224 75) 107),(R u107 (R u75 Z2224 75) 107)⟩,⟨Z3018,Z6524,Z3018,Z3018⟩⟩,⟨⟨Z561,Z4340,Z561,Z561⟩,⟨(R u96 Z1583 96),(R Z5203 u90 90),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u62 Z2356 62),Z5822,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3318,(R Z6729 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u96 Z790 96),Z4688,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R Z1759 u102 102),(R Z5338 u90 90),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2556 u117 117),Z6044,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3568,(R Z6957 u116 116),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3823,(R Z7413 u28 28),(R u65 Z66 65)⟩,⟨Z1123,Z4877,Z1123,Z1123⟩,⟨(R u120 (R u104 Z2073 104) 120),Z5527,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R Z2849 u56 56),Z6376,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4183 u20 20) u84 84),(R Z7747 u28 28),(R u7 Z342 7)⟩,⟨(R u75 Z1370 75),(R (R Z5130 u20 20) u84 84),(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨Z2259,(R Z5704 u117 117),Z2259,Z2259⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6576,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z590,Z4416,Z590,Z590⟩,⟨(R u96 Z1635 96),Z5234,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2415,(R Z5853 u117 117),Z2415,Z2415⟩,⟨Z3359,(R Z6819 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4758 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u107 Z1808 107),(R (R Z5371 u90 90) u102 102),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2611,(R Z6095 u116 116),Z2611,Z2611⟩,⟨Z3611,Z7018,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),Z3866,(R Z7524 u28 28),(R (R Z188 u67 67) u84 84)⟩,⟨(R u7 Z1149 7),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5559,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z2940 57),Z6424,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R Z4239 u117 117),Z7829,(R u75 (R u65 Z415 65) 75)⟩,⟨Z1447,(R (R Z5150 u20 20) u84 84),Z1447,Z1447⟩,⟨Z2279,(R Z5733 u102 102),Z2279,Z2279⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6628,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u14 Z653 14),(R Z4528 u102 102),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u1 Z1672 1),(R Z5266 u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u107 Z2439 107),Z5956,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3455,Z6889,Z3455,Z3455⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z4780 u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u104 Z1851 104),(R (R Z5404 u90 90) u117 117),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2651,Z6142,Z2651,Z2651⟩,⟨Z3674,Z7068,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3752,Z7152,(R u1 Z16 1)⟩,⟨Z1044,Z4816,Z1044,Z1044⟩,⟨(R (R Z1922 u102 102) u117 117),(R Z5456 u102 102),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨Z2723,Z6272,Z2723,Z2723⟩⟩,⟨⟨(R Z294 u78 78),(R Z4008 u102 102),(R Z7628 u116 116),(R Z294 u78 78)⟩,⟨(R u96 Z1222 96),(R (R (R Z5082 u20 20) u84 84) u90 90),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2175,(R (R Z5659 u102 102) u117 117),Z2175,Z2175⟩,⟨(R u121 Z2960 121),Z6492,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z4299 u90 90) u117 117),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u126 (R u96 Z1541 96) 126),(R (R Z5182 u20 20) u84 84),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨Z2330,Z5772,Z2330,Z2330⟩,⟨Z3231,(R Z6704 u116 116),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z739 71),Z4632,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1729,Z5302,Z1729,Z1729⟩,⟨(R u104 Z2495 104),Z6008,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3528,(R Z6930 u116 116),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3789,(R Z7322 u28 28),(R u1 Z37 1)⟩,⟨Z1083,(R Z4852 u102 102),Z1083,Z1083⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5492,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u62 Z2792 62),Z6328,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4136 u20 20) u84 84),(R Z7690 u28 28),(R u71 Z325 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5103 u20 20) u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u107 (R u75 Z2230 75) 107),Z5688,(R u107 (R u75 Z2230 75) 107),(R u107 (R u75 Z2230 75) 107)⟩,⟨(R u57 Z3029 57),(R Z6536 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u75 Z575 75),Z4348,(R u75 Z575 75),(R u75 Z575 75)⟩,⟨(R u96 Z1588 96),Z5210,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z5828 u117 117),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3325,Z6744,Z3325,Z3325⟩⟩,⟨⟨(R u96 Z804 96),Z4708,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R Z1763 u102 102),(R Z5356 u90 90),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2579,Z6054,Z2579,Z2579⟩,⟨Z3574,Z6978,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3833,(R (R Z7451 u28 28) u116 116),(R u65 Z70 65)⟩,⟨Z1127,Z4884,Z1127,Z1127⟩,⟨(R u104 (R Z2078 u102 102) 104),(R Z5534 u102 102),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u120 Z2858 120),(R Z6394 u116 116),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4188 u20 20) u84 84),(R Z7753 u28 28),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1376,(R (R (R Z5134 u20 20) u84 84) u117 117),Z1376,Z1376⟩,⟨(R Z2264 u43 43),(R Z5711 u102 102),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6590,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u14 Z603 14),(R Z4472 u102 102),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨(R u96 Z1643 96),Z5251,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2426 u43 43),Z5862,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3380,(R (R Z6846 u28 28) u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4763 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1821,(R Z5376 u90 90),Z1821,Z1821⟩,⟨Z2618,Z6112,Z2618,Z2618⟩,⟨Z3633,(R Z7025 u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),Z3875,Z7548,(R (R Z192 u67 67) u84 84)⟩,⟨(R u71 Z1165 71),(R (R (R Z5062 u20 20) u84 84) u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2128 121),Z5564,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2944 57),Z6440,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),Z4252,Z7839,(R u75 (R u65 Z424 65) 75)⟩,⟨(R Z1469 u30 30),(R (R Z5155 u20 20) u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2284,(R Z5738 u102 102),Z2284,Z2284⟩,⟨(R u62 Z3191 62),Z6640,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u14 Z661 14),(R Z4547 u102 102),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R u65 Z1689 65),Z5271,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u107 Z2444 107),Z5972,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3471,Z6893,Z3471,Z3471⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z4785 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u104 Z1862 104),(R Z5411 u90 90),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2657,Z6156,Z2657,Z2657⟩,⟨Z3706,Z7074,Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3759,(R Z7168 u116 116),(R u65 Z21 65)⟩,⟨Z1051,Z4824,Z1051,Z1051⟩,⟨(R Z1945 u40 40),(R (R Z5460 u102 102) u117 117),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2738,Z6292,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z304 7),Z4020,(R Z7645 u28 28),(R u7 Z304 7)⟩,⟨Z1235,(R (R (R Z5087 u20 20) u84 84) u90 90),Z1235,Z1235⟩,⟨Z2185,Z5665,Z2185,Z2185⟩,⟨(R u121 Z2964 121),Z6502,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u107 (R u75 Z529 75) 107),(R Z4311 u90 90),(R u107 (R u75 Z529 75) 107),(R u107 (R u75 Z529 75) 107)⟩,⟨Z1566,(R (R (R Z5188 u20 20) u84 84) u117 117),Z1566,Z1566⟩,⟨Z2342,Z5777,Z2342,Z2342⟩,⟨Z3254,Z6715,Z3254,Z3254⟩⟩,⟨⟨(R u71 Z746 71),Z4645,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1736,Z5312,Z1736,Z1736⟩,⟨(R u57 Z2509 57),Z6020,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3545,Z6938,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3803,(R Z7356 u28 28),(R u1 Z42 1)⟩,⟨Z1095,(R Z4858 u102 102),Z1095,Z1095⟩,⟨(R u71 Z2018 71),Z5502,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z2816 126),Z6350,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4160 u20 20) u84 84),Z7712,(R u71 Z332 71)⟩,⟨Z1341,(R (R Z5108 u20 20) u84 84),Z1341,Z1341⟩,⟨(R u107 Z2236 107),Z5693,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u121 Z3046 121),(R Z6548 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u75 Z579 75),Z4383,(R u75 Z579 75),(R u75 Z579 75)⟩,⟨Z1592,Z5217,Z1592,Z1592⟩,⟨(R u126 Z2377 126),Z5838,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3337,Z6770,Z3337,Z3337⟩⟩,⟨⟨(R u1 Z817 1),(R Z4720 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1788,(R Z5361 u90 90),Z1788,Z1788⟩,⟨Z2585,(R Z6062 u28 28),Z2585,Z2585⟩,⟨Z3591,(R Z6992 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3854,(R Z7484 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1135 7),Z4889,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2093 57),(R (R Z5538 u102 102) u117 117),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z2877 u117 117),Z6406,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u71 Z368 71),Z4200,(R Z7792 u116 116),(R u71 Z368 71)⟩,⟨(R u75 Z1384 75),(R (R (R Z5140 u20 20) u84 84) u102 102),(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨(R u107 Z2270 107),(R Z5716 u102 102),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3120 u128 128),Z6600,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z625,Z4484,Z625,Z625⟩,⟨(R (R u96 Z1654 96) u128 128),Z5256,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2430,Z5883,Z2430,Z2430⟩,⟨Z3386,Z6865,Z3386,Z3386⟩⟩,⟨⟨Z873,(R Z4768 u90 90),Z873,Z873⟩,⟨Z1828,(R Z5381 u90 90),Z1828,Z1828⟩,⟨Z2623,Z6124,Z2623,Z2623⟩,⟨Z3645,(R Z7058 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3879,Z7563,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1172 71),(R (R Z5067 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2149,Z5572,Z2149,Z2149⟩,⟨(R u57 Z2948 57),Z6452,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4260 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1475,(R (R Z5167 u20 20) u84 84),Z1475,Z1475⟩,⟨Z2299,(R (R Z5743 u102 102) u117 117),Z2299,Z2299⟩,⟨(R u126 Z3199 126),Z6650,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R u14 Z676 14) u30 30),Z4564,(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨(R u65 Z1698 65),Z5276,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2461,Z5980,Z2461,Z2461⟩,⟨Z3491,Z6898,Z3491,Z3491⟩⟩,⟨⟨(R Z942 u20 20),(R Z4792 u90 90),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1876,Z5419,Z1876,Z1876⟩,⟨(R Z2661 u116 116),(R Z6164 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3712,(R Z7080 u116 116),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3775,Z7298,(R u65 Z29 65)⟩,⟨(R Z1073 u117 117),Z4841,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1977,Z5467,Z1977,Z1977⟩,⟨Z2744,Z6308,Z2744,Z2744⟩⟩,⟨⟨(R u7 Z315 7),(R Z4036 u117 117),Z7661,(R u7 Z315 7)⟩,⟨(R u57 Z1253 57),(R (R Z5092 u20 20) u84 84),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u107 Z2217 107),Z5670,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6512,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u75 (R Z540 u67 67) 75),(R Z4328 u102 102),(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨Z1579,(R (R Z5197 u90 90) u102 102),Z1579,Z1579⟩,⟨Z2347,(R Z5784 u117 117),Z2347,Z2347⟩,⟨(R Z3260 u128 128),Z6720,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z758,Z4667,Z758,Z758⟩,⟨Z1752,(R Z5320 u90 90),Z1752,Z1752⟩,⟨(R u121 Z2541 121),Z6029,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3550,Z6947,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3809,Z7377,(R u65 Z62 65)⟩,⟨Z1105,Z4863,Z1105,Z1105⟩,⟨(R u71 Z2023 71),Z5522,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2839,Z6358,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4168 u20 20) u84 84),(R Z7737 u28 28),(R u7 Z336 7)⟩,⟨(R (R Z1364 u11 11) u28 28),(R (R Z5113 u20 20) u84 84),(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨Z2255,(R Z5698 u117 117),Z2255,Z2255⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z6568 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z583,(R Z4405 u117 117),Z583,Z583⟩,⟨Z1598,(R Z5224 u102 102),Z1598,Z1598⟩,⟨Z2401,(R Z5843 u117 117),Z2401,Z2401⟩,⟨Z3352,Z6794,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4752 u20 20) u84 84) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u107 Z1793 107),(R (R Z5366 u90 90) u102 102),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2605,Z6074,Z2605,Z2605⟩,⟨Z3596,(R Z7000 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z163,Z3861,Z7508,Z163⟩,⟨(R u7 Z1143 7),Z4897,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5545,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z6412 u28 28),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),Z4216,Z7819,(R u1 Z392 1)⟩,⟨(R u96 Z1427 96),(R (R (R (R Z5144 u20 20) u84 84) u102 102) u117 117),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u107 Z2275 107),(R (R Z5728 u102 102) u117 117),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6616,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4500 u117 117),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5261 u102 102),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u107 Z2434 107),Z5930,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3446,Z6885,Z3446,Z3446⟩⟩,⟨⟨Z889,(R Z4773 u102 102),Z889,Z889⟩,⟨Z1838,(R Z5396 u90 90),Z1838,Z1838⟩,⟨Z2632,(R Z6132 u28 28),Z2632,Z2632⟩,⟨Z3661,Z7062,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3883,(R Z7589 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1182,(R (R Z5072 u20 20) u84 84),Z1182,Z1182⟩,⟨Z2159,Z5580,Z2159,Z2159⟩,⟨(R u121 Z2952 121),Z6464,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z456,(R (R Z4272 u90 90) u102 102),Z456,Z456⟩,⟨Z1490,(R (R Z5172 u20 20) u84 84),Z1490,Z1490⟩,⟨Z2313,(R (R Z5749 u102 102) u117 117),Z2313,Z2313⟩,⟨(R u126 Z3207 126),(R Z6668 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4576 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1704 65),Z5290,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2480 u40 40) u64 64),(R Z5990 u28 28),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3503,Z6920,Z3503,Z3503⟩⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z4798 u90 90),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1888,Z5446,Z1888,Z1888⟩,⟨Z2665,Z6240,Z2665,Z2665⟩,⟨Z3727,(R Z7097 u28 28),Z3727,Z3727⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3738,(R Z7133 u28 28),(R u1 Z13 1)⟩,⟨Z1023,Z4812,Z1023,Z1023⟩,⟨(R Z1919 u102 102),Z5452,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2689 u20 20) u56 56),Z6260,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R u14 Z267 14),(R Z3988 u90 90),(R (R Z7595 u28 28) u116 116),(R u14 Z267 14)⟩,⟨(R u96 Z1210 96),(R (R (R Z5078 u20 20) u84 84) u90 90),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2167,(R Z5656 u102 102),Z2167,Z2167⟩,⟨(R u121 Z2957 121),Z6480,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4288 u90 90),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1499,(R (R Z5178 u20 20) u84 84),Z1499,Z1499⟩,⟨Z2323,(R Z5764 u117 117),Z2323,Z2323⟩,⟨Z3228,Z6698,Z3228,Z3228⟩⟩,⟨⟨(R u7 Z725 7),Z4623,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1723,Z5298,Z1723,Z1723⟩,⟨(R u104 Z2489 104),Z6000,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3521,Z6925,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3783,(R Z7305 u116 116),(R (R u65 Z34 65) u67 67)⟩,⟨Z1079,Z4847,Z1079,Z1079⟩,⟨(R u7 Z1996 7),Z5488,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z2781 62),Z6318,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4128 u20 20) u84 84) u90 90),(R Z7676 u116 116),(R u71 Z321 71)⟩,⟨(R u121 Z1279 121),(R (R (R Z5098 u20 20) u84 84) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 (R u75 Z2225 75) 107),(R Z5683 u117 117),(R u107 (R u75 Z2225 75) 107),(R u107 (R u75 Z2225 75) 107)⟩,⟨(R u57 Z3019 57),(R Z6526 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z564,Z4343,Z564,Z564⟩,⟨(R u96 Z1584 96),(R (R Z5204 u90 90) u117 117),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z5824 u117 117),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3319,Z6732,Z3319,Z3319⟩⟩,⟨⟨(R u96 Z794 96),Z4691,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R Z1760 u102 102),(R Z5339 u90 90),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2560,Z6046,Z2560,Z2560⟩,⟨Z3569,(R Z6961 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3824,(R Z7444 u28 28),(R u65 Z67 65)⟩,⟨Z1124,Z4881,Z1124,Z1124⟩,⟨(R u104 Z2074 104),(R Z5528 u117 117),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R Z2850 u56 56),Z6380,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4184 u20 20) u84 84),(R Z7748 u28 28),(R u71 Z361 71)⟩,⟨Z1372,(R (R Z5131 u20 20) u84 84),Z1372,Z1372⟩,⟨Z2260,Z5707,Z2260,Z2260⟩,⟨Z3071,Z6580,Z3071,Z3071⟩⟩,⟨⟨Z592,Z4420,Z592,Z592⟩,⟨(R u96 Z1637 96),(R Z5247 u102 102),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2417,Z5856,Z2417,Z2417⟩,⟨Z3372,(R Z6829 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4760 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1814 u67 67),(R (R Z5372 u90 90) u102 102),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R Z2612 u116 116),Z6100,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3613,(R Z7020 u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3868,(R (R Z7529 u28 28) u116 116),(R Z189 u67 67)⟩,⟨(R u71 Z1158 71),(R (R Z5058 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5560,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u57 Z2941 57),Z6428,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4240 u117 117),Z7831,(R u65 Z418 65)⟩,⟨Z1459,(R (R Z5151 u20 20) u84 84),Z1459,Z1459⟩,⟨Z2280,(R (R Z5734 u102 102) u117 117),Z2280,Z2280⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6630,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u14 Z654 14),(R Z4531 u102 102),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u1 Z1674 1),(R Z5267 u102 102),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u107 Z2440 107),Z5958,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3456,Z6890,Z3456,Z3456⟩⟩,⟨⟨(R Z913 u84 84),Z4782,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u104 Z1855 104),(R Z5406 u90 90),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2652,Z6144,Z2652,Z2652⟩,⟨Z3675,Z7070,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3754,Z7154,(R u1 Z17 1)⟩,⟨Z1046,Z4819,Z1046,Z1046⟩,⟨(R Z1923 u117 117),(R Z5457 u102 102),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2729,Z6280,Z2729,Z2729⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4011,(R Z7633 u28 28),(R (R Z295 u78 78) u102 102)⟩,⟨(R u120 (R u96 Z1223 96) 120),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨Z2177,(R Z5661 u102 102),Z2177,Z2177⟩,⟨(R u121 Z2961 121),(R Z6496 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R Z4300 u90 90) u117 117),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1553,(R (R (R Z5183 u20 20) u84 84) u117 117),Z1553,Z1553⟩,⟨Z2334,Z5773,Z2334,Z2334⟩,⟨(R Z3232 u64 64),Z6708,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4633 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1731,Z5306,Z1731,Z1731⟩,⟨(R u104 Z2498 104),Z6014,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3531,Z6934,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3799,(R Z7333 u28 28),(R u1 Z38 1)⟩,⟨Z1086,(R Z4853 u102 102),Z1086,Z1086⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5495 u117 117),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R Z2795 u56 56),Z6340,(R Z2795 u56 56),(R Z2795 u56 56)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4144 u20 20) u84 84),(R (R Z7695 u28 28) u116 116),(R u71 Z326 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5104 u20 20) u84 84) u102 102),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u107 (R u75 Z2233 75) 107),(R Z5689 u117 117),(R u107 (R u75 Z2233 75) 107),(R u107 (R u75 Z2233 75) 107)⟩,⟨(R u57 Z3031 57),(R Z6538 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u75 Z576 75),(R Z4356 u117 117),(R u75 Z576 75),(R u75 Z576 75)⟩,⟨(R u96 Z1589 96),(R Z5211 u102 102),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u62 Z2365 62),Z5831,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3326,(R Z6746 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R Z806 u78 78),(R Z4715 u117 117),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R Z1764 u102 102),(R Z5357 u90 90),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2581,Z6056,Z2581,Z2581⟩,⟨Z3575,(R Z6980 u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3835,Z7468,(R u65 Z71 65)⟩,⟨Z1128,(R Z4885 u117 117),Z1128,Z1128⟩,⟨Z2083,(R Z5535 u102 102),Z2083,Z2083⟩,⟨(R u120 Z2859 120),Z6398,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4192 u90 90),(R (R Z7757 u28 28) u116 116),(R u71 Z365 71)⟩,⟨(R u75 Z1377 75),(R (R Z5136 u20 20) u84 84),(R u75 Z1377 75),(R u75 Z1377 75)⟩,⟨(R Z2266 u43 43),(R Z5712 u102 102),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6592,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u14 Z606 14),Z4473,(R u14 Z606 14),(R u14 Z606 14)⟩,⟨(R u96 Z1644 96),Z5252,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2427 u43 43),(R Z5865 u117 117),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3382,Z6856,Z3382,Z3382⟩⟩,⟨⟨Z859,(R (R (R Z4764 u20 20) u84 84) u117 117),Z859,Z859⟩,⟨Z1822,(R Z5377 u90 90),Z1822,Z1822⟩,⟨Z2619,Z6114,Z2619,Z2619⟩,⟨Z3641,(R Z7032 u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z194,Z3876,Z7551,Z194⟩,⟨(R u71 Z1167 71),(R (R Z5063 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2136,Z5565,Z2136,Z2136⟩,⟨(R u57 Z2945 57),(R Z6444 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R Z4255 u90 90),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨(R Z1470 u30 30),(R (R Z5156 u20 20) u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2287,(R (R Z5739 u102 102) u117 117),Z2287,Z2287⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6644,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u14 Z663 14),(R Z4548 u102 102),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u65 Z1692 65),Z5272,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u107 Z2446 107),Z5974,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3472,Z6894,Z3472,Z3472⟩⟩,⟨⟨Z917,(R Z4787 u90 90),Z917,Z917⟩,⟨(R Z1868 u116 116),(R (R Z5413 u90 90) u117 117),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2658,Z6158,Z2658,Z2658⟩,⟨Z3707,Z7075,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3760,(R Z7172 u116 116),(R u65 Z22 65)⟩,⟨Z1054,Z4825,Z1054,Z1054⟩,⟨(R Z1948 u40 40),(R Z5462 u102 102),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2740,Z6300,Z2740,Z2740⟩⟩,⟨⟨(R u7 Z305 7),Z4023,(R Z7648 u28 28),(R u7 Z305 7)⟩,⟨(R u57 Z1239 57),(R (R Z5088 u20 20) u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2186,Z5666,Z2186,Z2186⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6504,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u75 Z531 75),(R Z4312 u90 90),(R u75 Z531 75),(R u75 Z531 75)⟩,⟨Z1569,(R (R (R Z5189 u20 20) u84 84) u117 117),Z1569,Z1569⟩,⟨Z2344,Z5778,Z2344,Z2344⟩,⟨Z3257,Z6716,Z3257,Z3257⟩⟩,⟨⟨(R u75 (R u71 Z748 71) 75),Z4648,(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨Z1740,(R Z5315 u90 90),Z1740,Z1740⟩,⟨(R u57 Z2512 57),(R Z6022 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3546,Z6939,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3805,(R Z7358 u28 28),(R u1 Z43 1)⟩,⟨(R Z1101 u30 30),Z4860,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2019 71),(R Z5504 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2825,Z6352,Z2825,Z2825⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z4163 u20 20) u84 84),Z7714,(R u71 (R Z333 u67 67) 71)⟩,⟨Z1352,(R (R Z5109 u20 20) u84 84),Z1352,Z1352⟩,⟨Z2242,(R Z5694 u117 117),Z2242,Z2242⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6554 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u75 Z580 75),Z4384,(R u75 Z580 75),(R u75 Z580 75)⟩,⟨Z1594,(R Z5218 u117 117),Z1594,Z1594⟩,⟨(R u126 Z2380 126),(R Z5839 u117 117),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3339,Z6775,Z3339,Z3339⟩⟩,⟨⟨(R u1 Z823 1),Z4731,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1789 u43 43),(R Z5362 u90 90),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2586,(R Z6064 u28 28),Z2586,Z2586⟩,⟨Z3593,(R Z6994 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3858,(R Z7486 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1137 7),Z4893,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2100 57),(R Z5540 u102 102),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u120 Z2908 120),Z6408,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4205,Z7799,(R u104 (R u71 Z369 71) 104)⟩,⟨(R u75 Z1386 75),(R (R (R Z5141 u20 20) u84 84) u102 102),(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨(R u107 Z2271 107),(R Z5725 u102 102),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6602,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z637,Z4488,Z637,Z637⟩,⟨(R (R u96 Z1655 96) u128 128),Z5257,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2431,Z5898,Z2431,Z2431⟩,⟨Z3388,(R Z6867 u116 116),Z3388,Z3388⟩⟩,⟨⟨Z882,Z4769,Z882,Z882⟩,⟨Z1832,(R Z5390 u90 90),Z1832,Z1832⟩,⟨Z2626,Z6126,Z2626,Z2626⟩,⟨Z3647,Z7059,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3880,(R Z7568 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1174 71),(R (R Z5068 u20 20) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2151,(R Z5573 u117 117),Z2151,Z2151⟩,⟨(R u121 Z2949 121),(R Z6456 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z440,(R Z4267 u90 90),Z440,Z440⟩,⟨Z1484,(R (R (R Z5168 u20 20) u84 84) u117 117),Z1484,Z1484⟩,⟨Z2304,(R Z5745 u102 102),Z2304,Z2304⟩,⟨(R u126 Z3204 126),Z6652,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z4567,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨(R u65 Z1700 65),Z5286,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2475 u40 40) u64 64),Z5984,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3498,(R Z6899 u116 116),Z3498,Z3498⟩⟩,⟨⟨Z943,(R Z4793 u90 90),Z943,Z943⟩,⟨Z1877,Z5425,Z1877,Z1877⟩,⟨(R Z2662 u116 116),Z6166,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3713,Z7081,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3776,Z7299,(R u65 Z30 65)⟩,⟨(R Z1074 u117 117),Z4842,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1990 7),Z5468,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2745,(R Z6310 u28 28),Z2745,Z2745⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4121 u20 20) u84 84),Z7667,(R u7 Z316 7)⟩,⟨(R u57 Z1254 57),(R (R Z5094 u20 20) u84 84),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u107 (R u75 Z2219 75) 107),Z5671,(R u107 (R u75 Z2219 75) 107),(R u107 (R u75 Z2219 75) 107)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6518,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z546,Z4331,Z546,Z546⟩,⟨(R u96 Z1580 96),(R Z5198 u90 90),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2348,(R Z5785 u117 117),Z2348,Z2348⟩,⟨(R Z3261 u128 128),(R Z6721 u28 28),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u14 Z762 14),Z4672,(R u14 Z762 14),(R u14 Z762 14)⟩,⟨Z1753,(R Z5321 u90 90),Z1753,Z1753⟩,⟨(R u121 Z2542 121),Z6030,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3563,(R Z6949 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3817,Z7384,(R u65 Z63 65)⟩,⟨Z1107,(R Z4864 u117 117),Z1107,Z1107⟩,⟨(R u104 Z2061 104),Z5524,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z2840,Z6360,Z2840,Z2840⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4171 u20 20) u84 84),(R (R Z7739 u28 28) u116 116),(R u7 Z337 7)⟩,⟨(R (R Z1365 u11 11) u28 28),(R (R Z5114 u20 20) u84 84),(R (R Z1365 u11 11) u28 28),(R (R Z1365 u11 11) u28 28)⟩,⟨Z2256,Z5700,Z2256,Z2256⟩,⟨(R u121 Z3057 121),Z6570,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z586,(R Z4407 u117 117),Z586,Z586⟩,⟨Z1605,Z5227,Z1605,Z1605⟩,⟨Z2403,Z5846,Z2403,Z2403⟩,⟨Z3353,Z6795,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4753 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u107 Z1796 107),(R (R Z5367 u90 90) u102 102),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R Z2607 u116 116),Z6076,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3606,Z7005,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3862,(R Z7510 u116 116),(R Z164 u20 20)⟩,⟨(R u7 Z1145 7),(R Z4899 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2115 121),(R Z5547 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2933 57),Z6416,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4224,Z7820,(R u1 Z396 1)⟩,⟨Z1430,(R (R (R Z5146 u20 20) u84 84) u102 102),Z1430,Z1430⟩,⟨(R u107 Z2276 107),(R Z5730 u102 102),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6618,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z647 u78 78),Z4512,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1659,(R Z5262 u102 102),Z1659,Z1659⟩,⟨Z2435,Z5942,Z2435,Z2435⟩,⟨Z3451,Z6886,Z3451,Z3451⟩⟩,⟨⟨Z897,Z4774,Z897,Z897⟩,⟨(R u104 Z1845 104),(R Z5398 u90 90),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2633,Z6134,Z2633,Z2633⟩,⟨Z3663,Z7064,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3884,(R Z7590 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R (R Z5073 u20 20) u84 84) u90 90),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2161,(R Z5583 u117 117),Z2161,Z2161⟩,⟨(R u121 Z2953 121),Z6466,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u14 Z459 14),(R Z4275 u90 90),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1495,(R (R Z5173 u20 20) u84 84),Z1495,Z1495⟩,⟨Z2316,(R Z5752 u102 102),Z2316,Z2316⟩,⟨(R u126 Z3208 126),Z6672,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z713 7),Z4583,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1706,Z5292,Z1706,Z1706⟩,⟨(R u104 Z2482 104),(R Z5992 u28 28),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3505,Z6921,Z3505,Z3505⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z4803,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1893,Z5447,Z1893,Z1893⟩,⟨Z2668,Z6244,Z2668,Z2668⟩,⟨Z3729,Z7114,Z3729,Z3729⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38559 ok38559)
