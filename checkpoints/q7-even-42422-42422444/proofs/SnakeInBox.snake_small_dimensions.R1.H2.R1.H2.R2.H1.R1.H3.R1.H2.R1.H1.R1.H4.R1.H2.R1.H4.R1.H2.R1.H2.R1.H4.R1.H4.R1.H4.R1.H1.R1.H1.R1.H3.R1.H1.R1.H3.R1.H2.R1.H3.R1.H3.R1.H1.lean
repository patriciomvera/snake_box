import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s39380 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195179) (lf 57349) (lf 57349)) (node (lf 4228128799) (lf 125353654681700) (lf 4228128799) (lf 4228128799)) (node (lf 12550758555) (lf 1053947878135644224) (lf 12550758555) (lf 12550758555)) (node (lf 14966907031) (lf 7453250292487068925960) (lf 14966907031) (lf 14966907031))) (node (node (lf 13490004101) (lf 837755301658050588) (lf 13490004101) (lf 13490004101)) (node (lf 55528894275619) (lf 1144024266984898588) (lf 55528894275619) (lf 55528894275619)) (node (lf 5033746499) (lf 1080973874214862906) (lf 5033746499) (lf 5033746499)) (node (lf 53332622835744) (lf 1071957875780075532) (lf 53332622835744) (lf 53332622835744))) (node (node (lf 3288473609) (lf 98964099989515) (lf 3288473609) (lf 3288473609)) (node (lf 6862972516324592599178) (lf 1026930677746794540) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1663051) (lf 1026937276695609428) (lf 1663051) (lf 1663051)) (node (lf 62129856929839) (lf 909828290939273254) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 12282224791) (lf 105562445381696) (lf 12282224791) (lf 12282224791)) (node (lf 132503030833297) (lf 8633941016587685855284) (lf 132503030833297) (lf 132503030833297)) (node (lf 62128917192783) (lf 8634103167064992415834) (lf 62128917192783) (lf 62128917192783)) (lf 17114710238))) (node (node (node (lf 1335429) (lf 3342661) (lf 1335429) (lf 1335429)) (node (lf 14966579351) (lf 9371720694350722990108) (lf 14966579351) (lf 14966579351)) (node (lf 864793395117523100) (lf 1026932877441138764) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 51683154018330) (lf 5682263784414951669772) (lf 51683154018330) (lf 51683154018330))) (node (node (lf 24740957888517) (lf 810742494416699403) (lf 24740957888517) (lf 24740957888517)) (node (lf 15369281669) (lf 8412724189696705167388) (lf 15369281669) (lf 15369281669)) (node (lf 11953940561512599404548) (lf 8634085135074296856634) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1859747) (lf 828759098526138390) (lf 1859747) (lf 1859747))) (node (node (lf 1204243) (lf 119858981978123) (lf 1204243) (lf 1204243)) (node (lf 11611234469) (lf 8634031084182186917932) (lf 11611234469) (lf 11611234469)) (node (lf 129207314768067) (lf 1053967670552903780) (lf 129207314768067) (lf 129207314768067)) (node (lf 140203907735727) (lf 101166881636400) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1269787) (lf 128656283328618) (lf 1269787) (lf 1269787)) (node (lf 12550856883) (lf 8633995059783214399540) (lf 12550856883) (lf 12550856883)) (node (lf 123709085556937) (lf 1144037459111116896) (lf 123709085556937) (lf 123709085556937)) (lf 3260681))) (node (node (node (lf 1409392645) (lf 3178841) (lf 1409392645) (lf 1409392645)) (node (lf 123705863954589) (lf 918834390011314204) (lf 123705863954589) (lf 123705863954589)) (node (lf 140200686117023) (lf 1144034164334379098) (lf 140200686117023) (lf 140200686117023)) (node (lf 69825498701903) (lf 5682272791614206427148) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 253969) (lf 1026915282369413164) (lf 253969) (lf 253969)) (node (lf 11208532105) (lf 7084360466799689891884) (lf 11208532105) (lf 11208532105)) (node (lf 117111747289221) (lf 109964048662592) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369535652) (lf 7674611231267590848538) (lf 15369535652) (lf 15369535652))) (node (node (lf 46731190509587) (lf 139650191679614) (lf 46731190509587) (lf 46731190509587)) (node (lf 7449600047) (lf 9371972904725949218860) (lf 7449600047) (lf 7449600047)) (node (lf 114912724082829) (lf 1008918474770874444) (lf 114912724082829) (lf 114912724082829)) (lf 62129789599792)) (node (node (lf 120407194820755) (lf 112158239719435) (lf 120407194820755) (lf 120407194820755)) (node (lf 101716973625493) (lf 9371927873127721943092) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728595) (lf 6493884492663606050824) (lf 1728595) (lf 1728595)) (lf 3195157))) (node (node (node (lf 73735) (lf 3162479) (lf 73735) (lf 73735)) (node (lf 2617548835) (lf 7527136358968959959068) (lf 2617548835) (lf 2617548835)) (node (lf 4362584112) (lf 900825491073138746) (lf 4362584112) (lf 4362584112)) (node (lf 140202833862815) (lf 738667311682322444) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 1302667) (lf 864790093830291508) (lf 1302667) (lf 1302667)) (node (lf 32438613270563) (lf 1026920782142144556) (lf 32438613270563) (lf 32438613270563)) (node (lf 13490512067) (lf 8855464081656258527296) (lf 13490512067) (lf 13490512067)) (node (lf 60480320979018) (lf 7010528450110397169700) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 14295408773) (lf 102262634921995) (lf 14295408773) (lf 14295408773)) (node (lf 35737416605713) (lf 1144014372990861364) (lf 35737416605713) (lf 35737416605713)) (node (lf 6375989319) (lf 1008922872817385556) (lf 6375989319) (lf 6375989319)) (lf 1859763)) (node (node (lf 15944663597068) (lf 1053962168901124186) (lf 15944663597068) (lf 15944663597068)) (node (lf 12953526455) (lf 864793395250855994) (lf 12953526455) (lf 12953526455)) (node (lf 48933972369429) (lf 7305604282303086018568) (lf 48933972369429) (lf 48933972369429)) (lf 3326235)))) (node (node (node (node (lf 548869) (lf 3211569) (lf 548869) (lf 548869)) (node (lf 6375596059) (lf 1080992562758418538) (lf 6375596059) (lf 6375596059)) (node (lf 102816351084699) (lf 112163609296972) (lf 102816351084699) (lf 102816351084699)) (node (lf 14899789974) (lf 8781442887394336833544) (lf 14899789974) (lf 14899789974))) (node (node (lf 1646729) (lf 109961632899100) (lf 1646729) (lf 1646729)) (node (lf 10773132750418740527108) (lf 918820093944234012) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14161584323) (lf 8855355991966666555450) (lf 14161584323) (lf 14161584323)) (node (lf 15101313184) (lf 693635712381304852) (lf 15101313184) (lf 15101313184))) (node (node (lf 5436219409) (lf 102266795671559) (lf 5436219409) (lf 5436219409)) (node (lf 8633913991695749628042) (lf 1144024268058640428) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 58829979639883) (lf 1144030867007455316) (lf 58829979639883) (lf 58829979639883)) (node (lf 13503584177088541573166) (lf 101166210678822) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 10805764233) (lf 112163608428555) (lf 10805764233) (lf 10805764233)) (node (lf 132504104607889) (lf 918844287226576948) (lf 132504104607889) (lf 132504104607889)) (node (lf 62128917192721) (lf 8855491117547673960538) (lf 62128917192721) (lf 62128917192721)) (lf 140203706269886))) (node (node (node (lf 1204363) (lf 3260743) (lf 1204363) (lf 1204363)) (node (lf 35736342749213) (lf 7527082315773431414812) (lf 35736342749213) (lf 35736342749213)) (node (lf 69823350956091) (lf 1144026467752984652) (lf 69823350956091) (lf 69823350956091)) (node (lf 122610245066907) (lf 6272559594774731063308) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 81000834017446539126980612) (lf 837764098019508268) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1324083581831888902) (lf 9371954881531346681884) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 117111478853827) (lf 8855464078357723643962) (lf 117111478853827) (lf 117111478853827)) (node (lf 57731139264549) (lf 7010483408616565243930) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 10134659219) (lf 123157517262944) (lf 10134659219) (lf 10134659219)) (node (lf 11611185293) (lf 8412697176895033917484) (lf 11611185293) (lf 11611185293)) (node (lf 8634058123378647646346) (lf 1080992566852059242) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 140203773485263) (lf 104465953521726) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 50031738707987) (lf 13422878840) (lf 50031738707987) (lf 50031738707987)) (node (lf 12550824083) (lf 8043735278220454035508) (lf 12550824083) (lf 12550824083)) (node (lf 123709085556881) (lf 1080989262948466788) (lf 123709085556881) (lf 123709085556881)) (lf 3195149))) (node (node (node (lf 4630683653) (lf 3342681) (lf 4630683653) (lf 4630683653)) (node (lf 10805813393) (lf 1026920781068402716) (lf 10805813393) (lf 10805813393)) (node (lf 140200551866543) (lf 123157517107296) (lf 140200551866543) (lf 140200551866543)) (node (lf 12913153249393756454942) (lf 6272586616372495335436) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 385035) (lf 1080958477897957420) (lf 385035) (lf 385035)) (node (lf 12416589989) (lf 8264952087519248678956) (lf 12416589989) (lf 12416589989)) (node (lf 7822338331541218279556) (lf 8412670166292385923136) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040648871) (lf 909828290133966874) (lf 16040648871) (lf 16040648871))) (node (node (lf 46732801187861) (lf 109963646132282) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040468655) (lf 1144008871808794668) (lf 16040468655) (lf 16040468655)) (node (lf 936861435992506508) (lf 1026932873280389196) (lf 936861435992506508) (lf 936861435992506508)) (lf 16175186096)) (node (node (lf 8043492070650799079562) (lf 1026937269984591879) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015777091735) (lf 1008905280631341108) (lf 105015777091735) (lf 105015777091735)) (node (lf 6107586627) (lf 8190984947447971807240) (lf 6107586627) (lf 6107586627)) (lf 3326229))) (node (node (node (lf 1122439) (lf 3342703) (lf 1122439) (lf 1122439)) (node (lf 11476967587) (lf 8412580074508629049372) (lf 11476967587) (lf 11476967587)) (node (lf 12953575609) (lf 8265006138411358617658) (lf 12953575609) (lf 12953575609)) (node (lf 140202699612367) (lf 7010528436916257636364) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 1433735) (lf 981883683873701940) (lf 1433735) (lf 1433735)) (node (lf 58827831861283) (lf 1144014372453990444) (lf 58827831861283) (lf 58827831861283)) (node (lf 1630403) (lf 1080969471739166784) (lf 1630403) (lf 1630403)) (node (lf 131407411962059) (lf 7453277329477995986980) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1237015) (lf 109964048203783) (lf 1237015) (lf 1237015)) (node (lf 11216124826914795126800) (lf 7822257255745224917044) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14027448519) (lf 1026937271326900308) (lf 14027448519) (lf 14027448519)) (lf 66528440295513)) (node (node (lf 10805813403) (lf 119856096542810) (lf 10805813403) (lf 10805813403)) (node (lf 1581241) (lf 1008908583326974010) (lf 1581241) (lf 1581241)) (node (lf 48384216547348) (lf 6493992579054663139336) (lf 48384216547348) (lf 48384216547348)) (lf 3277089)))) (node (node (node (node (lf 548875) (lf 3326257) (lf 548875) (lf 548875)) (node (lf 10805829787) (lf 131950724448368) (lf 10805829787) (lf 10805829787)) (node (lf 1532077) (lf 125357748830308) (lf 1532077) (lf 1532077)) (node (lf 189122443157588) (lf 101164197412872) (lf 189122443157588) (lf 189122443157588))) (node (node (lf 352267) (lf 1008892087766876188) (lf 352267) (lf 352267)) (node (lf 15369281699) (lf 8412670146501176623132) (lf 15369281699) (lf 15369281699)) (node (lf 15235375299) (lf 8412670162993851039802) (lf 15235375299) (lf 15235375299)) (node (lf 1859683) (lf 909808494495481876) (lf 1859683) (lf 1859683))) (node (node (lf 14026940557) (lf 105565331218496) (lf 14026940557) (lf 14026940557)) (node (lf 24741897609229) (lf 8412634126500250615852) (lf 24741897609229) (lf 24741897609229)) (node (lf 99740291233317385788735498) (lf 1080983770759037018) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194347) (lf 792726998811541546) (lf 16175194347) (lf 16175194347))) (node (node (lf 12416458901) (lf 116561655455828) (lf 12416458901) (lf 12416458901)) (node (lf 3557187619) (lf 1026930678283665460) (lf 3557187619) (lf 3557187619)) (node (lf 101553901350691461298487312) (lf 1144034160576233562) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3227907))) (node (node (node (lf 1597587) (lf 3195211) (lf 1597587) (lf 1597587)) (node (lf 53330676293649) (lf 8412526031313100505116) (lf 53330676293649) (lf 53330676293649)) (node (lf 11732696719070832476190) (lf 1053958873251922004) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 122060489244826) (lf 7231790286609372577804) (lf 122060489244826) (lf 122060489244826))) (node (node (lf 112710479126669) (lf 109962706640940) (lf 112710479126669) (lf 112710479126669)) (node (lf 1368227) (lf 9371972895929856196636) (lf 1368227) (lf 1368227)) (node (lf 125908377182403) (lf 1144016568390189114) (lf 125908377182403) (lf 125908377182403)) (node (lf 57181383442468) (lf 7453223280784909303834) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 10403111059) (lf 128655075369066) (lf 10403111059) (lf 10403111059)) (node (lf 3288719399) (lf 9371927868729675431980) (lf 3288719399) (lf 3288719399)) (node (lf 44535388921869) (lf 1144046260170244208) (lf 44535388921869) (lf 44535388921869)) (node (lf 9372026984762365821102) (lf 936859785516154954) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 85232590957989897410068490) (lf 954875280517398604) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 3557179428) (lf 8855392017465150701620) (lf 3557179428) (lf 3557179428)) (node (lf 132505178546321) (lf 1144042956669255786) (lf 132505178546321) (lf 132505178546321)) (lf 3326221))) (node (node (node (lf 11074084997) (lf 3277151) (lf 11074084997) (lf 11074084997)) (node (lf 123705863938193) (lf 1144014371380248604) (lf 123705863938193) (lf 123705863938193)) (node (lf 7084410014100092207262) (lf 125356540362852) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15101321435) (lf 693631314334793740) (lf 15101321435) (lf 15101321435))) (node (node (lf 647199) (lf 1144008872681259052) (lf 647199) (lf 647199)) (node (lf 828759099600830600) (lf 810742498980167724) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8412670172896167501956) (lf 9371900858127027437632) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15973531814) (lf 7453376403172240179226) (lf 15973531814) (lf 15973531814))) (node (node (lf 10537312403) (lf 981886979388424203) (lf 10537312403) (lf 10537312403)) (node (lf 12819226791) (lf 918834391621926964) (lf 12819226791) (lf 12819226791)) (node (lf 1695823) (lf 8265123246295321624660) (lf 1695823) (lf 1695823)) (lf 974947)) (node (node (lf 1286173) (lf 1080980468130512980) (lf 1286173) (lf 1286173)) (node (lf 105015642742935) (lf 1026919679140855860) (lf 105015642742935) (lf 105015642742935)) (node (lf 14295916739) (lf 7231799291609604079624) (lf 14295916739) (lf 14295916739)) (lf 3277079))) (node (node (node (lf 1122313) (lf 94567328481287) (lf 1122313) (lf 1122313)) (node (lf 12013854883) (lf 9371810766343270563868) (lf 12013854883) (lf 12013854883)) (node (lf 106115691389089) (lf 864793391090106426) (lf 106115691389089) (lf 106115691389089)) (node (lf 9371954918371161129118) (lf 7453277316283856453644) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 1695919) (lf 1008905281906409524) (lf 1695919) (lf 1695919)) (node (lf 90068884532267569981440010) (lf 900825490133614636) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912455614601) (lf 1008918480139583564) (lf 114912455614601) (lf 114912455614601)) (node (lf 130857656139978) (lf 101166076461092) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 152834129715206) (lf 954868683447631936) (lf 152834129715206) (lf 152834129715206)) (node (lf 12953460911) (lf 837768494790950964) (lf 12953460911) (lf 12953460911)) (node (lf 14966972619) (lf 1080980466855444564) (lf 14966972619) (lf 14966972619)) (lf 8121024600)) (node (node (lf 88521223348365) (lf 1026943869671735392) (lf 88521223348365) (lf 88521223348365)) (node (lf 34088820293674) (lf 102266796179514) (lf 34088820293674) (lf 34088820293674)) (node (lf 14295908548) (lf 8781388844198808289288) (lf 14295908548) (lf 14295908548)) (lf 3227941)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10671579287) (lf 900814493943431196) (lf 10671579287) (lf 10671579287)) (node (lf 1581213) (lf 139651399991422) (lf 1581213) (lf 1581213)) (node (lf 1794139) (lf 7453376393276635529224) (lf 1794139) (lf 1794139))) (node (node (lf 1400971) (lf 85770967646236) (lf 1400971) (lf 1400971)) (node (lf 11611185285) (lf 8412697168098940895260) (lf 11611185285) (lf 11611185285)) (node (lf 55531042086981) (lf 8412697184591615311930) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369789635) (lf 7453178242589612261398) (lf 15369789635) (lf 15369789635))) (node (node (lf 11879587985) (lf 112162400985164) (lf 11879587985) (lf 11879587985)) (node (lf 24741830492172) (lf 9371864818334892130348) (lf 24741830492172) (lf 24741830492172)) (node (lf 120410282221763) (lf 1053965471529648224) (lf 120410282221763) (lf 120410282221763)) (node (lf 17114734831) (lf 101166479114282) (lf 17114734831) (lf 17114734831))) (node (node (lf 101165808402580) (lf 123158725222496) (lf 101165808402580) (lf 101165808402580)) (node (lf 12282405043) (lf 1144024268595511348) (lf 12282405043) (lf 12282405043)) (node (lf 132505178595533) (lf 9371972933313251541088) (lf 132505178595533) (lf 132505178595533)) (lf 3318163))) (node (node (node (lf 872488965) (lf 3244369) (lf 872488965) (lf 872488965)) (node (lf 87046201075363972919820304) (lf 9371756723147742019612) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115691372719) (lf 1008926175513018458) (lf 106115691372719) (lf 106115691372719)) (node (lf 1826911) (lf 666609716570521612) (lf 1826911) (lf 1826911))) (node (node (lf 7527046286980976582794) (lf 954857688331354156) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12282290339) (lf 1080949680529866780) (lf 12282290339) (lf 12282290339)) (node (lf 125908377215173) (lf 1008916280579457088) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369781444) (lf 828755800259641370) (lf 15369781444) (lf 15369781444))) (node (node (lf 14161240211) (lf 131953610285168) (lf 14161240211) (lf 14161240211)) (node (lf 4228243499) (lf 9371954890327439704108) (lf 4228243499) (lf 4228243499)) (node (lf 43985633099788) (lf 954875279242330188) (lf 43985633099788) (lf 43985633099788)) (lf 62129856716849)) (node (node (lf 102814874558611) (lf 1053954472319729740) (lf 102814874558611) (lf 102814874558611)) (node (lf 12148170917) (lf 8412697181293080428596) (lf 12148170917) (lf 12148170917)) (node (lf 8855378520966094717072) (lf 5682227753418909384712) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3260687))) (node (node (node (lf 13221601413) (lf 3211625) (lf 13221601413) (lf 13221601413)) (node (lf 15101075617) (lf 8855274910680699322396) (lf 15101075617) (lf 15101075617)) (node (lf 9371810785588483047582) (lf 1144042960427401322) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15101321423) (lf 7010483400919983849484) (lf 15101321423) (lf 15101321423))) (node (node (lf 1187975) (lf 837768495797583924) (lf 1187975) (lf 1187975)) (node (lf 101166882275464) (lf 918834391085056044) (lf 101166882275464) (lf 101166882275464)) (node (lf 179225160597510) (lf 9371927879724791709760) (lf 179225160597510) (lf 179225160597510)) (node (lf 197920146980969) (lf 101165808025632) (lf 197920146980969) (lf 197920146980969))) (node (node (lf 10537312389) (lf 1053944576715079738) (lf 10537312389) (lf 10537312389)) (node (lf 1450033) (lf 1026920782679015476) (lf 1450033) (lf 1450033)) (node (lf 7449747535) (lf 9371927890719907987540) (lf 7449747535) (lf 7449747535)) (lf 811059)) (node (node (lf 18143888187405) (lf 1008926172627337306) (lf 18143888187405) (lf 18143888187405)) (node (lf 855785096552431766) (lf 9371999930721760002100) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1728659) (lf 6125012661583527231496) (lf 1728659) (lf 1728659)) (lf 3195163))) (node (node (node (lf 145136138895364) (lf 810733703893778460) (lf 145136138895364) (lf 145136138895364)) (node (lf 8338730055520019054755) (lf 1008916278163537948) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 869299194036617376) (lf 981894682412531770) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 53332689952801) (lf 909828289194442764) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 2214731789) (lf 1053941278180196404) (lf 2214731789) (lf 2214731789)) (node (lf 129205167038635) (lf 918844286689706028) (lf 129205167038635) (lf 129205167038635)) (node (lf 936859236700815496) (lf 112163608789068) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1071985919098699946) (lf 8781442903887011250214) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1302679) (lf 1026926274868150283) (lf 1302679) (lf 1302679)) (node (lf 11879686289) (lf 7822284277342989189172) (lf 11879686289) (lf 11879686289)) (node (lf 16040845519) (lf 8634085152666482901082) (lf 16040845519) (lf 16040845519)) (lf 69826908110910)) (node (node (lf 720662262378037388) (lf 1053967666459263076) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12819325107) (lf 954868686333313088) (lf 12819325107) (lf 12819325107)) (node (lf 14295793812) (lf 6494019600652427411464) (lf 14295793812) (lf 14295793812)) (lf 3260711))))) (node (node (node (node (node (lf 90117) (lf 3244331) (lf 90117) (lf 90117)) (node (lf 6375612447) (lf 1144039658134208523) (lf 6375612447) (lf 6375612447)) (node (lf 105015911276715) (lf 1080969475899916352) (lf 105015911276715) (lf 105015911276715)) (node (lf 14899888326) (lf 8191120055436793167880) (lf 14899888326) (lf 14899888326))) (node (node (lf 1187977) (lf 837755301926486044) (lf 1187977) (lf 1187977)) (node (lf 29140078338053) (lf 7822338307344378200092) (lf 29140078338053) (lf 29140078338053)) (node (lf 3615931174303144902723) (lf 109963646009402) (lf 3615931174303144902723) (lf 3615931174303144902723)) (node (lf 53332220182560) (lf 909804097522712588) (lf 53332220182560) (lf 53332220182560))) (node (node (lf 5435957257) (lf 98965375615028) (lf 5435957257) (lf 5435957257)) (node (lf 8633859947400709554314) (lf 1053952275511066668) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 50032947060803) (lf 1053958874459881556) (lf 50032947060803) (lf 50032947060803)) (node (lf 69826572574767) (lf 936849888703545382) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10805764245) (lf 1144019866924613643) (lf 10805764245) (lf 10805764245)) (node (lf 12953460881) (lf 8855301945472603127860) (lf 12953460881) (lf 12953460881)) (node (lf 62128917192781) (lf 8855464095949909688410) (lf 62128917192781) (lf 62128917192781)) (lf 17114710206))) (node (node (node (lf 1597573) (lf 3162439) (lf 1597573) (lf 1597573)) (node (lf 14966841503) (lf 819754098697338908) (lf 14966841503) (lf 14966841503)) (node (lf 1564735) (lf 1053954475205410892) (lf 1564735) (lf 1564735)) (node (lf 50033282596890) (lf 5903624713299868942348) (lf 50033282596890) (lf 50033282596890))) (node (node (lf 42334217805837) (lf 810742500255236140) (lf 42334217805837) (lf 42334217805837)) (node (lf 125906229436549) (lf 8634085118581622439964) (lf 125906229436549) (lf 125906229436549)) (node (lf 11953940565910645915652) (lf 8855446063959214129210) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15772442819) (lf 909828289865531414) (lf 15772442819) (lf 15772442819))) (node (node (lf 1543675923) (lf 119858982379610) (lf 1543675923) (lf 1543675923)) (node (lf 95119232770189) (lf 954857687056285740) (lf 95119232770189) (lf 95119232770189)) (node (lf 8043708269824413548682) (lf 1080989268317175908) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17114718443) (lf 101166881767472) (lf 17114718443) (lf 17114718443))) (node (node (lf 50029859676187) (lf 128656283361386) (lf 50029859676187) (lf 50029859676187)) (node (lf 12282388643) (lf 8855355988668131672116) (lf 12282388643) (lf 12282388643)) (node (lf 132505178579145) (lf 8855491123045232099428) (lf 132505178579145) (lf 132505178579145)) (lf 3293449))) (node (node (node (lf 2483134469) (lf 3211609) (lf 2483134469) (lf 2483134469)) (node (lf 12953329823) (lf 954863187030343708) (lf 12953329823) (lf 12953329823)) (node (lf 105015911309487) (lf 1026943872557416544) (lf 105015911309487) (lf 105015911309487)) (node (lf 69825498701855) (lf 828744804203675660) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 385041) (lf 1053936877918584839) (lf 385041) (lf 385041)) (node (lf 12416589991) (lf 900818893063749676) (lf 12416589991) (lf 12416589991)) (node (lf 125907840311429) (lf 918839885153534016) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040878279) (lf 765696606027989018) (lf 16040878279) (lf 16040878279))) (node (node (lf 46732801122323) (lf 864793392096739386) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879702699) (lf 1053936878858616876) (lf 11879702699) (lf 11879702699)) (node (lf 112713566560397) (lf 9371954907919625748556) (lf 112713566560397) (lf 112713566560397)) (lf 62129386946608)) (node (node (lf 120409073901723) (lf 112159515148364) (lf 120409073901723) (lf 120409073901723)) (node (lf 12148056213) (lf 8412724202890844700724) (lf 12148056213) (lf 12148056213)) (node (lf 6107603027) (lf 828739306377019400) (lf 6107603027) (lf 6107603027)) (lf 3227925))) (node (node (node (lf 188423) (lf 3260783) (lf 188423) (lf 188423)) (node (lf 2885984291) (lf 7822284264148849655836) (lf 2885984291) (lf 2885984291)) (node (lf 4362584096) (lf 7527136375461634375738) (lf 4362584096) (lf 4362584096)) (node (lf 14967070927) (lf 828753600296828940) (lf 14967070927) (lf 14967070927))) (node (node (lf 1433739) (lf 109963243511860) (lf 1433739) (lf 1433739)) (node (lf 58826892337187) (lf 1053942379906416684) (lf 58826892337187) (lf 58826892337187)) (node (lf 13893181639) (lf 1026926276210622528) (lf 13893181639) (lf 13893181639)) (node (lf 60480320978986) (lf 7453250307880231714852) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 14295670933) (lf 102263910498362) (lf 14295670933) (lf 14295670933)) (node (lf 62126769446957) (lf 7084387492795500675124) (lf 62126769446957) (lf 62126769446957)) (node (lf 7449731143) (lf 9371954912317672259668) (lf 7449731143) (lf 7449731143)) (lf 1728691)) (node (node (lf 17594132365324) (lf 1080983766396960858) (lf 17594132365324) (lf 17594132365324)) (node (lf 12953526455) (lf 109963646517306) (lf 12953526455) (lf 12953526455)) (node (lf 46734814781461) (lf 693629115311538184) (lf 46734814781461) (lf 46734814781461)) (lf 3178785)))) (node (node (node (node (lf 155655) (lf 3244337) (lf 155655) (lf 155655)) (node (lf 4228112407) (lf 128652189565034) (lf 4228112407) (lf 4228112407)) (node (lf 855786745484361882) (lf 116561655808084) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122059885166742) (lf 891813890416492552) (lf 122059885166742) (lf 122059885166742))) (node (node (lf 1138699) (lf 918820095219302428) (lf 1138699) (lf 1138699)) (node (lf 10773348923200854310916) (lf 9371864809538799108124) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15235326147) (lf 918836586618650682) (lf 15235326147) (lf 15235326147)) (node (lf 123709957996704) (lf 7010483405318030360596) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 9731940489) (lf 102266795671563) (lf 9731940489) (lf 9731940489)) (node (lf 1417261) (lf 7822338316140471222316) (lf 1417261) (lf 1417261)) (node (lf 58829979607107) (lf 1008926176720978010) (lf 58829979607107) (lf 58829979607107)) (node (lf 13503521126143666798638) (lf 1071957877524906022) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 12416458903) (lf 112163608944716) (lf 12416458903) (lf 12416458903)) (node (lf 8855301943827497320592) (lf 954873084245606452) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 12396716473473078771788) (lf 1053962167626055770) (lf 12396716473473078771788) (lf 12396716473473078771788)) (lf 3162371))) (node (node (node (lf 1335435) (lf 3293511) (lf 1335435) (lf 1335435)) (node (lf 53330676293663) (lf 7822230220953321111580) (lf 53330676293663) (lf 53330676293663)) (node (lf 69823350956079) (lf 981901279213862996) (lf 69823350956079) (lf 69823350956079)) (node (lf 122610245001371) (lf 6493920523659648335884) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 81000834017453136398098442) (lf 864785690750451723) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 161630826807302) (lf 8634103132980131954716) (lf 161630826807302) (lf 161630826807302)) (node (lf 125907571876035) (lf 1026922977675739194) (lf 125907571876035) (lf 125907571876035)) (node (lf 55531981545509) (lf 7453205266386399789082) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 10403094675) (lf 125356540198919) (lf 10403094675) (lf 10403094675)) (node (lf 792728653582860428) (lf 8634058105779951190060) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8634058124478159274122) (lf 128656283205738) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140203773485231) (lf 909834889216999492) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 85231410240267290920763402) (lf 13422911608) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 6863008549520194945170) (lf 8265096207105371308084) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 132505178579089) (lf 9372026978707803340900) (lf 132505178579089) (lf 132505178579089)) (lf 3244301))) (node (node (node (lf 4630814725) (lf 3162463) (lf 4630814725) (lf 4630814725)) (node (lf 12953329821) (lf 1053942378832674844) (lf 12953329821) (lf 12953329821)) (node (lf 140200551866527) (lf 1144037462869262432) (lf 140200551866527) (lf 140200551866527)) (node (lf 12913288357932669026334) (lf 828747003226963980) (lf 12913288357932669026334) (lf 12913288357932669026334))) (node (node (lf 647179) (lf 94566053412875) (lf 647179) (lf 647179)) (node (lf 11879620745) (lf 8412526040109193527340) (lf 11879620745) (lf 11879620745)) (node (lf 8412634141899923931268) (lf 8634031095177303195712) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15973761222) (lf 101165405241370) (lf 15973761222) (lf 15973761222))) (node (node (lf 46732801122309) (lf 109963646165050) (lf 46732801122309) (lf 46732801122309)) (node (lf 11745452199) (lf 837769598329110580) (lf 11745452199) (lf 11745452199)) (node (lf 114362968260748) (lf 9371972922318135263308) (lf 114362968260748) (lf 114362968260748)) (lf 132507124760752)) (node (node (lf 8043618172539944263818) (lf 1026937269984591883) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 101717107859607) (lf 9371954894725486215220) (lf 101717107859607) (lf 101717107859607)) (node (lf 6107586579) (lf 8781280757807751200776) (lf 6107586579) (lf 6107586579)) (lf 3162391))) (node (node (node (lf 1237127) (lf 3252619) (lf 1237127) (lf 1237127)) (node (lf 12013838499) (lf 8633941003393546321948) (lf 12013838499) (lf 12013838499)) (node (lf 12953575601) (lf 8412580091001303466042) (lf 12953575601) (lf 12953575601)) (node (lf 140202699612319) (lf 7453250294686092181516) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 1695879) (lf 981883680853491723) (lf 1695879) (lf 1695879)) (node (lf 90067113590792198824411146) (lf 900822191598682156) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695943) (lf 1144019866925072448) (lf 1695943) (lf 1695943)) (node (lf 131407411962027) (lf 792723700276658212) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1252017190627065862) (lf 109964048785472) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 11216124835161333678096) (lf 8043618184630142189620) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14966989007) (lf 9371972926716181774420) (lf 14966989007) (lf 14966989007)) (lf 66528373178456)) (node (node (lf 86322065875085) (lf 1144034161180262490) (lf 86322065875085) (lf 86322065875085)) (node (lf 1531963) (lf 1026922981836488762) (lf 1531963) (lf 1531963)) (node (lf 46734747664404) (lf 7305649318299359805448) (lf 46734747664404) (lf 46734747664404)) (lf 3293473)))) (node (node (node (node (lf 286739) (lf 3162431) (lf 286739) (lf 286739)) (node (lf 10805829783) (lf 1144046256076603504) (lf 10805829783) (lf 10805829783)) (node (lf 1532061) (lf 128656283713642) (lf 1532061) (lf 1532061)) (node (lf 189124053770324) (lf 1071957875511640072) (lf 189124053770324) (lf 189124053770324))) (node (node (lf 614411) (lf 1026906486276390940) (lf 614411) (lf 614411)) (node (lf 125905692565667) (lf 8634031075386093895708) (lf 125905692565667) (lf 125905692565667)) (node (lf 1613893) (lf 954865383637680186) (lf 1613893) (lf 1613893)) (node (lf 7181475939) (lf 6272586621870053474326) (lf 7181475939) (lf 7181475939))) (node (node (lf 10805715081) (lf 13423263751) (lf 10805715081) (lf 10805715081)) (node (lf 26941055082509) (lf 8633995055385167888428) (lf 26941055082509) (lf 26941055082509)) (node (lf 113813212455107) (lf 119860190183514) (lf 113813212455107) (lf 113813212455107)) (node (lf 140203907735787) (lf 792726999885283370) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12416458889) (lf 119860190339162) (lf 12416458889) (lf 12416458889)) (node (lf 3557187603) (lf 1053952276047937588) (lf 3557187603) (lf 3557187603)) (node (lf 12396716473473078771728) (lf 8634103170363527299168) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3252619))) (node (node (node (lf 1597603) (lf 3244363) (lf 1597603) (lf 1597603)) (node (lf 10625612834976808796176) (lf 8633886960198017777692) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115691405495) (lf 1080980471016194132) (lf 106115691405495) (lf 106115691405495)) (node (lf 122060489179290) (lf 7305577262904345001996) (lf 122060489179290) (lf 122060489179290))) (node (node (lf 6346382602072256233604) (lf 918828891043889196) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12282355879) (lf 8855491083462813499420) (lf 12282355879) (lf 12282355879)) (node (lf 117111747322053) (lf 918844288031883328) (lf 117111747322053) (lf 117111747322053)) (node (lf 55531914428452) (lf 6272640667264605274138) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 12013723795) (lf 128655075401834) (lf 12013723795) (lf 12013723795)) (node (lf 4228259887) (lf 8412724198492798189612) (lf 4228259887) (lf 4228259887)) (node (lf 42336231399437) (lf 139651399532664) (lf 42336231399437) (lf 42336231399437)) (node (lf 1974385) (lf 111063023288394) (lf 1974385) (lf 1974385))) (node (node (lf 87421711769747) (lf 981896878281670732) (lf 87421711769747) (lf 87421711769747)) (node (lf 3557179412) (lf 954862085102796852) (lf 3557179412) (lf 3557179412)) (node (lf 132506252353681) (lf 1144046255204139120) (lf 132506252353681) (lf 132506252353681)) (lf 3162383))) (node (node (node (lf 13221568645) (lf 3318163) (lf 13221568645) (lf 13221568645)) (node (lf 123708011454621) (lf 900822190524940316) (lf 123708011454621) (lf 123708011454621)) (node (lf 9371810785588751548590) (lf 1144039661892517988) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 123710025195727) (lf 6051252709085342334988) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 647215) (lf 100067638149127) (lf 647215) (lf 647215)) (node (lf 101166882275492) (lf 9371756731943835041836) (lf 101166882275492) (lf 101166882275492)) (node (lf 1630279) (lf 8265123235300205346880) (lf 1630279) (lf 1630279)) (node (lf 130857051930790) (lf 828753601639006240) (lf 130857051930790) (lf 130857051930790))) (node (node (lf 12147925139) (lf 981886982677020730) (lf 12147925139) (lf 12147925139)) (node (lf 16040452263) (lf 954863188640956468) (lf 16040452263) (lf 16040452263)) (node (lf 5436465227) (lf 8412697198885266473044) (lf 5436465227) (lf 5436465227)) (lf 974931)) (node (node (lf 18143888236565) (lf 116556286296075) (lf 18143888236565) (lf 18143888236565)) (node (lf 855785096552530086) (lf 9371972909123995729972) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 14295916691) (lf 7453160220494521352200) (lf 14295916691) (lf 14295916691)) (lf 3293463))) (node (node (node (lf 1188959098322862084) (lf 12214951943) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15235080355) (lf 918844285615964188) (lf 15235080355) (lf 15235080355)) (node (lf 106115691323553) (lf 9371810782835944980538) (lf 106115691323553) (lf 106115691323553)) (node (lf 1843297) (lf 792710506137124876) (lf 1843297) (lf 1843297))) (node (node (lf 7600842271574581133446) (lf 1026919677798285323) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 102816082665643) (lf 7822284272944942678060) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912455598217) (lf 1026932878649098316) (lf 114912455598217) (lf 114912455598217)) (node (lf 130857656139946) (lf 1071957877390688292) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 12282159251) (lf 981890281211904064) (lf 12282159251) (lf 12282159251)) (node (lf 16174686383) (lf 9371783757939645825076) (lf 16174686383) (lf 16174686383)) (node (lf 16040714443) (lf 9372026969911710318676) (lf 16040714443) (lf 16040714443)) (lf 2089087)) (node (node (lf 10805813397) (lf 1053965467436007520) (lf 10805813397) (lf 10805813397)) (node (lf 34088820293658) (lf 1144016572148334650) (lf 34088820293658) (lf 34088820293658)) (node (lf 14295908500) (lf 828753600028393480) (lf 14295908500) (lf 14295908500)) (lf 3162407)))) (node (node (node (node (lf 1106053) (lf 3195205) (lf 1106053) (lf 1106053)) (node (lf 12819095707) (lf 8043555121041219354652) (lf 12819095707) (lf 12819095707)) (node (lf 1482925) (lf 954875283403079756) (lf 1482925) (lf 1482925)) (node (lf 52232909840411) (lf 8191246156226359771144) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 1663115) (lf 85769960259595) (lf 1663115) (lf 1663115)) (node (lf 15369347237) (lf 8634058096983858167836) (lf 15369347237) (lf 15369347237)) (node (lf 55530505150469) (lf 8855419042361449857082) (lf 55530505150469) (lf 55530505150469)) (node (lf 15369789603) (lf 693636811892932630) (lf 15369789603) (lf 15369789603))) (node (node (lf 14027071633) (lf 116560447045639) (lf 14027071633) (lf 14027071633)) (node (lf 26391299260428) (lf 8043735273822407524396) (lf 26391299260428) (lf 26391299260428)) (node (lf 129206375243971) (lf 1080987069293920352) (lf 129206375243971) (lf 129206375243971)) (node (lf 16175194319) (lf 1071957877793341482) (lf 16175194319) (lf 16175194319))) (node (node (lf 101165137297544) (lf 125357748158471) (lf 101165137297544) (lf 101165137297544)) (node (lf 12550840499) (lf 7822338320538517733428) (lf 12550840499) (lf 12550840499)) (node (lf 123709085573321) (lf 1053965466160939104) (lf 123709085573321) (lf 123709085573321)) (lf 3178761))) (node (node (node (lf 1409359877) (lf 3260753) (lf 1409359877) (lf 1409359877)) (node (lf 10625756967207516225552) (lf 837769596718497820) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 106115691372703) (lf 1026940574022533210) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332690034767) (lf 8191020978444014092300) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 7527046286980775231620) (lf 981879286095626284) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12282355879) (lf 9372026939125384740892) (lf 12282355879) (lf 12282355879)) (node (lf 117111478853765) (lf 1026930679088971840) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369781412) (lf 7231889373497756303386) (lf 15369781412) (lf 15369781412))) (node (node (lf 7748434236364146507923) (lf 12214952056) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449468971) (lf 8634103141776224976940) (lf 7449468971) (lf 7449468971)) (node (lf 42336164282380) (lf 9371900864724097204300) (lf 42336164282380) (lf 42336164282380)) (lf 62129454063665)) (node (node (lf 120407060603027) (lf 1080976069815566412) (lf 120407060603027) (lf 120407060603027)) (node (lf 12148170901) (lf 8634058110177997701172) (lf 12148170901) (lf 12148170901)) (node (lf 8855446076609906966672) (lf 6051162634893771505672) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3293455))) (node (node (node (lf 11074183301) (lf 3228009) (lf 11074183301) (lf 11074183301)) (node (lf 123708011454609) (lf 837755300651417628) (lf 123708011454609) (lf 123708011454609)) (node (lf 9371806279240076607646) (lf 131953610129520) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 17114603743) (lf 828752500785184780) (lf 17114603743) (lf 17114603743))) (node (node (lf 1302673) (lf 837768496066019380) (lf 1302673) (lf 1302673)) (node (lf 101166882259080) (lf 954863188104085548) (lf 101166882259080) (lf 101166882259080)) (node (lf 179225630400518) (lf 8412724209487914467392) (lf 179225630400518) (lf 179225630400518)) (node (lf 1621361844068098148) (lf 828753601907441700) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 12147990677) (lf 1080966174479351866) (lf 12147990677) (lf 12147990677)) (node (lf 35737416622125) (lf 1053942380443287604) (lf 35737416622125) (lf 35737416622125)) (node (lf 5302214727) (lf 8412724220483030745172) (lf 5302214727) (lf 5302214727)) (lf 679987)) (node (node (lf 144131132739452940) (lf 1026940568519524359) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 855784546461073558) (lf 1080962874669400116) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14698569923) (lf 6272586614173472079880) (lf 14698569923) (lf 14698569923)) (lf 3244315))) (node (node (node (lf 145136608681990) (lf 810733704162213916) (lf 145136608681990) (lf 145136608681990)) (node (lf 1351717) (lf 1026930676673052700) (lf 1351717) (lf 1351717)) (node (lf 1597507) (lf 1008916280176803898) (lf 1597507) (lf 1597507)) (node (lf 53332287299617) (lf 936849886958714892) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 3288473613) (lf 1080962875944468532) (lf 3288473613) (lf 3288473613)) (node (lf 102816082649251) (lf 954873083708735532) (lf 102816082649251) (lf 102816082649251)) (node (lf 110514207752328) (lf 1144026468960944204) (lf 110514207752328) (lf 110514207752328)) (node (lf 1957999) (lf 855785095410728998) (lf 1957999) (lf 1957999))) (node (node (lf 1499287) (lf 1026926277485690944) (lf 1499287) (lf 1499287)) (node (lf 16174686381) (lf 8043645206227906461748) (lf 16174686381) (lf 16174686381)) (node (lf 1712209) (lf 8855446081551400173658) (lf 1712209) (lf 1712209)) (lf 69826907979838)) (node (node (lf 1302559) (lf 1080989264223535204) (lf 1302559) (lf 1302559)) (node (lf 12819325099) (lf 981890284097585216) (lf 12819325099) (lf 12819325099)) (node (lf 14967005383) (lf 828755799051681800) (lf 14967005383) (lf 14967005383)) (lf 3309863))))) (node (node (node (node (node (lf 155653) (lf 3309867) (lf 155653) (lf 155653)) (node (lf 2080595991) (lf 1144039659006836836) (lf 2080595991) (lf 2080595991)) (node (lf 105015911276699) (lf 105565331062848) (lf 105015911276699) (lf 105015911276699)) (node (lf 14899888278) (lf 7305703361494888349704) (lf 14899888278) (lf 14899888278))) (node (node (lf 13490069641) (lf 864776899690758172) (lf 13490069641) (lf 13490069641)) (node (lf 55528894341157) (lf 8412634117704157593628) (lf 55528894341157) (lf 55528894341157)) (node (lf 13356277955) (lf 1144024268998164538) (lf 13356277955) (lf 13356277955)) (node (lf 123710025113761) (lf 675621313871790100) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 3288604689) (lf 1144013269854748683) (lf 3288604689) (lf 3288604689)) (node (lf 8633913991695816810634) (lf 1080973873275338796) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 58829040083011) (lf 1080980472224153684) (lf 58829040083011) (lf 58829040083011)) (node (lf 69826438324303) (lf 101166210547750) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10134659209) (lf 1144019867797536832) (lf 10134659209) (lf 10134659209)) (node (lf 16174817457) (lf 864790092555223092) (lf 16174817457) (lf 16174817457)) (node (lf 53331750395921) (lf 1026940569861783642) (lf 53331750395921) (lf 53331750395921)) (lf 17114579134))) (node (node (node (lf 1204359) (lf 3211591) (lf 1204359) (lf 1204359)) (node (lf 8191210140627843104918) (lf 6862999529118679597084) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738356244527) (lf 1080976072969683020) (lf 35738356244527) (lf 35738356244527)) (node (lf 423388398255423514) (lf 6051198665889813790732) (lf 423388398255423514) (lf 423388398255423514))) (node (node (lf 80999653353768227677749252) (lf 100067101212683) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8412526040113556504708) (lf 8855446047466539712540) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11953940565911115702276) (lf 1008908579166224442) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 15772442787) (lf 999900282413105174) (lf 15772442787) (lf 15772442787))) (node (node (lf 1812111379) (lf 123157516910599) (lf 1812111379) (lf 1812111379)) (node (lf 97318390243469) (lf 9371900847131911159852) (lf 97318390243469) (lf 97318390243469)) (node (lf 8634004080183119200394) (lf 125357748322404) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943823) (lf 1071957878195994672) (lf 16040943823) (lf 16040943823))) (node (node (lf 50031738724379) (lf 131954818244720) (lf 50031738724379) (lf 50031738724379)) (node (lf 12282388627) (lf 918833288083767348) (lf 12282388627) (lf 12282388627)) (node (lf 114912724066449) (lf 1053967665184194660) (lf 114912724066449) (lf 114912724066449)) (lf 3326217))) (node (node (node (lf 4630618117) (lf 3227993) (lf 4630618117) (lf 4630618117)) (node (lf 15100813471) (lf 981884784794615836) (lf 15100813471) (lf 15100813471)) (node (lf 105015911309471) (lf 1053965470321688672) (lf 105015911309471) (lf 105015911309471)) (node (lf 69825364451407) (lf 5903651734897633214476) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 647185) (lf 1053936877918584843) (lf 647185) (lf 647185)) (node (lf 11879637129) (lf 7527082324569524437036) (lf 11879637129) (lf 11879637129)) (node (lf 125908377182341) (lf 8043735284817523802176) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040878247) (lf 855785094605422618) (lf 16040878247) (lf 16040878247))) (node (node (lf 29139004465157) (lf 864793387331960843) (lf 29139004465157) (lf 29139004465157)) (node (lf 11879702695) (lf 9371999926323713490988) (lf 11879702695) (lf 11879702695)) (node (lf 114912724033677) (lf 8634103159368411021388) (lf 114912724033677) (lf 114912724033677)) (lf 132507191877809)) (node (node (lf 120409073868947) (lf 1144026464867303500) (lf 120409073868947) (lf 120409073868947)) (node (lf 828761849185206420) (lf 8634085131775761973300) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 5704933443) (lf 7453115184498247565320) (lf 5704933443) (lf 5704933443)) (lf 3277077))) (node (node (node (lf 319495) (lf 3285391) (lf 319495) (lf 319495)) (node (lf 2886000675) (lf 8043645193033766928412) (lf 2886000675) (lf 2886000675)) (node (lf 35738289045536) (lf 7822284280641524072506) (lf 35738289045536) (lf 35738289045536)) (node (lf 17114587355) (lf 6494019602851450667020) (lf 17114587355) (lf 17114587355))) (node (node (lf 1695883) (lf 918833289358835764) (lf 1695883) (lf 1695883)) (node (lf 58827831877675) (lf 1080963977670688812) (lf 58827831877675) (lf 58827831877675)) (node (lf 13893181639) (lf 9371972915721065496640) (lf 13893181639) (lf 13893181639)) (node (lf 60480320782378) (lf 765702102512386084) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 117108525670533) (lf 1144016568389681163) (lf 117108525670533) (lf 117108525670533)) (node (lf 62126769446929) (lf 900822192135553076) (lf 62126769446929) (lf 62126769446929)) (node (lf 7449862223) (lf 8634103163766457532500) (lf 7449862223) (lf 7449862223)) (lf 15168323762)) (node (node (lf 88521223397525) (lf 1080983766665396314) (lf 88521223397525) (lf 88521223397525)) (node (lf 1515703) (lf 954865387798429754) (lf 1515703) (lf 1515703)) (node (lf 48933972254741) (lf 720650713075810312) (lf 48933972254741) (lf 48933972254741)) (lf 3211553)))) (node (node (node (node (lf 155659) (lf 3260721) (lf 155659) (lf 155659)) (node (lf 6375596055) (lf 1144042956669141003) (lf 6375596055) (lf 6375596055)) (node (lf 1581243) (lf 119860190691418) (lf 1581243) (lf 1581243)) (node (lf 66526963769429) (lf 909828288926007304) (lf 66526963769429) (lf 66526963769429))) (node (node (lf 106507) (lf 954848892238331932) (lf 106507) (lf 106507)) (node (lf 11611185315) (lf 8043735265026314502172) (lf 11611185315) (lf 11611185315)) (node (lf 13624729795) (lf 8043735281518988918842) (lf 13624729795) (lf 13624729795)) (node (lf 123709957996704) (lf 828753600833699860) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 10805715085) (lf 102266796335162) (lf 10805715085) (lf 10805715085)) (node (lf 26941055131685) (lf 8043699245025388494892) (lf 26941055131685) (lf 26941055131685)) (node (lf 99739700883462732043010058) (lf 1026940575230492762) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 110621361578709332567638062) (lf 828759099868315690) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 12416376969) (lf 116561655005191) (lf 12416376969) (lf 12416376969)) (node (lf 1466419) (lf 981894682009878580) (lf 1466419) (lf 1466419)) (node (lf 12396644407632502292496) (lf 1080983765390327898) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3187075))) (node (node (node (lf 1597579) (lf 3342663) (lf 1597579) (lf 1597579)) (node (lf 53328528777233) (lf 8043591149838238384156) (lf 53328528777233) (lf 53328528777233)) (node (lf 69823350956063) (lf 1008922876978135124) (lf 69823350956063) (lf 69823350956063)) (node (lf 120410684874907) (lf 828743704692031500) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 81000834017453136196747268) (lf 864785695783780396) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 161631296610310) (lf 8855464061865049227292) (lf 161631296610310) (lf 161631296610310)) (node (lf 117111747289283) (lf 1053944575440011322) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731139018789) (lf 720660608680460314) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 12013707411) (lf 125356540198923) (lf 12013707411) (lf 12013707411)) (node (lf 1433647) (lf 8855419034664868462636) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 1144042961635360874) (lf 1679437) (lf 1679437)) (node (lf 17114718415) (lf 936856486981271620) (lf 17114718415) (lf 17114718415))) (node (node (lf 85232590831888008332066826) (lf 139651399606398) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1482805) (lf 8412670159695316156468) (lf 1482805) (lf 1482805)) (node (lf 132506252353737) (lf 1144039658134372452) (lf 132506252353737) (lf 132506252353737)) (lf 3260685))) (node (node (node (lf 9463472261) (lf 3211615) (lf 9463472261) (lf 9463472261)) (node (lf 15100813469) (lf 1080963976596946972) (lf 15100813469) (lf 15100813469)) (node (lf 140200551833775) (lf 1053967669344944228) (lf 140200551833775) (lf 140200551833775)) (node (lf 105785658228184424664121374) (lf 7010456379322219577356) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 385031) (lf 94567329103916) (lf 385031) (lf 385031)) (node (lf 12416491657) (lf 8633886968994110799916) (lf 12416491657) (lf 12416491657)) (node (lf 8412670170696942895236) (lf 8855392024062220468288) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15973761190) (lf 999900282681540634) (lf 15973761190) (lf 15973761190))) (node (node (lf 10182836931262867980292) (lf 918836587893719098) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12819226795) (lf 864791196093382708) (lf 12819226795) (lf 12819226795)) (node (lf 112713499443340) (lf 1053954471044661324) (lf 112713499443340) (lf 112713499443340)) (lf 132507124760752)) (node (node (lf 8043618171440365453450) (lf 1026937272601968724) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105015642841255) (lf 8634103146174271488052) (lf 105015642841255) (lf 105015642841255)) (node (lf 1745107) (lf 5682272789415183171592) (lf 1745107) (lf 1745107)) (lf 3211543))) (node (node (node (lf 1368199) (lf 3187075) (lf 1368199) (lf 1368199)) (node (lf 15235063971) (lf 8855301932278463594524) (lf 15235063971) (lf 15235063971)) (node (lf 12953575585) (lf 8633941019886220738618) (lf 12953575585) (lf 12953575585)) (node (lf 17114587343) (lf 765688908372852748) (lf 17114587343) (lf 17114587343))) (node (node (lf 1433759) (lf 981883684142137396) (lf 1433759) (lf 1433759)) (node (lf 90068884478223274941366282) (lf 8043618180232095678508) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912455614661) (lf 954875284611039308) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407411765419) (lf 792723701350400036) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1252017190627065862) (lf 109964048818240) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 11879702701) (lf 8264979113515059462196) (lf 11879702701) (lf 11879702701)) (node (lf 16040730831) (lf 1053958869091172436) (lf 16040730831) (lf 16040730831)) (lf 8121139304)) (node (node (lf 10537361557) (lf 1144034161448697946) (lf 10537361557) (lf 10537361557)) (node (lf 34638576050203) (lf 1053944579600760890) (lf 34638576050203) (lf 34638576050203)) (node (lf 48384216432660) (lf 7453223270889304653832) (lf 48384216432660) (lf 48384216432660)) (lf 3326241)))) (node (node (node (node (lf 548883) (lf 3244351) (lf 548883) (lf 548883)) (node (lf 12819112095) (lf 139647305891960) (lf 12819112095) (lf 12819112095)) (node (lf 1581237) (lf 131954818596976) (lf 1581237) (lf 1581237)) (node (lf 189124053827673) (lf 7305766411889671651336) (lf 189124053827673) (lf 189124053827673))) (node (node (lf 1155211) (lf 1080949681804935196) (lf 1155211) (lf 1155211)) (node (lf 125906229436579) (lf 954848890963263516) (lf 125906229436579) (lf 125906229436579)) (node (lf 55530505150531) (lf 9371900854828492554298) (lf 55530505150531) (lf 55530505150531)) (node (lf 1876195) (lf 828747003898052630) (lf 1876195) (lf 1876195))) (node (node (lf 11879456905) (lf 13423263755) (lf 11879456905) (lf 11879456905)) (node (lf 26391299309604) (lf 8855355984270085161004) (lf 26391299309604) (lf 26391299309604)) (node (lf 120410416455883) (lf 1144034165542338650) (lf 120410416455883) (lf 120410416455883)) (node (lf 132507192090831) (lf 909828291207708714) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 828750302433935496) (lf 123158724870151) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 3959840803) (lf 1080973873812209716) (lf 3959840803) (lf 3959840803)) (node (lf 114912858317001) (lf 8855464099248444571744) (lf 114912858317001) (lf 114912858317001)) (lf 3260675))) (node (node (node (lf 7158066364012550996100) (lf 3178833) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10625756950164884652048) (lf 8855247889082935050268) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 106115691405487) (lf 116560447340628) (lf 106115691405487) (lf 106115691405487)) (node (lf 120410617757850) (lf 7453151215494289850380) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 7526974222789667537028) (lf 918828891312324652) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1433767) (lf 1053928082765594652) (lf 1433767) (lf 1433767)) (node (lf 125907840344261) (lf 954873085050912832) (lf 125907840344261) (lf 125907840344261)) (node (lf 57181383196708) (lf 828753601236353050) (lf 57181383196708) (lf 57181383196708))) (node (node (lf 14161207443) (lf 131953610252400) (lf 14161207443) (lf 14161207443)) (node (lf 7449485359) (lf 8634085127377715462188) (lf 7449485359) (lf 7449485359)) (node (lf 44535388872717) (lf 8412670172889455689804) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856913489) (lf 130854232637544) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 102815008792731) (lf 1008918476045942860) (lf 102815008792731) (lf 102815008792731)) (node (lf 29140413874196) (lf 9371900851529957670964) (lf 29140413874196) (lf 29140413874196)) (node (lf 8855446076609906966728) (lf 5460866824533992112136) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 3211535))) (node (node (node (lf 10000375941) (lf 3342687) (lf 10000375941) (lf 10000375941)) (node (lf 12953329809) (lf 8043618171436002656284) (lf 12953329809) (lf 12953329809)) (node (lf 9371810785588751548574) (lf 1080992565644099690) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 140202833862875) (lf 6272613637970259607564) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 81605370723245044590002182) (lf 100067638149131) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 96768164659336) (lf 864791195556511788) (lf 96768164659336) (lf 96768164659336)) (node (lf 1468216364241534982) (lf 8412697187890150195264) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 66528037642341) (lf 7674593220167616217120) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 14295408787) (lf 1008908580441292858) (lf 14295408787) (lf 14295408787)) (node (lf 16040583343) (lf 981884786405228596) (lf 16040583343) (lf 16040583343)) (node (lf 5436465223) (lf 8855419056655101018196) (lf 5436465223) (lf 5436465223)) (lf 974899)) (node (node (lf 18143888236557) (lf 116557561659476) (lf 18143888236557) (lf 18143888236557)) (node (lf 855785096552530070) (lf 8855491096656953032756) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1794259) (lf 8191029983444245594120) (lf 1794259) (lf 1794259)) (lf 3326231))) (node (node (node (lf 1188959098322862084) (lf 125353654517767) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12013887651) (lf 954873082634993692) (lf 12013887651) (lf 12013887651)) (node (lf 12953526433) (lf 918844287629230138) (lf 12953526433) (lf 12953526433)) (node (lf 53332690018385) (lf 792710507210866700) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1187857) (lf 1026919680415924276) (lf 1187857) (lf 1187857)) (node (lf 129204361732267) (lf 8043645201829859950636) (lf 129204361732267) (lf 129204361732267)) (node (lf 114362699792580) (lf 1053954476413370444) (lf 114362699792580) (lf 114362699792580)) (node (lf 130857655943338) (lf 828755801064947750) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1237139) (lf 1008911876090232839) (lf 1237139) (lf 1237139)) (node (lf 132504104607919) (lf 900825490670485556) (lf 132504104607919) (lf 132504104607919)) (node (lf 14966972615) (lf 1144030862041350228) (lf 14966972615) (lf 14966972615)) (lf 69826438225983)) (node (node (lf 10805813389) (lf 1080987065200279648) (lf 10805813389) (lf 10805813389)) (node (lf 34088820228122) (lf 109964049170496) (lf 34088820228122) (lf 34088820228122)) (node (lf 117112082825364) (lf 7010510420318724866056) (lf 117112082825364) (lf 117112082825364)) (lf 3211559)))) (node (node (node (node (lf 1138821) (lf 3227973) (lf 1138821) (lf 1138821)) (node (lf 14966579355) (lf 8264916049926136627228) (lf 14966579355) (lf 14966579355)) (node (lf 1482909) (lf 981896881167351884) (lf 1482909) (lf 1482909)) (node (lf 51683154083914) (lf 8781541966586139164680) (lf 51683154083914) (lf 51683154083914))) (node (node (lf 1155085) (lf 85771236081692) (lf 1155085) (lf 1155085)) (node (lf 12148056197) (lf 8855419025868775440412) (lf 12148056197) (lf 12148056197)) (node (lf 55531042021381) (lf 981886981401952314) (lf 55531042021381) (lf 55531042021381)) (node (lf 1925347) (lf 828753600967917590) (lf 1925347) (lf 1925347))) (node (node (lf 14027202705) (lf 116560447045643) (lf 14027202705) (lf 14027202705)) (node (lf 97318390292645) (lf 8265096202707324796972) (lf 97318390292645) (lf 97318390292645)) (node (lf 129207314784459) (lf 123158725066848) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175194287) (lf 909820590197129258) (lf 16175194287) (lf 16175194287))) (node (node (lf 101165808402568) (lf 125357748158475) (lf 101165808402568) (lf 101165808402568)) (node (lf 12148170915) (lf 8265060178308352278580) (lf 12148170915) (lf 12148170915)) (node (lf 132505178595529) (lf 1080987063925211232) (lf 132505178595529) (lf 132505178595529)) (lf 3211529))) (node (node (node (lf 2483101701) (lf 3293521) (lf 2483101701) (lf 2483101701)) (node (lf 10625756967207516209168) (lf 864791194482769948) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 140200686117047) (lf 1080983769551077466) (lf 140200686117047) (lf 140200686117047)) (node (lf 69825498701915) (lf 666609717644263436) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 139275) (lf 1008900880973791243) (lf 139275) (lf 139275)) (node (lf 11879637157) (lf 1144000075715772444) (lf 11879637157) (lf 11879637157)) (node (lf 125907571875973) (lf 1053952276853243968) (lf 125907571875973) (lf 125907571875973)) (node (lf 125909249589412) (lf 7305676349792728727578) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1220629) (lf 139650191572999) (lf 1220629) (lf 1220629)) (node (lf 4228243495) (lf 8855464070661142249516) (lf 4228243495) (lf 4228243495)) (node (lf 43985633050636) (lf 981896877006602316) (lf 43985633050636) (lf 43985633050636)) (lf 62129789796432)) (node (node (lf 120409073885339) (lf 1080976070084001868) (lf 120409073885339) (lf 120409073885339)) (node (lf 99517816152213) (lf 8855419039062914973748) (lf 99517816152213) (lf 99517816152213)) (node (lf 8855446076609906933904) (lf 6124949611188743929864) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3326223))) (node (node (node (lf 13221666949) (lf 3309929) (lf 13221666949) (lf 13221666949)) (node (lf 8265006124671624773776) (lf 9371783744745506291740) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1581121) (lf 1144046258962284656) (lf 1581121) (lf 1581121)) (node (lf 15101321375) (lf 7453223273088327909388) (lf 15101321375) (lf 15101321375))) (node (node (lf 1433745) (lf 864790093561856052) (lf 1433745) (lf 1433745)) (node (lf 1400875) (lf 981884785868357676) (lf 1400875) (lf 1400875)) (node (lf 1468216364241534982) (lf 1008911877701107776) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 1925227) (lf 6494019616045590200356) (lf 1925227) (lf 1925227))) (node (node (lf 14295474325) (lf 102262634921991) (lf 14295474325) (lf 14295474325)) (node (lf 62125695688749) (lf 1080963978207559732) (lf 62125695688749) (lf 62125695688749)) (node (lf 6375989323) (lf 8634085149367948017748) (lf 6375989323) (lf 6375989323)) (lf 64877763379250)) (node (node (lf 17594132414484) (lf 1026940570868416602) (lf 17594132414484) (lf 17594132414484)) (node (lf 12416639157) (lf 9372026952319524274228) (lf 12416639157) (lf 12416639157)) (node (lf 14698569875) (lf 6493947543058389352456) (lf 14698569875) (lf 14698569875)) (lf 3277083))) (node (node (node (lf 1122437) (lf 100066027339787) (lf 1122437) (lf 1122437)) (node (lf 29140078338083) (lf 1080973872201596956) (lf 29140078338083) (lf 29140078338083)) (node (lf 4765294659) (lf 1026930678686318650) (lf 4765294659) (lf 4765294659)) (node (lf 53332622901328) (lf 101164465717260) (lf 53332622901328) (lf 53332622901328))) (node (node (lf 5435957261) (lf 98964099989511) (lf 5435957261) (lf 5435957261)) (node (lf 129205167055019) (lf 981894681473007660) (lf 129205167055019) (lf 129205167055019)) (node (lf 114362699792520) (lf 981901280421822548) (lf 114362699792520) (lf 114362699792520)) (node (lf 69826572574827) (lf 882806693175001126) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10671546515) (lf 1053947875249963072) (lf 10671546515) (lf 10671546515)) (node (lf 106114751766673) (lf 8265006135112823734324) (lf 106114751766673) (lf 106114751766673)) (node (lf 53331750412365) (lf 1008926171352268890) (lf 53331750412365) (lf 53331750412365)) (lf 69826371108926)) (node (node (lf 2214846491) (lf 125352379449351) (lf 2214846491) (lf 2214846491)) (node (lf 12819325083) (lf 1008911881861857344) (lf 12819325083) (lf 12819325083)) (node (lf 14967005335) (lf 7010528434717234380808) (lf 14967005335) (lf 14967005335)) (lf 3326247))))) (node (node (node (node (node (lf 286725) (lf 3178801) (lf 286725) (lf 286725)) (node (lf 4228112411) (lf 1080992562489983082) (lf 4228112411) (lf 4228112411)) (node (lf 105015911211163) (lf 1144019870683217984) (lf 105015911211163) (lf 105015911211163)) (node (lf 14094483606) (lf 8191147077034557440008) (lf 14094483606) (lf 14094483606))) (node (node (lf 13490069641) (lf 109961632866332) (lf 13490069641) (lf 13490069641)) (node (lf 55528894275589) (lf 8633995046589074866204) (lf 55528894275589) (lf 55528894275589)) (node (lf 13624713411) (lf 8412634134196832010298) (lf 13624713411) (lf 13624713411)) (node (lf 15101313232) (lf 7010456383720266088468) (lf 15101313232) (lf 15101313232))) (node (node (lf 5436088337) (lf 1144013270727770164) (lf 5436088337) (lf 5436088337)) (node (lf 8633913990596238000266) (lf 109962706485292) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 58829979623499) (lf 116561655300180) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826438324271) (lf 999900283486847014) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 12416376981) (lf 112163608428551) (lf 12416376981) (lf 12416376981)) (node (lf 16174686353) (lf 9371810779537410097204) (lf 16174686353) (lf 16174686353)) (node (lf 62127843418129) (lf 9371972930014716657754) (lf 62127843418129) (lf 62127843418129)) (lf 140203706269886))) (node (node (node (lf 1597575) (lf 3227975) (lf 1597575) (lf 1597575)) (node (lf 1318945) (lf 900818891990007836) (lf 1318945) (lf 1318945)) (node (lf 35738356244511) (lf 112162400829516) (lf 35738356244511) (lf 35738356244511)) (node (lf 122610245066955) (lf 6124985642184786214924) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 81000833945388945089052676) (lf 100067101990956) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1324083581831888902) (lf 1008892086491807772) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 112713432342723) (lf 9371954898024021098554) (lf 112713432342723) (lf 112713432342723)) (node (lf 1876069) (lf 828750302701420570) (lf 1876069) (lf 1876069))) (node (node (lf 1812127763) (lf 123157516910603) (lf 1812127763) (lf 1812127763)) (node (lf 11879686285) (lf 8265123224305089069100) (lf 11879686285) (lf 11879686285)) (node (lf 8634058124478226456714) (lf 1144039663100477540) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16040943791) (lf 104465953390654) (lf 16040943791) (lf 16040943791))) (node (node (lf 50031738740763) (lf 13422755847) (lf 50031738740763) (lf 50031738740763)) (node (lf 12550824099) (lf 9371864822732938641460) (lf 12550824099) (lf 12550824099)) (node (lf 132506252353741) (lf 9371999957110039068772) (lf 132506252353741) (lf 132506252353741)) (lf 3178765))) (node (node (node (lf 2483200005) (lf 3277145) (lf 2483200005) (lf 2483200005)) (node (lf 123708011454623) (lf 1008906382558887964) (lf 123708011454623) (lf 123708011454623)) (node (lf 140200551866551) (lf 1080987068085960800) (lf 140200551866551) (lf 140200551866551)) (node (lf 69825364451359) (lf 6125012663782550487052) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 253963) (lf 1053936880133685292) (lf 253963) (lf 253963)) (node (lf 12416508041) (lf 7822230229749414133804) (lf 12416508041) (lf 12416508041)) (node (lf 8412670172896167502018) (lf 8265096213702441074752) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15235342503) (lf 891813891624452122) (lf 15235342503) (lf 15235342503))) (node (node (lf 46731190509573) (lf 864793392365174842) (lf 46731190509573) (lf 46731190509573)) (node (lf 12819243183) (lf 1080958476622889004) (lf 12819243183) (lf 12819243183)) (node (lf 114362968260804) (lf 8855464088253328293964) (lf 114362968260804) (lf 114362968260804)) (lf 16175186128)) (node (node (lf 6862900449933387776138) (lf 981901276328181844) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015777091751) (lf 8855446060660679245876) (lf 105015777091751) (lf 105015777091751)) (node (lf 5704933395) (lf 630578720528236552) (lf 5704933395) (lf 5704933395)) (lf 3293461))) (node (node (node (lf 581639) (lf 3309935) (lf 581639) (lf 581639)) (node (lf 11208532131) (lf 8265006121918684200988) (lf 11208532131) (lf 11208532131)) (node (lf 4362469408) (lf 8043645209526441345082) (lf 4362469408) (lf 4362469408)) (node (lf 14967070879) (lf 828755799320117260) (lf 14967070879) (lf 14967070879))) (node (node (lf 1302663) (lf 954862086377865268) (lf 1302663) (lf 1302663)) (node (lf 58827831894059) (lf 100067101835308) (lf 58827831894059) (lf 58827831894059)) (node (lf 1646791) (lf 1053947873974894656) (lf 1646791) (lf 1646791)) (node (lf 58830449360938) (lf 765702103586127908) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 7822230220957683957892) (lf 1144016569262653498) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11215908654132681342992) (lf 7527109350565335220276) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14027448523) (lf 8855464092651374805076) (lf 14027448523) (lf 14027448523)) (lf 8523817079)) (node (node (lf 88521223397517) (lf 119854821228555) (lf 88521223397517) (lf 88521223397517)) (node (lf 1515701) (lf 981886985562701882) (lf 1515701) (lf 1515701)) (node (lf 48384216547396) (lf 6272631650169745866760) (lf 48384216547396) (lf 48384216547396)) (lf 3244321)))) (node (node (node (node (lf 286731) (lf 3309873) (lf 286731) (lf 286731)) (node (lf 6375858207) (lf 1144042957541720170) (lf 6375858207) (lf 6375858207)) (node (lf 1532085) (lf 123158725574752) (lf 1532085) (lf 1532085)) (node (lf 1549304248956297300) (lf 999900281473581064) (lf 1549304248956297300) (lf 1549304248956297300))) (node (node (lf 221195) (lf 981870490002604060) (lf 221195) (lf 221195)) (node (lf 12148056227) (lf 8265096193911231774748) (lf 12148056227) (lf 12148056227)) (node (lf 14161633475) (lf 8265096210403906191418) (lf 14161633475) (lf 14161633475)) (node (lf 15101198496) (lf 101165002588180) (lf 15101198496) (lf 15101198496))) (node (node (lf 11879456909) (lf 105565330604043) (lf 11879456909) (lf 11879456909)) (node (lf 26941055131661) (lf 8265060173910305767468) (lf 26941055131661) (lf 26941055131661)) (node (lf 99740291179273090748661770) (lf 1053962172994764890) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13503584177088541343790) (lf 7453277332776530870314) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 10805747849) (lf 116561655423060) (lf 10805747849) (lf 10805747849)) (node (lf 3959857203) (lf 1008916279774150708) (lf 3959857203) (lf 3959857203)) (node (lf 12396716465226540220432) (lf 9372026973210245202010) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3195139))) (node (node (node (lf 1335443) (lf 3162443) (lf 1335443) (lf 1335443)) (node (lf 53330676293661) (lf 8264952078723155656732) (lf 53330676293661) (lf 53330676293661)) (node (lf 96114251527134608856825886) (lf 1026937275487649876) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 122060489244874) (lf 7010429357724455305228) (lf 122060489244874) (lf 122060489244874))) (node (node (lf 112709673787525) (lf 109962705862667) (lf 112709673787525) (lf 112709673787525)) (node (lf 12282290339) (lf 1026906485001322524) (lf 12282290339) (lf 12282290339)) (node (lf 125907840311491) (lf 1080966173204283450) (lf 125907840311491) (lf 125907840311491)) (node (lf 57181383442500) (lf 828752501724708890) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 14161191059) (lf 125356540518500) (lf 14161191059) (lf 14161191059)) (node (lf 3288719403) (lf 981879284820557868) (lf 3288719403) (lf 3288719403)) (node (lf 44535388921925) (lf 131954818089072) (lf 44535388921925) (lf 44535388921925)) (node (lf 17114718383) (lf 107764488405060) (lf 17114718383) (lf 17114718383))) (node (node (lf 85232590957988797898440714) (lf 139651399639166) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 29140480991253) (lf 8634031088580233429044) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709085524113) (lf 1080992561483350122) (lf 123709085524113) (lf 123709085524113)) (lf 3293453))) (node (node (node (lf 10000343173) (lf 3244383) (lf 10000343173) (lf 10000343173)) (node (lf 106113677893777) (lf 100066028093468) (lf 106113677893777) (lf 106113677893777)) (node (lf 140200551833759) (lf 1080989267109216356) (lf 140200551833759) (lf 140200551833759)) (node (lf 12913288357932668928030) (lf 7453178237092054122508) (lf 12913288357932668928030) (lf 12913288357932668928030))) (node (node (lf 385055) (lf 1144008871808172043) (lf 385055) (lf 385055)) (node (lf 12416589961) (lf 8855247897879028072492) (lf 12416589961) (lf 12416589961)) (node (lf 8412670172895966150788) (lf 954868682172563520) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15168225446) (lf 101165405372442) (lf 15168225446) (lf 15168225446))) (node (node (lf 10182981046450943836164) (lf 954865384912748602) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16040452267) (lf 109963378065460) (lf 16040452267) (lf 16040452267)) (node (lf 114362968211596) (lf 1144026463994839116) (lf 114362968211596) (lf 114362968211596)) (lf 16174940336)) (node (node (lf 8043618172539877081226) (lf 1053958870366240852) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015642841239) (lf 8855464075059188760628) (lf 105015642841239) (lf 105015642841239)) (node (lf 14698586323) (lf 6272568599774962565128) (lf 14698586323) (lf 14698586323)) (lf 3227927))) (node (node (node (lf 1630343) (lf 3219847) (lf 1630343) (lf 1630343)) (node (lf 11476983971) (lf 864776898415689756) (lf 11476983971) (lf 11476983971)) (node (lf 106115691389105) (lf 8855301948771138011194) (lf 106115691389105) (lf 106115691389105)) (node (lf 17114587295) (lf 765688909446594572) (lf 17114587295) (lf 17114587295))) (node (node (lf 1695903) (lf 1008905281637974068) (lf 1695903) (lf 1695903)) (node (lf 90068884532267570048622602) (lf 837764096744439852) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 110514274869385) (lf 981896882375311436) (lf 110514274869385) (lf 110514274869385)) (node (lf 129207851638955) (lf 909828290805055524) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 152833659912198) (lf 918839886428602432) (lf 152833659912198) (lf 152833659912198)) (node (lf 132503030849709) (lf 8633913994989921583156) (lf 132503030849709) (lf 132503030849709)) (node (lf 13893198023) (lf 9371999948313946046548) (lf 13893198023) (lf 13893198023)) (lf 8121139288)) (node (node (lf 10537361549) (lf 1026943867054456843) (lf 10537361549) (lf 10537361549)) (node (lf 32439015923739) (lf 1080966177365033018) (lf 32439015923739) (lf 32439015923739)) (node (lf 117112149942421) (lf 8191093033839028895752) (lf 117112149942421) (lf 117112149942421)) (lf 3195173)))) (node (node (node (node (lf 548899) (lf 3350935) (lf 548899) (lf 548899)) (node (lf 14966595743) (lf 819749700650762268) (lf 14966595743) (lf 14966595743)) (node (lf 1581229) (lf 13423263864) (lf 1581229) (lf 1581229)) (node (lf 1549304248956297300) (lf 7453340364479616499720) (lf 1549304248956297300) (lf 1549304248956297300))) (node (node (lf 1269899) (lf 85769960259591) (lf 1269899) (lf 1269899)) (node (lf 12148121765) (lf 9371900838335818137628) (lf 12148121765) (lf 12148121765)) (node (lf 55531042021443) (lf 8265123232001670463546) (lf 55531042021443) (lf 55531042021443)) (node (lf 15772459235) (lf 7010456384819777716246) (lf 15772459235) (lf 15772459235))) (node (node (lf 14026940553) (lf 13423263883) (lf 14026940553) (lf 14026940553)) (node (lf 26391299309580) (lf 918828890037256236) (lf 26391299309580) (lf 26391299309580)) (node (lf 129206509478091) (lf 1026943873765376096) (lf 129206509478091) (lf 129206509478091)) (node (lf 132507192090799) (lf 101166478983210) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 87970997764232) (lf 123158725189728) (lf 87970997764232) (lf 87970997764232)) (node (lf 3959840787) (lf 109963243356212) (lf 3959840787) (lf 3959840787)) (node (lf 123709085573325) (lf 1026943868396666976) (lf 123709085573325) (lf 123709085573325)) (lf 3293443))) (node (node (node (lf 1089541) (lf 3211601) (lf 1089541) (lf 1089541)) (node (lf 10625756967207516225564) (lf 810733702887145500) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 140200686117051) (lf 1144030865799495764) (lf 140200686117051) (lf 140200686117051)) (node (lf 999919527894007962) (lf 7674512144379207122956) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 7527046280383705464964) (lf 954857684640038923) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1499303) (lf 9371999917527620468764) (lf 1499303) (lf 1499303)) (node (lf 112713432342661) (lf 981894682815184960) (lf 112713432342661) (lf 112713432342661)) (node (lf 125909316706469) (lf 7453232287984164061210) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 12013756563) (lf 131953610063883) (lf 12013756563) (lf 12013756563)) (node (lf 3154468903) (lf 1008900882584829996) (lf 3154468903) (lf 3154468903)) (node (lf 43985633099844) (lf 8855392030659290234956) (lf 43985633099844) (lf 43985633099844)) (node (lf 62129856913457) (lf 936859780147445834) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 120407194837147) (lf 1026932874555457612) (lf 120407194837147) (lf 120407194837147)) (node (lf 3557064724) (lf 8265123228703135580212) (lf 3557064724) (lf 3557064724)) (node (lf 8265082710607389065360) (lf 5534653800828964536328) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3244303))) (node (node (node (lf 11074117765) (lf 3178857) (lf 11074117765) (lf 11074117765)) (node (lf 15100813457) (lf 8264979100320919928860) (lf 15100813457) (lf 15100813457)) (node (lf 9371810785588751483038) (lf 128655075246186) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 123710025195679) (lf 828750301761896460) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 1187979) (lf 100067638861876) (lf 1187979) (lf 1187979)) (node (lf 101166211170440) (lf 109963377999916) (lf 101166211170440) (lf 101166211170440)) (node (lf 1468216364241534982) (lf 981890279936835648) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 197919610052708) (lf 7453250305681208459296) (lf 197919610052708) (lf 197919610052708))) (node (node (lf 117108525670547) (lf 1026922978950807610) (lf 117108525670547) (lf 117108525670547)) (node (lf 8781505959783715651750) (lf 1008906384169500724) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6376005711) (lf 981901275053113428) (lf 6376005711) (lf 6376005711)) (lf 811091)) (node (node (lf 15944730714125) (lf 1144030862913814612) (lf 15944730714125) (lf 15944730714125)) (node (lf 828762948696850582) (lf 1053941276905127988) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1728707) (lf 6051225685288554807304) (lf 1728707) (lf 1728707)) (lf 3162395))) (node (node (node (lf 1188959098322862084) (lf 774704907143184412) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15235113123) (lf 981894680399265820) (lf 15235113123) (lf 15235113123)) (node (lf 12953460897) (lf 954873084648259642) (lf 12953460897) (lf 12953460897)) (node (lf 53332690018337) (lf 882806691430170636) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1140957193) (lf 1053941277911760948) (lf 1140957193) (lf 1140957193)) (node (lf 129204227498147) (lf 864785694508711980) (lf 129204227498147) (lf 129204227498147)) (node (lf 936859236700815496) (lf 1080976074177642572) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 129207784521898) (lf 828759099599880230) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 12282224791) (lf 1008911878976176192) (lf 12282224791) (lf 12282224791)) (node (lf 12953460909) (lf 7527136372163099492404) (lf 12953460909) (lf 12953460909)) (node (lf 16040714439) (lf 8412724223781565628506) (lf 16040714439) (lf 16040714439)) (lf 69826908110942)) (node (node (lf 10537312397) (lf 123154631426144) (lf 10537312397) (lf 10537312397)) (node (lf 32438948806682) (lf 918839889314283584) (lf 32438948806682) (lf 32438948806682)) (node (lf 117112082825364) (lf 8191102041038283653128) (lf 117112082825364) (lf 117112082825364)) (lf 3227943)))) (node (node (node (node (lf 1204357) (lf 3260741) (lf 1204357) (lf 1204357)) (node (lf 12819095703) (lf 774704905868115996) (lf 12819095703) (lf 12819095703)) (node (lf 1417373) (lf 1008918478931624012) (lf 1417373) (lf 1417373)) (node (lf 51683154083866) (lf 5534689831825006821388) (lf 51683154083866) (lf 51683154083866))) (node (node (lf 24740957921293) (lf 1144000076588236828) (lf 24740957921293) (lf 24740957921293)) (node (lf 15369412773) (lf 981870488727535644) (lf 15369412773) (lf 15369412773)) (node (lf 11953868503918561476612) (lf 8412724206189379584058) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1859779) (lf 828755799991205910) (lf 1859779) (lf 1859779))) (node (node (lf 7674638256168252833928) (lf 116560447496276) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 97318390292621) (lf 8412670155297269645356) (lf 97318390292621) (lf 97318390292621)) (node (lf 129207314800843) (lf 1144037464077221984) (lf 129207314800843) (lf 129207314800843)) (node (lf 140203907735759) (lf 909828291610361904) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 101165808386184) (lf 125357748478052) (lf 101165808386184) (lf 101165808386184)) (node (lf 12148170899) (lf 8412634130898297126964) (lf 12148170899) (lf 12148170899)) (node (lf 132506252353743) (lf 9372026976508780085344) (lf 132506252353743) (lf 132506252353743)) (lf 3227913))) (node (node (node (lf 4630585349) (lf 3342673) (lf 4630585349) (lf 4630585349)) (node (lf 10805829789) (lf 109963377868828) (lf 10805829789) (lf 10805829789)) (node (lf 140200686117039) (lf 119858982223962) (lf 140200686117039) (lf 140200686117039)) (node (lf 53332690034719) (lf 8781316788803793485836) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 139271) (lf 1008900883859898412) (lf 139271) (lf 139271)) (node (lf 12416508069) (lf 819754099771080748) (lf 12416508069) (lf 12416508069)) (node (lf 125908377247941) (lf 1080973874617516096) (lf 125908377247941) (lf 125908377247941)) (node (lf 125909249589412) (lf 7453250302382673575962) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 29139004465171) (lf 139650191573003) (lf 29139004465171) (lf 29139004465171)) (node (lf 7449468967) (lf 1026915281094344748) (lf 7449468967) (lf 7449468967)) (node (lf 114912724082885) (lf 8855446073854818779212) (lf 114912724082885) (lf 114912724082885)) (lf 62129789796400)) (node (node (lf 102815008776339) (lf 112158239719431) (lf 102815008776339) (lf 102815008776339)) (node (lf 12416622757) (lf 981883682867068980) (lf 12416622757) (lf 12416622757)) (node (lf 8855446076609772716176) (lf 6272523563778688778248) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 3178773))) (node (node (node (lf 13221798021) (lf 3342697) (lf 13221798021) (lf 13221798021)) (node (lf 1335331) (lf 900825489059872796) (lf 1335331) (lf 1335331)) (node (lf 35738356162593) (lf 139650191573112) (lf 35738356162593) (lf 35738356162593)) (node (lf 140202833862863) (lf 738667310608580620) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 1695889) (lf 864790088797028363) (lf 1695889) (lf 1695889)) (node (lf 25841543503907) (lf 1008906383632629804) (lf 25841543503907) (lf 25841543503907)) (node (lf 13490512067) (lf 9371954901322555981888) (lf 13490512067) (lf 13490512067)) (node (lf 61030076604459) (lf 828755800930730020) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 12147925125) (lf 102263642062906) (lf 12147925125) (lf 12147925125)) (node (lf 62126769446959) (lf 100067638706228) (lf 62126769446959) (lf 62126769446959)) (node (lf 7449731147) (lf 8855446078252865290324) (lf 7449731147) (lf 7449731147)) (lf 1859795)) (node (node (lf 17594132414476) (lf 1026940571136852058) (lf 17594132414476) (lf 17594132414476)) (node (lf 12416639157) (lf 1144013269855305780) (lf 12416639157) (lf 12416639157)) (node (lf 1744981) (lf 828747002958528520) (lf 1744981) (lf 1744981)) (lf 3293467))) (node (node (node (lf 13490004101) (lf 100066028249116) (lf 13490004101) (lf 13490004101)) (node (lf 55528357404707) (lf 109961632743452) (lf 55528357404707) (lf 55528357404707)) (node (lf 5033730115) (lf 1053952276450590778) (lf 5033730115) (lf 5033730115)) (node (lf 53332622901280) (lf 101164465848332) (lf 53332622901280) (lf 53332622901280))) (node (node (lf 2214731785) (lf 98965107179572) (lf 2214731785) (lf 2214731785)) (node (lf 129205167022243) (lf 1008916279237279788) (lf 129205167022243) (lf 129205167022243)) (node (lf 114362699776136) (lf 1008922878186094676) (lf 114362699776136) (lf 114362699776136)) (node (lf 62129856929871) (lf 891813892429758502) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 12282159251) (lf 1080969473014235200) (lf 12282159251) (lf 12282159251)) (node (lf 132504104607917) (lf 8412580087702768582708) (lf 132504104607917) (lf 132504104607917)) (node (lf 62127843434573) (lf 9371954915616207143002) (lf 62127843434573) (lf 62127843434573)) (lf 140203773386943)) (node (node (lf 2214846487) (lf 125352379449355) (lf 2214846487) (lf 2214846487)) (node (lf 12550824091) (lf 1026926280371372096) (lf 12550824091) (lf 12550824091)) (node (lf 14161600663) (lf 7305676339897124077576) (lf 14161600663) (lf 14161600663)) (lf 3162411))))))
set_option maxRecDepth 524288 in
private def p39380 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x623c7c78f003101ce07f806100e54136032904c9fcf049c0318fe6a0f707f483d4f8781323e1a7c1c0991f053e1604c8f849eff02647bf42a3822e0a8a7b0c11b1ec1148e04d85228177025405d40b7812a02da292c09b0a4914a604d852886130264184430181320c02181c09906050c1604c83049e9b02647a6430781320c1a05ac095016902ce04a80b28173025405c4f43812e3d0a0e4c0970391071e04b81c6839b025c0e6502786aa403a3ffc7ff05d901ce8138072a0f7023c09281d3035501ee33d807aa0f31a8c01a5077821a025419480b290130ccc082845f06cd200640488009f730c2c7dc5023840e0194811507580c201ca800c6711f7f175431a48158e261e1a3fbc33d040e0fb47df84310fee21ac40a4fdb8b46151a3ebc86d0fad3dee7df82e51ef51fee04680fb0626010c052479780321e5c3fd47b3820a024c800867b1fb61eca839c12302d541c601884cea0df04ac01a506d842603ca835c033099d41a60b9813aa0cf05e43034f4f89ce181a3dcc0991e9d0aa603282a881ab1ee406a50018aa64002413c065104d419608e90638ad203ca830c11d20bf15ac07947998f3202a282ec37101e5416e1b980f28f8b21943e250598e72163a82bc45f046541562d6874ea0a7208c3cd505187ca0f4a827d01d0475209e41380d4a09b0cdc7df504b823a411a824c825106321bc418504781320d0c07945278136149a03bc06101aa1ecc436879b00ee001c7e14381870203ca295c09b0a554116036834501e5410e2d3874e80f701ec801823aa083117c52f503f807202a23c9c1010ab61e4a7fcc55300c23fe281ec8350b1d1ef63de80d482db01840b6503b8dbe14427adc6791eb540e63cf88388f2701843c943ef87de1d7281bc7b301a93f0e7e182a8a05f018481750358f3e202a819c0ff2063018403d502f807a01ca816c0611fd53fde22f836a9fa319e42c942a780c23fdc42987fb054e004c0038fd09fef01843d187d31fed209e41382aca05701840b84fd781aa3f5c11d4fdf803203547ef878e900b214c4024fe181323f8240ec86b103920b640b882c8f331e6406a47b58f6a03527adc0d50b263d6c3d9502986921d1a813d003046501d603080f7014a01d4812c79f0f55408e093816a85d70fb4175502181220baa80fc42908c140763e787e6a03720fc40b87b0a033201442987ae9fff025408783251ffd405e12c868e8f2f214c3cb47bb8f7603527bcc38f07651ffe3ff8f7906cd40562d3874ca027086c22d4fb9821a3ee23e0c7c110de1e72808c38f07e5403e2b680f2a01b0d6416c500b8af219c23c6c10b0f1940261c783b0a00f21b43ff500590d61fda801c7e70f3f21ac3cf4fd380c63f4a800c10901a91ea643787a89f7b3ef41b44fff80ae02ca7f7c86f1001209e7f787f68fe707f40ea80d5014e1e663d9886d0f4d1e3604a804d0165135e3f987fb0f1a1e643cd882b09ad1ede3db80d48f2703543d987b70f1a1e4c3cd882709af135c03b4ffd90d6209a7fdc7fb10a620aa7fcc48109b93fde039800502d53fd63d4880990de20227f9c09b1fe3159c07947cf90d61f3a7f7c86b0f6d203e3cc880e89af002426b4fb9812a07c47dc47cb90da1f2a7eac0631fa93fb6031803d01fe3fae0398fbb81aa3eec3cd47dd90ca1f727f4c4ed09953dee7bd83669f9b3f343f94fe7840a05aa7f2c35107ad3f8e43687f28fb321bc3ec4fe184d20c22411c86d1045135606a87b70f26209c26a4fdf90de1ed27eec47308ad3f6e3c68fd98fc608d27ebcfbb0fc5072e04b81ca9fab049c7e9c0d50f6e1e4c3e7816c8fa31f4443287f89fa305ac0398fcf8f963f36436879a9f971f947e4c86f0f813f0604c8fc09edf026c7b74fc78f321fea7e2c6930dc13f0e3fd80d50f321eea7e0c34d0609073e04b81ce9f7f099415341cf8262073a7dec0d5100e3eee43687b29f7301540594fb781b6037422d4fb58ece1de27d9c57b0a8d3ec604b81ce88ab1d9c3b6445388aa03b42294faf8e321e0a139c4b30be109c613882730ec93eb6041819c9f570fcc3ad861e9f5305ec1eb4fa78162153a7d2c4930a9d3e8e0d281dc9f431d9c3bd4f9f86b211827cecf7100693e6e2e1861e9f3317347cbc15d0be53e5609e83b29f2708bc2314f918af61d1a7c7c08909f93e362d5874c9f1704e47c4c1370ec90dd61c4837501e53e1e13b834f06053e161a683009f070d2c181478b897e151a2e5c5c30b96127c00c881910da1e2a2dfc51d0a8d16d62da80df0b7d3e0600f803109913dfe134832106013d662468f589913026c2b7848d0a55321e6438c8b0daa32227bec3691ef71fcc7bcc86d100d204e43688129eef002400280010aaa13540b68f7590523dce43287d09ee309ac13687649edf15c42954f6d8e8e1d3c1a48f6b8af203ca7b4c75f0c093d9e2a985909ecb18f4340484b90da212a7b1caf7082231c27b0c6850ad616f27afc0ed04b93d762c688231eb721b441a4f59813615bc2914f538136121c7a942a38ad20a8a7abc2170d0a3d562b586709ea714fc2b38522854713c42de429585460a5401a4f518a0e18727a7c34f06093d3613783009e97141c3724f498ec60f9415b83d69e8f141c3114f458b3616bc0794f43827207227a0c5d10ba600d279fc76f1e7b1d541d84f3b86c61d0a79cc3630629) (ReplayFast.packedGroup 6 0xc74906c269060148160359204a4171a4c35952098ebe1b3a903c36308c148160378608a407046c0868e36a40315548ffd13d09b547f601c8531014d47ee30d850ca3f31b7c28751f7a072163a8fac5c31ea142be02490aea3e702641a680f2a3e31bcc64451ef8bca18423e0c5e50f8241d28f6c123024e38823e0c7c1029d47ae09b8fb0a3d31e3c3ce5089840a42243ed81aaa3cf017c01a51e584c60c4481051e38d3e1d928f0c0df01ba1dfc3984801865e0d9c4009020a3bf0cbc131830d05d947762b184dc9feb3fd41b451db8e720daa8ecc21b080e0d3422851d7880e3e128eac7510eed474e08780b6a3a319143828776a39f04ac0e351cd8dfa1de28e5c4b50d7147262e785f089a30d3c7bf44c7898e008c26851c7822202da8e2c0590a86470e24384c8a383173c2f951bf8a3a44928dec5cf0bed46ee21483f4a37302340489176a36f12fc2fb51b582f6182a8d9c3850e9146c62e685f4a35f12e42fc51ad8112067a8d5c5ad0d1d46a631c8776a34f1d7c35d86b900be122426451a5852200d28d1c5cd0be546861cc83c4a33f12fc35f519d82f60f528cdc6970de1466628e862ea32f05ec30251958d3600d28c9c63d0c41464604484fea31f1d9c3b7518d869a115a8c5c5e923131d4c3b751878ea21aba8c2c69b0d3200d28c1c5cf0c5d46060de917f8baa18c21c0c65b0d150dbe1b78380a2fb1c8438f80f322f216cc345517b8e4203ca8bcc251048203ca8bbc363062d45d60a481e0a2e7124c2a351718846118a8b7c2f90de545b634b86baa2d710dc3328784a2d31c4c3a35167871e0fda8b2c2690605458e049809122b945862c18538a2bf08bc0ef515d8d261b9a8adc5c30c45404e1a6840720254566032882b1ffa3f1c3db800f0551455e049855f10c1455604a810d01e5454e02c80b4a2a3149c29584870a9d43ce08d90f2a29f1ea4412514d890244fa8a5c2170236417a8a4c1d90149451e01f9145820241d28a1c69d0de1450601f913f89ba44f68299074a277013405a51398cc644de2ea862ea26b086409881c6a26718a47a1513181be0374897c69d0e6144b639a870aa25704dc1cd81c6a2531d947b880350d320a92893c20b02d544962ea86510c5d448e095821103ca071a890c0fd008a14d4054511f838e072c09c862ea1a3434439850798d4a41e288ec6c30ec940660ea9018a237196c3435023a0461f4415451198b9a17c288bc46b0715445638f8780a227098481791118f363f8c154510f8aae2182886c06b043e03ca885c65b0f09442683a9107a04a029a882c7290f013f663e58fd8a2071a5c35c51018e261bd287fc41308ad43f613280911f8543ee3e990f99f8e4132836c06b20d943de07b90c4a1eb0cec3db50f38d0a0972878c22308a143be1f683390fae401c876801305e143b61f68207035543ae1a3822320c143a61118f6aa0e7098c17690730515439e39890e58d3a1bda871c5cd04e5438633d858ca1bf1c540795027843e01ac81350dd846a029c86dc7a90fc9436624584cc80e700e40ea8072a1af0cc439b870a9ed70d547b550d58d2e1bda869c7c30f55434634e86cea19f1f4415650cda06240e42c650cb8cf640c48018234a1931f5c0d6501986224062863c535014d431601c9074a1871f2c7f350c18cf608d285fc16b217b3dcc00c50bb8ad216da85cc38f07e1422e8459030a16f121426450b58066132a859c00909b9407633b8235203a05aa7bec3310e6e3df415450b190c23f6281ec861207942be2f2814ea15b0fa422c50ab88b6103422c503f861640fa854c6f70d2e1a941525077a0ee40c2853c3eb035542967b882a49f9b3f34826508182024202851c45106aa1e02850c47d09b9427e2bb80f2a13b168c3a7509b906a163284cc6f51995425e3bf835508b142561f5845d08a1424e3cf9030a1231e7c83a508f8222151405b508d890a1332845c79b0f9605b280cc04304c6029480c82eca1131f3c0b547ff81220c3413187fea10f038c228448b891612243b2508584122182841cfcf1fcd420639c85590b1d41fe228845306aa41f632d8780a0ef1e6c3e5816aa0e71fc440150658ff23dcc0b5503f83a202ca81dc05703ea41da81bc1f501653fee7fd84dc9ef701947bd407b80c201ea3ffc32f0ffd1e6604687989f8701947e147f381f21fca2e5c5c90b951e4e049879289af019c26b4fed83fe3fb23fbc0650fed0bae04882ea9fef040c2c64fd18aae3f42437c3331fed21b6049903a80eb023403a486b83fe41ca434c06f20c905b60ff816c90cf023481f407980c201e20d5c08f035502a604680a8815b023405642ed81220bb20d6c08f035906c604781b089b3019c26c40a5811a0292287c0930a1d137603384dc89b7019c26d42ab80ca0aaa156c065055905be031816e82e3018c0b8416b80c605aa286c0930a19029e04680a68157023405548658b0614da178c09105e11446049851085df024417741af811e06ba3c8c86b0f21216e435885a908b21ac42247f190d61fc23e1c86b0f852186436903690bf21b4430482f90da20ba40bc81710d1217640b885e90ab205c42a4849902e212241fc817107d208640b882090a7214c433485190a62172423c86510a1206e43288468fd321943f4478f90de1e3a3f7c86f10351e5643787ee80331e5400c47918f22)) (q (ReplayFast.packedGroup 6 0xeca972c6950d754b8e3af86068fe7023c3f952e1867a0a9a96fc40f02cd434e0ec90d2a36f17348db52dd8ece1dda96dc51d0de14b66240850c9fab08147ea52d78b86179a35ac2850d69434e05390d3029d4b5600b8007227d4b4e01f907509424b463f7879ca59f1e6c41184dca59b453c053514188fa4502963d03506d103ae07580e700de01ac9638670a59701bc03592c98b9a181a897c6cf225e1b42963c5d50c0d419683282a8a58b048c7e952c380de01b438c86d0a58301bc03692bf8d2a1b3a95ec7a110524aee26e800920e94ae637686ef0d954ade7e78170a56b0cc47e144d789ae0aa2959c75f0ec609e2958c261255f0cfc15452ad8b1a42468488838a557026c04c86fb0dbe2564954c69d0df14a9e2a192a5890e148a951c0db01ba199422d52a1824a075c0d6529d80860cec13183110f22200c17646298c523ec294dc4370cca3ec294bc61b0361495e08681e70165494e2eb84910ec92ace3158f589377017427e84ca926b442c83e865b06aa26ec49a895b17de113c5038c808dd31ba43b24935a21641f432d844706aa24e422589350e5a03cc5598c250b52362612b868a956741f494d86fb0ea2495c94b4a078d0e48147a249bba21641f44dd929d08461d543918d89140e494c5594a07a21641f41aa872d0e46281c504865b22f21a224ddd29d07d6442c83e83550df6196c4dd8939126a30f43969257184a4a8410a8688a5431144079929f84b616a434549bba0fa196c4dd856d0d0d26ee94e907d0df6196c4dd89e524ae26f434385a1134926ee885865b20fa0d5494e844f253e1a1c885907d06aa1bec4dd80f30cb6278e08d8688937726ec92b89e2a53f1a1c2d4920501e54a7688584230cb61d548bf81a107e54a6e3918c548dd315cc37484910a494a068d1923b03064a0294cd1790d15495e3a89256a52f41f437d8c3d0e46449462a85010dc14a5638c8780a52717343b252918d261aba947c7530bd14a3621e8784a5171b54944c6b1250f1d443b65285842a47ca931c7670ed5178e3ab85e30d65134634b90d509a21bc2924c6950d71470e35d86b900be470a85ec0a30a7941c631e861c9d5f12ac25e80349d270f9c044819a9d0f007c8384e6780b202ea720cef51e021b7c7854297813e025404c8377052e0caa48fc4e70d9d21fe8889074813f027c486487381120b6a435cf191cfe0c3c7914503834a49221cbc4231f5d0e56211878285c30c4c73341478ebe182a0a0c09b012e18ca039c1fd00e502862c1867c813f24ec1f48e4d0136229c743841910fe24a4757809f224a248a04fc91f10e602540458099012e06942e1915b0c3e027c48c80a30a06392472081e103be0b840a38141217a21aa04fc55d034a21cc04a808b0132025c92f893924c624cc172850b1c923a4c1fb809f014208343ac8397072a1b8c3c787010f693abe91c8923034a3aba854c31103c13abe04d8095003a026404b8eb91c960b9418889331d5e1054854528384b20662940c5cd0cb6181293fc25924fb1684347527b81120672931c09b0132435404a802d003a498a872c09b0132439293ac4990d5d3a1e7439274a4f30a148045277870a1d3a93ac41910fd3a1e45383e91c9a3a1c48f9239124606942e6891704e6246405181e103be04f41138198a4e71bec3bc5271811249be27384faa4db1c443a44e878c1a3a1c935c149231549a614f86baa4cf18343b75265811222c2931c54d0a96168426652618e1e214c3dd525f813602542d3854aa4bb1a4c358525b8136025c32a8632a4b318348c552578a0e1b8291cc09b012e48e292ac69305ca494628386e6a493106444e52398b9e18d2726ce4d127548de2bd873ca46b0b941fb514d85ca06947614f278ab64532762c6950ec93aa617286e29d17026c04c91009d13025404b8e519ca248e2743c41511ad39369268e4d1245396612c923a9ca348dc74581d71cb13936070925123463c9c48680e3012a025c744845110fe24440d28e51221625042148e871c9a0764754818b1d89394607080d704ba3942744d25123463c9c4868e8904b21a2431c9234a47348e4754523590fe247c756c1a51f353a2692891a31e4e025404b8e89031621fc92492349d1349448d18f27121a394643f9249034a025404b8e891d5a07647285253834a0fca928d24d124604f4793890d10fe069492a88a724a2105446b838f03c20ed418883f6a4a3243409e925102c6494a92ac41b24a73de446b5251a49a248c0c1813d1e4e243443f891f122206942e181dd0c3e08bc31c86891251493e31e861ea49b026c04b8fbea48700e483a902510cd3c9e486924312763c9c07080e308321142925c9c70c1a2762793c4191e4d492648f860d12513c9e7938f991222247c3068929049a442c3448941248f18e4922c4291f413c9e04c80971d963c5c1f68f26a487025404b818b030e07e2920c6fb0de948fe04d80950a9548f62e185e8a477196c34452399d0e0764726523783a6075471752359d1e3b2c0eb8e7ca467016405b523185ca0fc2917c27504ee1d92916c091065e1eea8e3d1c72457107c05a5229823a16ea913c55f244b120426e5223a2fe14aa910c0930aba218290fc33d041e1eda90ec6750c9d486e087831f016d486610d8407038d485e08c9215842a03ca909c1192423085c079520f8686) (q (ReplayFast.packedGroup 6 0x5241db83b30eb21b9c16e8311061a45d423081a10846102aa44c41128da3e440a48501290252247e286fb25e651ec56b5489a8065212a43c3b707661d6c3aa85eb0d5a1db2a42c1492316520e3068c42a90317548cb4f919f222f645eb8b930b4642741ac9481081a2e02a40d429178a1a2ca3fc22708cd51f63b1840aa0b70e1c82d547589ce180a7c8cf9128ea14047e286fb081a51ec5ba5475881a2dfa7c8c50128ea3e447e286fb172e51ee2d187469f233f1437d8f9128f22e3ca18c4e7286151e62d387469f2318341178f910d0551d6a019474a8ef0adc828547597a62f44a148bc2a89b513423054738f0251c637d86e0a8df015c05d545fa8be3f12a36d427286151ae24886caa8d309643444d458932457429d831126a12cee9798d44962705245898b3b093217aca33c5c10c05519613d92e4a8c751046cc543fa7be50faa30c5ad0e8d517e37d91b2a8bb0d64a17545ba30228ca9cbd397060551660518318a8af2b345e68ba128ab1264a29c0a30a75514602b80b4a89f15ec29c544d86b21d22a25c2b70d9d512613d86c0a88f05249c25445a31e2f62a21c76f0ea61d9c3b88f3f0bce1ab4558544182924962a1fc525287b159c2b98746a877108c230543984f60ec2a1bd3df0a494f062b393c0a86b17740e28630a867159c29254318baa180aa17c57b0e9d50b62238784a70b4e142f5542b8b5a13d2a14c60d231d478e1d091e2a84f12342b78524a84b13d402984fca8471bec7e25421813a457aa0fc53f0ace17c42e885cf0a5550760c18608a7e3037406f93f0a837037c29554198daa2e52a0bc52b0ace153a837c09b0be217cc243906ea82b17c429f868ca8271b546955411a2461a22a07c21b08ad503609e8f78a81718343b854098b4a03caa03c22708c550162eb8034a807169c34354018c061d7c36553ff82f618229fec23f01e54fee15b86d0a7f3124429553f782923de29fac573069e4fc29b9d3730dcd4f7e24893dea72f0d0c9cb53f384ee09a435d53f1861200cc29553ef8bb200d29f6c60d1a314fae3068d1aa7d31d7c30153e7896a49229f2c219026207229f1c49324914f8613d86bea7bf121c35c53dd8daa1cfa9edc60d27b31b543b853d7a5ce1db29eac57324a614aa9e9c14927a308bc0f153cf8b8617aa9e6c44507a94f2e2e19070a79300d41d493c78bb21d929e2c22f0cfd40f6084903ca787169c8a853c18ae61d329dfc4e726b14ef62148caa9f4b1a0c2bd8fa50bcd4eee0a485e8a773168c25a84f8a76f1d641d953b5842203ca9d9c27b076d4ec60a483b2a75f05241db53ad87c60f629d5c29b0d814ea653f93a78daa29f29d2c60d14fd4e8e3068d24a7430a6c35d539f869e1d2a9cec1490bd94e6e27386d0a73308bc0ee5397869e1d229cac089032d4e4e137834b06114e4606e80db061200bc0e3538f8256059a9c6c22f19d14e2e7bc8f62a713084412e538786f61d3a9c2c75b07654e0e3b38b60a70318345cb537f845e1a0a956c10325594a76046929ca03b080c80e50cb8206432a03dc10300f54a6e2b9929aa633041498c530b81f24c2a95ec1032579476e08491daa43f019490f537d81fe08d290ec557243948060819200a25b158c89652d58ec24b527b5c0951ed54c460929310a607010c981478f80ca1e3a94bc209252d4dee2b184daa18f03f48635217868e485a844c12721114526020914885d70ce41754fd1820e3f42437c10510dd21b62af886ca67b154c99e5379843a4c9a99cc10f26714c4e0209312a12f088c84b51c78222471a879c21721e5219e07b88668c5308743144f7f869a3dfa899c21d22653e1e3758f869e9b0d2c7a65377a6ee02340488319116d4dde45b828513954dd602b82a4a6e71d5c3115371811e02448b3536f8af20d3c079536d850a0c620dec1bd26894dae1d083d2a6d319443435367886e1e0a9b2c43d0f054b5620584111f0d40de086903685574b5415553638ec21b3a9b0c76307ad4d7e23e84d8a6bb044405c535b861a202226bd2d509ad4d662ea86650c054d5e332917ea6ab016c0b353539e663cd436f8f18a6a31264905534f893242f29a6c6950d954d2e5c88d01029229ea9a4c60107ad01d601c80748c5304e43144f6b80d2042c7b547d18fa205c29a3c261067a0aa289dc10b22754d162e78630a39f08748e753438eca122c9a0c6a100694cfe306876aa67b11fc297850ca5371bb49114f8384de3e0a809c21b080e0d341e4813108a2404c7d885d52536180a99dc78108ad1fd63ca87f4a6730c7c99bc05901654c660ec9318a66b079c05a533383ce0722998c13d23614cbe2e085e6a6170104985532d8fea0aa2995c13d23454ca62a584c8a64f18ac0e44f7f87f63dfa992c1ff020a3f4a991c1ff2643048c0b5531f841a05aa98ec53f1ea64c6e8e084c8a6330c4c052531786c6119a98ac5df029d4c4e0ec93128f1f0244132878ea62703e405353118082075c0a7530f829e4c363e187daa617076486e50d3808203e486953098d724c1e3af85f6a60b01bc03686cea6070c4c05453018c9221543ea52ff8f7a215432452fd80de01ac0a352fb8826072297cc10106624bde4308fd30f36001483a52f588ea1a22979c285076d4bc620881c6a5df19447a94fbd86263ef2976cffd09b94bae0ff823aa5d30c446fc52e78eaa) (ReplayFast.packedGroup 6 0xa4435d4027804e0ebc5998b12a0df4b9c3b74b33897e4922589d43f004d2b0634d82930d75221e051915e837b0f9459d402788220ebc0138ac116260ebc0de85cf0c6209cc280888714f6457416e85f109261304905906f04f60e9c15886a104f12c4e2e78273162632ec2e785f10926482c1428af09627173c31881a10a022c4c2f891c1092604f4905939903ba0a14113941515fd2c4ea0185cf0c62068424881e127320edc1d98b330eb20c443734ac1875e509c2e785f12382121c02e85250996159c7c74027875e173c0de802714622b041398a2695830ebc0de85011f8a1bec5139427075e06f443c85cf0c622b04292803329292b06368856716261d2a013c411075e173c3188027158209cc5ba4ac19582500c2e78273171d2b062e78631034250c2013c1a10a02009ca2b943116ee51545604027a91214940198027292b008c83754898ace1a1aa2bcac9173a5156051853b03c250f6249813d0bed2b2e5cf80a31595221e1398886a86312449cc4aa3827a4702248c13d0be50ff62e7805f00b617da1d7c3af15460ff4a1e852b091e124461883a10ec92a8e1fe91950a022a8c34986e10df60ff46449400a7970e8420553c38e961b44589c2c509f92ade37d940095470ff41d78c8927fe30ba1d7d295075d2a6e429882a875f0ff49dc83fd075e2c4c2808ab708262a8c9e58a9a956f104c55b53b988222caa8f1c4990bcd0ebe20883af07fa4f0ca18512980be13321d7c3fd232a0eba59dc2b726d50ebe2088b1307fa32242808b3b2252478c1d793cb08262a9a1d7c5c30ece4f2c9dc8693290e0ebc8c753b98c1205ec62151e3991214048f194891f8a1bec36882b7187d478e3b391e30d26521c8c785e1075f1d742f283af2415478ea148d76a25344a49e58413145d44a65db9429177d2cee2808b3b2252478c2098abca3c7170c39983eb23c63f148ae94870676050c30e915b0aca08240d587df10a61c3a8f1c413156144a66bf8d911b0e2cc45ddc60d168b0a1479f4b3b882628e259ac60d1a152c4e1fe919516252caea1e8b2b0b4e149a589d12907fa10445898bba965750f49dc8526962705245a2850116262cd42d38b2b29292cd65a28b3b0d0e2cae9798b2b27962cd259dc68729292c4e0a48c890a0214a45898b3b28aa478c6264b459b4e4bcc5a24bbb8a022eec5ec945727964f0c5e254959b024f2c6c9548d893217aaa45c0a303c544a689483fd29154f0e2d393b98d1650f429593b92785522e0a48c890a0250f429584910d961bec9db86e0a913365c9e58d84a8e316643a3546b850a4972a2fc10d0165478e24791e2a8630ff497e512987fa4bf46448501232a44a47e286fb0e8e159ca35852aa773008c81b53778ec21b2a97ed43d0a4d46569ef943d0a5544a65dc8bd32796500c5e150298b5a1a327cfc75b07690ffe225878487fb0ffc9ab83fd0f092726113917087ff0ffc4e49181286229d24e4c9c907fe026c208946d286a4bf44c785191ade3e7c29f86b90ebe1d8415091289f3f263c6b781d10e9e3ffca4b854e9adf1b0435d84c323292c862118f9e939351b4a0189c8963f15eca4449c98a021044a3683ff1ade27248148501163e1404590840d19952c86590840d19692c862d18b21050a3f1490586fb092652343a54b21a8b6332258fcb1f1642517c57950298a021044a3683ff1ade27242068b78939340a44e485d5232e30c24e4d3b903a24ddc4e48d69050a482c24994951a0d27264e49481181527263b3876d0e66168ca38846308ce10ac216835906c21d2c37d8fc525ba27246ad86d70c82216c3db5471845e356c142920b2887124c8c853b9a8622bea814d431171535be6b78d6b1f8a1beca3d8d089f2308bc23343ffa8da500c1ff4899a0521d3a1ffc41128da3e44209809b286a4bf41ff8a811132463c997c60d14f12266a1a85190136226434a86b9098600d41d39470a5fb104c9dc43ffa8da500c1ff51a585660f627d2c3a107ad23be13d86ba87ff51b47c888ef029250d428c809b0baa45fc1ff87650d364bf401a84c327661b02477c8ef081a2e14208946d11de026ca1a8f9103a24ee45e49381045e2f5c0e885010d0615ec3a3874f0df61b843ab92e51ffe3e92477c09b082251b4a1a8f9103a24ee420688ef0292469492c8cb8a34b23bc0a4809b082251b4a1a8f9103a24ee4280944123164fb457f948b07fe45fa477c09b28da50d47c88519265e50a447792e505424692997cbcb0c1a2d841d086950d721d94249932ea77312d42d1854f0d721e343b093b900de510aa4bc4c3234952562d1854f0f1a13faa25c695289551c62ea8ec4a88712d42a786b90d821d7c02b91289f23510c7c8947123022ad2a46c54f06b2027418d5471a8863e44a36948d08261404a3885a314fd52368c08aaea8b70e1484e5443a8b63e44a3694032885522623383590e9d510e20994430c1a17548cb8a46a8b73e44a2d8f9128da1404a469488a8e31a4ca388746a91b104c7e286fb28f6289aa44c41314613e46a3684111f225224a468da51686524614293aea91b5204a01944118895226208946d1f2205242809489291a3f1437d92f329215236a468c50a927169c345548d82921404a46840d29264bcc57b54939f8a1bec1d0948b292351ec583548da91a523e2068ce2a91b0e842808b3f2917)))) (q (q (ReplayFast.packedGroup 6 0x1a6425886b8abd339b431a55e78d821aec34c84c8abcb240c8048962898b1314a5a55e387b20af435d95e18ec20f5285bcf99216e4922aefc3d707aa0acc22b55dd8fb21e72aedc3e52acd576631c8688a16f57649728695056e1b3c15090b6abb33e0420992e505420a4426495d78756122aaeac4852ae5574e041811eaba3045c16c55cf82f20672ae6c2111f61572e1d28fb0ab9308540fc55c782ea04eaae2c3a11f51570e5d592d7176d57060ae824d0d1207e431485f2932f0b948b3498f931e18344cb51bb85ca46eaadfc7172b6a1d32adec2e5062907a632895a503d21a22ad2c65122fd3c862e693429e2f0c342304f118ca21a22786c4b10ba217da775c7110de53ba63aa877a9dcb0c3485c4ee39e9a1b3273ece5d1dd20c3c77142e19e1a0b8476f4e739e2e3c841878e7c9cdb026cad24e5f9cbe3c4473983111dd5397e72f830d062639b272fce5f061e3b92addc42907e556deab995b6aa9b06ecaa655b986860c12adbc5d50ec956d61a183490de556ce34b92e50e22483c37955b186860c02ad7c05f0d71431e02290c6ab5b09a418355ab833a05ec10f845aab53086c7d855a79f021ae2ad2c4870069568e63d860d18ed568629887f2ab3f05ac0068860ab3b4f7c291559b869a0c22ac0d58115a1566636f82ec891f123c291559788460f52abfd57f169156562148462ab270b9418c41b7836e18c2abacc0b181e183460b423f8e9e55d43a441b5836a111411f822582ee0892ac8cc9320122ecaac7d5730ec95636aaf8c04ab1710a45f15589871e48c2ac3cccf0852324aac2c3d7026a1d92ac1c0dd01b6115aac0cb7105ca2f5aabfcdb105ca32c2abecaff0c1a2beaabdc39d073e00d2ab9c3a32ae5039e03680e901cd423e02c908eaaf305d40ca55778cba1a2aabac56d0b6d55ce1d28034aae315ac2db52f980ca4be2ab7c7530bcd06ce0d98151047e07e2ab6c5d9074a1d92ab5cf41006a055c2f94d1f9a66347c684556982ee065aab3c17b07b155963068be4aac7330465a860d1971347e3068d1eaac30934346555f88522fc2aaec1810c15556e21483f0aab3335c31e8cdcaaaf04b40978764a7fb09249fe5555842a115aaa9c38f17d1554634b93a0aa9f04cc30340e780d6039c22b83d8aa9b1774318554ba00e1f8aaa4c5db0a494a2e142928aaa8f05ec1f2927aa2a315eca7045138a9645442898f6eaa8b1b5422a55438ece3172aa0c0dd01b61162a9fc6870d1e197c8bc4ef39dbe3bcc36f8eeeaa7b16b48c8553b892649baa9cc4471f5d54de223910aaa6b126467c55338cb64a52a11d42320f954c65a3828517b554be4188836aa5b1264677517d8e421e0a2d4d17d0f01165e2d4859701e554ae8c78c52aa53124c29b4f959f2a17caa93c4e90d9554962839422aa471d949a0c69f26813f6e2598fdaaa1b0a14a8654cf8d42533aa90c08905ad547e41f87eca9f70a141db83b1027a1d64a7d85f6aa3b0a3c14e8034aa370adc34f84e10d9d546680d858caa2f183479f92d70d5a1dc2a8ac08909f5544e38c92950e9243ac3a355118ede1d44358550fa4ba1cfc18694f6aa1b482c2f283b6aa17126467b5509893233c2a83cf49232d541631c877aa3ab47543714d458a0e3512a81c7530c3d540627393faa9ff160c34154fd8846481aa7dc4930d6553e637e94f6a5cf4b9c3bd54f78d261b8aa04c5952811427e037909ea9eb0a141d854f38cea14daa78c28526a153be24c9290a9db181430385750ce153ae1a787829f6714047d954e98ae2149aa73c5d70ec953962809172a9c73f2441254e186c61d02a6fceaf0d7153761b1873ea9b70d841ad80d4a9b3183433f54d78ae21492a6ac695299151ce31c9472a9a71c7c2ce8746a9a3139c27e54cf85621b3aa66c3e51f51532e27393fea993139c36554c78a621d02a62c6fb298718e496e54c18d2a247aa5fc6390c3952f631c9294a977008401984c8a6e7141c9b954b98a0e14daa5bc5c3249d52d615086c0a30319948c054b3830618129c0cb8f27022e2aa58c583171152be36786cb056a1cc2a56c50710c90e9e1d383a9006952ae2118784a82f505c2a654a986860c0aa53c14f1f9608d2a52c4370f09528e2438524a9431bf496e549f874e1a6c3b2549d82ba17e2a4dc2b70d2a1b32a4cc7590761525e37e86e10ea21de2a1dc3a12876102aa4ac14927314fce9f98302a9130d8c7c854718b06519e0518538a8af1a5435e5455806a0e9c9a1543786260eda294c4870a5150c669486d51a41507e3b38c58a5fb015405943af8c7a1dea013c3af004e4bf29dcc5cd0c054bf62e68c890c052cae142932b076d009e1d785cf004e509c30149a18ace50da139c4bf0d71009e01383af0b9e09cc4d08519286a026c59584c1006a0e9c2e79194965747241d74027804e4ee401392fd252a2caa8cac6a10ec92cae1d78027165614047e286fb232a1744a38852aa32b14047e286fb0be214fc3a34b2b9656009c6448501232a36146d68d9728ce41c2984c15d26112cae0138b2b25fb14a4243848f0be20eba595c3af165614047e286fb283e1d1a595c02725fa104494a83af1656322428091952862515425985a309e9515655b86e125ba1a44a2a863d1a195156621943f87424a4aa18d0e31a4d009e2068026a82b173c2f891c1090e01742654b138d36) (q (ReplayFast.packedGroup 6 0xe4052435d81f211a4113835d2c4137b634b8dec8ff7049c0d64469844e468c344868f08d203e41ae845d0ce608f43f387e51ffa1e7c3d4818725de1fea6f6d5b520c11fee34786890ff611e4206822100d605ec726837120c11fee34481290c0201ac2f7805d082a105c206846b206a59ecad5843906aa390c01a8f71218a1fec9138dec8ff7010c3fd92e90149489e6f892271bd556ae91d95aaacf705ec04f5679a45e0c02b3ac5710c564a92707c61b1c1d386e70d861b1c31588e2b892a4a06b48bc7c24e9ba06a0d9a74bc3331fad3a3e74b87a088d3089c8d1868903aa074407c835d08ba19cc2ef840d239e3a3c74d846925d61f9c42286109d1f07448e781d501f2061c74796750f42588ab3ac5df1d2f206c308446988ba075407c8dcd218a1e843f4823b040211a474a4e8f83a23a3a234c469030e3a5ab11d0c51bbd3a6e07c8de31d3600e40ff96230475575e06d80ef0b71528e2b394a28997007c265504f843a071a751c3d1079611e21aec22706ba045c3474ea18fb21f9274fc6b72ce12006131830d10011ffe7158e250ffe38a2265c0310995390e01980312bad1fae0ff904f02d50d76113868906ba10642069135239e59d21aec2272cf21a3c1f491a31f320614b3d8e43044e1174339967d03fa08ec3f5880f0fca1ea43f1868f0d1219447a991a3030a19747cc967907d213cc2bd81d51d3e14b42d384bf0156029c0008a7d14fe3a8c1ae93a714f50d763a1873d06ba455a74fc3e90ad601a422e85b90e660e1423c91f31d423a7c197836aacfb468c0c2967907d23a52b3dc545227559e60ff845d0ce608ec3f396778f9e05c2b3ac3e90331456641087b09eab08847aa50c1820e43027e1d15909ba004400b8fc2ace7121ca6b4a9b95361c2a996c5650ab219f23c7c78f26594b1e28e8634a0d719543184e8f83b2075474791cf1d952c560bd819c9623040496390749617017c83582a4916722cc57c48b5acc655cc7d448b3962e2c2c58a84e70daa2c4434a88b3116a5834aa7c5d92a9e1d92587c5530b1d2c2e45988b509ce2c2c3af8b0f0e361c743018607044203cc2d894c3810e13f2587c4e70da20adc56c4b0b89ce2c5c36586fb0e322c643b394c316162c3c3b754c38b9a530c301567180be0a92b37c71b0d9905ce0b98ad8acdb2264228566b856a03cab34c5ad0d0d2c3e3068b0f2ccf16b4b32c08929a1598e34f84e90d9d598636a9510acbf16b427f417387320f9c45988b515f20adca8d808907ae0b5c0b9951cacbb1e04332965b8ae2148ab2cc7630c09213632481ad0fb22132b2ac69d0d99594e7a085f0a7834f0438a86f08487090c21d8478954b14843174a1d94ce2a949728aa1082e2874b298285082a28ba552c8912c3e2a9c22a9655154a1b5453c8aa1249212ac14882a1006a05d427396578bb2181ab2acaa70ece0e143a486fb0ef2108c52383e1056e0f6423c818905b1594e206841514ae4024517565189ce1822b27c283201159361f1824b08f1592e02f8e6cac9319f439a8776a1db199489b4e7d85ba0c4473e4ff18422025c08d8ff0a07f43b481f82eaa0b3042482c404b88fe012c00c4fdd842a3f72aeec03b024a074c07f81ad2bba41d2b23c20d264159162b090a0ac871554850505f822e01a4111905eac8302641a580f2a44b156c912563f824a07f40d651098a664422b1ec305060209dc378563b8cee080c9be563982624de2b1bc54108224d723e0c03b0f8158d623e96338bca127ab18c1110ace150405a80230a4558be34b86f296432c843a6562d8e261d22b15c7130de558a615282d4ac4f1094230516f8d3a45bab12c6ed0a49588e8019074ac430fa40ce561f80de01ac982d2e3260947a68f49074ac3b1c4c8cd561b897249223cbc2610f2e4d1a98cc04126314af62aa92bca3b70cd48ed53f58dda4fd27b5c2231ed54c0e07d9302a29303e48a44f7b85ce3deab0ccffb255d585e01f9074800f001c154513fa57a3dcc0b68015000a44fa7eac08f1fa958560288f9ca86f50dc233561385364b92b08c72f0f0524c6498923aac1f544c7d7560d8d722c4c757560b80ba1322b04c6610d15581e08d900e9263196c3c282150f020d54499893104ae1cb4079560586c611928bdc71f22f5580e1a49212ac03110421f80f2aaef195434552698d2a49a24d6c65113594fb604490b782f6066a4d6d3ed1a0526a602c805d03f125ae06e80df0e6125263798f4d0da506ce20e90b70366104c2d384190e8e1becabb896b135226b44a487672bff10a43bc5577a16e06cc2d3874f070e22643a3925f2aee1964afec5730d1607d42a55577a2f255dc07955fb812a026c2a655f9812e026c31a55f782fe4b8aafac3d5057e0f6a984d573278d06ce85b81b3131f12fc98441b3836626a44c7918f135957ce04b809b01c240040a041b3a4921a540d9494182e60f5a0d9c41308321aec4a081b2abe305ec8cb95e58ec60f524a0c27b2bca09ecae3894107ca038407184572bdf0adcab34941a31e2502ae3d3812012568a8e2c71b0d9506ce85b95d3162612bc01a86bb036617740dd8635238a14fc28a88992b8d06ce0a881b30a8a40ec3a782cb059255e20d9c1750bb206cca7655d3898652d2ae3c09b1cda06cc07993fd070e574a0dcc3a7006a05440dc85d92b8d57b608580b6abd7) (ReplayFast.packedGroup 6 0xb143a4460f813e11421cdce250d5a38c20a3c1470c1e20cc15b839a9067026475381470c1e285404c8097141620cc4dd93cb12c610a46dc8dc787ba5ada6dcc09701324f2c4b18095003a00ac6dc82cd05820a941ec841f113a06240c28e509b73025404c8db906f60caa6dcc099119a4bbc1728ee09377117450080e501c6038404d8095005a0074015809708ae43fc207889d0822233497782a51376270c92f854b2bf640042d1968f099926ee04d8095014639749a885072e262752419c01d005626041c2841710660a94b3f4833882a2602307c8331422183c7d748338c1e14444b180950132140c6f08a0b059e0b341ee83e106564bbc4c088cd05ca0d8c76e460f856e1b44367877f27d1144604c8097088e4f2a234c09b01321bda1cdc0e501c644ba0a3c60f073611a40b481470d9e375c6dc80e301c21442307cdb90c1e375a31bc0e1013637aa307c0e301c2026c04b86350ebe1b3c288c2b7215511a6288924d07370e6c6dc80e501c219c496488330c6d0e6e6eb8db90736039407180e1012a00b404b85fd249a19c433988330c6e177c2f891a3030e26ec7ab860f1b8e37946f1846903aa43fc44e460f8136183c4208823244a38326dbc1d5046920ce4d585a109f918de016801d099e13ec4d545119bae36e404d8099012e14446ed8e011b9e380c30d86368a2314446dc8dd701c6038441990ab01360f2470648339b72375c1cd88330c6f038c07090ab0136025c1e886cf0ebe18dc4f448338902156c07180e1012e13744158fc721560f448268dd90c3637da288c39b1baa026c6e98481012e37342b0861b012a36dc41985110a1a14b429997151ba120ce2b092ed106537ae04b90009baf36e41cd809b0132025c50a8deb12764f2c4b182b707d226042148e171bfa37d42ad84811ff641326dccdb91bae37ae6f0893a9bcf105c206809e9bc30adc3678ddd8ec20f4a6ebc3e51275372e07180d7056e372620d838b05b136e62818db91416026c04c8dfb1c1a372436f8e129b9336e404d8e0d012e377c3bf81411c1e27a26e2c8c914120b944ad4db98a060e6c5008a0b0d26371437d86e10a06282c6e2877f028227a404a855b09021374412882b0f523f1c6e5904d0a0e36e430d8dc91bee0afc1618def2606381a6dcc095012e37646dc82bf0586375c9818ddc9b97026c04c80971bb6380c30d970c9b8b025404c86d1057e0b0c19588cd1b8a372c36f8dbf9b7e379c1898df89b97372c70483131be1371604d80950132371473e8e008a071a74b57439b9c16025c6f080991bfe038c06b8e1b073638643bf87191c2a28441f68963081a10444c0838b119a0d8c702439b9c363874afc89e9012e378404c8dff0736258c28183ed1c290e6e04a80992e1e1d841cd86cf057e0b0c6f5832b25dd5c3e3b2869d2e1e282a70ec0e301c21d7c3b18e190d9e38743bf97109c3b025c6f080991bfe38542058e1cae230f1c855450381c603844b1850308ad38761f689629c3302646ff809b1c32387436586df0d3a282ab87c0991bfe026c70c86df1c3a0394071970f21ce5c444d557178b46152ab8ac02d003a270c26785072e2748e44f457118b5a13f2b87c0e501c2026c04b90011c37025c6f0809b1c355c364f4970b8baa18da70dc6331c3627a2b84c5a3096a153c3608fff21395c1e019803107555c1615b837b07ca0b4a983c15502ea066a8cfc4bf260e467a827c635209e18bab81c09901364352149c69b0526467ab80c6650f015bfe1c9813f07655bf618f878cadf72ecc24c8ba4adf3048c0b756f78a86454ab7ac82310815bce54d84daa0a701e48299224ade3150408885670b715bbe1bd909c8883442c83e911b247610fc2209606addb2874554530b84064c2ab75ccff029229e2b74d05300f15b9e4118818adcb3d7491256e38a8a454a966c0fd244a14c496656e184164c82b0bc1032c2d5b7e2768602adbb14c495656db848a197434456d9829229fab6bc66d22295b5655381491ac142de1f290b6ada7345c9d18d00ada31bec96e47218e421d229f6c3e527d95b3e13d9008ad9b580c3a356cb8b621d3ab64c71d2c0d5b1e38e8748ad8b16bcb61c2570d1d58d60249634ad831a7437956bf8d3a1c8c37956bd82564de2b5dc6fb29ed5ae6aab8034ad6f0e648ce56b58c6a473c31743958df60e52b59c28525115ac634e84e72d5f1c8c36550b5804242d2b56c72326c95aae25f85f0a6134c2401a56038af2580ab54c66f0f095a9e04482d4ad4b1c8c36656a38baa123ab50c39107653be619d8337065e3be2b4fc67904715a760308101065e035274dce9b205d5a6e121843d0f0611e412a917aad331734b4bc17b0c0d5a5631e92dca94f048c0ff94a6abdb0134af6568f8b9a465a974d1a300ba17c2775c57925d13a9e34e8eea9caf5a3c7538e56ad2704ac0978630ad231c448a1568f83b2395a723c1d903a6391ab46c33d05593b0e048808f1d855a2ea67966300695a263768302ad0f3e14181840f23360a92b42c56309ad5a0e10081070f795a061a78308acff0f84b3ec2b705a5540e31e95030eed59eeb00878493c7278c34356218daa4a42b0cc94f0292236a72bce5703a6392aad5c2650ac65862753c1d71d4d4bbe50088cd050a240a86dc0f903b24c4c86d823ca5d30d543985227847220363f4880ca18b))) (q (ReplayFast.packedGroup 6 0x5cc44789cf0b86492424985eb027a4fb44994889ae0622244dc93e713452226b8181730c3202540168889137a269425a94169113584c4568953129a222420693e712952226972827b02e60fac172809f2b7a0d6439b86e30d221d6435c923107ee12d421181a52c9a22224a6c9532c2622b44c583e9011226dc13d840d013e253415b900d2b7926de4c5808907d20b5c4dac2b71bcd254eb0988ad136a0d8c9348952936b25bc9f3896c92a75c0c07280d708c2108c4a9898b01121a5427394d1295e442c2dd495382e6254c2338227111e025404b8df711171a5444593e70d72264424985c3136705242f549539be22392445c88927ce222a456c8b327ce22c2447d613111e37e4b81817312a625bc456897d12da141c25c949d232222142bd946692a70fa4b0d84192e06268c0b98df91316141c4588889013602540518e78911f584c8d1815d027a11749348df92e0605cc07180d70136025404c838b111e23ec4de8a091192225428380a31ce239ac18683b6911f05cc44788a311620edc494c4b92891223e6fc970306c6223404c809707660edc7bc9207071a09ec211840b1c0e252a446c09b012a23e4472887b0a0e028c73846839c0622b20b9c173247237bc4a9840f02e648e40b180991c2e26cc34188bb07ce264c0448ea71d262784726841d056e223c16c80a306b20c5a341c41b12a505ce4a9841b12a6103c70c814701c2035c4e3841d0d060d6444688b902e622b44548877136a097445f860d045e4dfc2328db90a6236ea446d24d12a6386420789b7083a1a0c1ac89b3111e028c70089e1062d1a0e4e38953081e051c04d80970d0624a44da888d111e220c92d8e1b113d26d604d8097117622a492d8e1b11a124a604b95a512e522364db8683138e38644a9840f028e038c070809b012e3804446925b08ae18cc31c89b5014624a45078fa125ba10a437d92ab289e1d2a494c095013239a4732845f125126d64a69245138924a604a80991caa43cc3a7488d9c3226cc051888c912309ec1ef91a0911b254c20789b7012a026470089e10632248c13d89f08d07051c04a80990d0609ec448888f111a397c43b48918d0609ec4db8953081e025404c8891136a27cc4aa82e5125227c61ef82e0936b254c4db89c7028e1a0c13d8891012a0264509822f12e2183472f489187ce499416d4683936e271c0a38891117222b443b88bf0c1a08bca1786829123254c70c89b7138e103c0a38891136a27c4509d42f0136025c34086830c725c2c92549b5a49a223a448c9b513e6255444880a32b2527c6117896f1bfe51624e3c41512a526de70c8953138e49a44e689b7082a103c6f2814712fe284c4f8860d0136025c31986350c72170433e85e70b0612644fd4a13828e026c04b925b1426386e92386329c33026c04b8e191f7e37be4a989c79bde0a7c4e34e19a49a38624f8c9f1028d254e04d80971f7e254a4e3d2e51bdd254e70d88ed003a00a44e38167027a104c4a94e1b938e04f491c88ed132602241db892304f638561f282b705ad254e7bc8952938f49344e34e0f828e269436a899e93e327d436a89f0938f383c4768e15138e386604d80952e2e264a70bc09b1fb6264a4e3d1a3138d384e31c968e938f26cc70788ed044e271c70b888f1c32384c45d4e19911e05247bc841112a5385e70788ed049a107c0a3924b11762d1479f946513bd385611381471bde27944c993e70d2a26cc9d088bb235e271c709888f049a276492594fe9c27028c0a481e29c1f49344c9808912460f940cf4e0d829237ea446d239111a025c30695a51121382e00e802b082e0e14152967f1bcd11a6234875f2bf1382620e88949c0f12e4a2b4959919237144ac89bc939b051c4e886d51399381604c8ea712f937fe20789470132106c6ff8ea705ca25f2701c88512fa25cc4b7894705ca2562700c0991d4d37fe20a88ac9bfb253417289b892b3026c04a8099012e028c7358e490a0e06944ac4ddb8b46376a4f9c0991d4e27ca6fdd465076d37e625f95fa9bef07e409e841307660e3c1db94651bc937d62088de49be3051c47d86d511ea4f9c4714def828e279436a89de936f051c4de86d5136d37ae273944a9bd3119c470497f828e25ec36a897e9bcb051c4ab86d512b5284e0a38a130daa28126f1c22f1d55376e04d8095096a15226ecc6950d9a038406b8faf25ca1d2415f8601059611ac0ce819b03e609726ebc0e52be5375617294f69ba7052471a4dd1887a442a0a3c14709ce26aa6e7d4fd221536ee04d8099012e3b5c1f68eaa9b73025404c80971c8a0fb472a4297881e0a5a0a3cdb9028e01c46dd893a9b9b026c04c92a89b77103c4b183dd056e106c36782d905ae233434e835904f656f45054db9828e01c407280e3127636e44c083e11b760adc6df8de10da20e1421e90d09b7736e420b89809b73240c04a80991b763734208837b1b72258a6e6c93b028e01c400e802b056e4afc15283e505ad37061f282da9b77117449d814700e2038c06b8dbb071636fe00e802b056e4afcb144dbb92760adc9b18dbb084641426ddc41112c6240c04a809908c240241ac827b065536e6b67832a942b439c37a4a0f92ce0b9450749e192a60b944f041479276512c0a349bb9b7e26ec6dd830d1b8126ee18783111bd1051e0a3893a8c1f038c070860e9067) (q (ReplayFast.packedGroup 6 0x51c29d81b302e6120c2968df924be4924249879711164e02241c5c909060a0c29d8875129e235a43ac01d005a49242648695005200ac1d592928b93120c14180e301c20f942e48695056e50fc22b95668b930a0c29d802d003a1324924453b850600a400e853b2c3621d42e4841302ce4fb243ad2690505172607180e10906115c29d829702e618641f280890b9216b4a6845c981ca038433895f08a7705cc14b82830906186429d8e4d0b924154072861901c219c4b284797a5ae463c4eb45c9890602240b98619052e0a0c29d926906b20dec07080e51c9a586c2e488710ce23da435d827b059206740cd8227027a0edc6f445c982e618641419703052e376c3418e4d005200740b3947f032d14ee07180e108b2022407280d70052007404c8097081e104c20587630ec21ae435d84b902ce14ec16494d10b5a09740cf453ba0aa1d3c33896de8907379c14b91b30e320a5c1418415081a120c1c283e925ca09ec15b817b2ace3d2421186050c72051c04a80991ce61da43bd89072012259a241c297082e051c1c28de707d214ec4688767090514ee14b874f0af6105c946843d0c7211e411382590d0222fa241c41723661bec1f488d1056e559c211877885070074015879709060eb415282830a7625b404485c907ca24422e4c2d7056e244229dc01d00561e5c24183ad054a0a5c1f4838505b60224b3f891689070a0c241896d082a238a241c2830f2e0a5c00e802b0112120c15288e107d20e1416d448385060f9c20a889512210a0e0a3829705061e5c0b988750a76120c2e488b9114622b4a8b8877117e21c612691aa8b9314ec241808910ea05cc14b82830b92380447c88e71a8a23942d194d08b930a141d887592a761aca29dc01d00561e5c43a82a502e60a5c141809b013222c44718ea7050a268c48b83b1076e482c1f282b707220e4c0248edb1dbe3bbc19b850b0f1d120e00e802b0f2e21d41528173052e0a0c04d8099012e02247ed8f990a76228c43b88b31d4e5bfc463850722ba3f1419d85c90906069476483e5114d172604d8095012e0edc72e81d71d61120e0b9879701320a5c1418ea7118e141c349887101161ab414082870a6e40842bd880309fa1e4426985c9090514ee0b9829705061e5c43a8f9901363f6c00e802b054a02545958e0111ca23e443d80a30a0e14ec3568e5c911f0ec41db888d8eb204f43598493236121d643a808907ce103c22e82970f2e038c0708099111a22a4753890d0732107415b888307a60b5c16c845704f60d6438c8315063651ec0518dfc911b21d43cb8283052e05cc70088891266229c92a82e529ee1beca3d891891130f9c44a487587ce225448b47978f2e21d420d88e290eb21d43cb8297082e05cc07080d70136025c20d841f0822380443d88db11f20decb7781a520aa2394478825d0a0e378a43ac297082e0a0c0b9896d1c0a0dec9c385a312de54943a44797852e025404c879706f60cac208827b2012252a3cbc147052e05cc04a809906f60cac82a841104f61d2437d871920122554b4a896685070a5c04a8099111223d4141837b0656104413d900912ad0a0e14b80991d4e23044fc801d0056222415288f5111a25ec43a81730136022c04c8097125e0f9415b82d306b20a0ca1d895685070b9478a8eb91dbe3bd428581a905061e5c230488d9112382c14b4889882a0a5c0b988c9125e103c4ab841b11820f9c1cc841d112606944448e8b13f20f4c172842307e9222607180e108ae467214bc1471112383c44786d5011222341f382971192038c06b8dc8852f22341f38297112b0adc1cc8fa8911b22247078089112a25fc1f489b5003a00ac44648959112051c44786d511ea383c04480e301ae0074015845d112a0a941c582d511930adc49748959112383c0a3888f0daa022444a827b1c2a24ba44ac889201237d2447c88f11f6382444788fb081e256c44483e71c1e02240b9809b012a025c0d28ec91c96377c01c80f71e4e139c763488f9112383c4fd8089111e225445689d1234604f449c83e5056e4ecc16b48ad828e0524a4346a98d521d72447c88913f605cc0a38095012e223c0fc824d13ea545c7cc89d0911f22240a3813d02ba521c4e6488d85b20b5c1bb82a4911305cc07180d70136025404c9703111e584c444852d111a28244648507115a25646e288951cd6107447d894d06263c3c20c838a929b584c4469703111e22240b98a090a0e22b4804895a915b23244e8809b012a00a400e840f082623ec0b388950146374a446c8892c26223c07180d7115a2534206838b02e65c0c296840f08262234283869512a6141c296802d003a1b3437d86e10eb20ec413d86bd2d4e1322446c8a311c20d8c446495381364b9435c82bf09263c7c39d8536929f038c0708099012e1164205838d28724b924a6c1732c2622244568507111e253c4db809f07c6254c1ac894d05ca56f47a586e704f61cd434895290d79253645c85c3297e25324a9c95305ca22c404489b9856e0b624dbc173111e584c44488ad0a0e49a44a780e301ae0e2c4a982e5117222c42e1861d0c72022427386091b7e39324a9c1730a0e026c04c8f4b0e6e3c3a4a7c0e301ae026c454894b129e170c30e8639129a0e2c4a383631e3e0f942738e4d0c112536b8180e501c6027c9468731293522b6b8189a32e06) (ReplayFast.packedGroup 6 0x388c22f935b101239a4714830b1c7e09bcb444e6b9c5a0b1c7648e3d1d2638ec73e87cb1cd6388c10891ed263d3b2673e87cb1d8f07ec10f821b1c3e47b40b54e7d8f363ae473e4e69866a39a275cce731d5704048184e71842608447388e1e9d371f5441684da9d27088c10b8e6b1c4539f64318db49ce70b0c7154e6b858639aa738cfe71c4139ae7358e3f01da38ac6da8e2f08be0ccc07f8b0f1c4a00f474d830b061a38a413786c9060638cc3768f271c6939ae6da80ff1c5e0b0c715873710de202c587879f205e3892161c2c31c5939a639b836a855b01bc0a380f323e60d441a38e291c4e38ac048826502020ab495a4643867e15442ba85690ade1c3c71d8e371c6a040c6a286430b253996b7484da9cbf040c8164e5d81863c9c01e87b29cab04648364e518aa611fc2874e4b858a11e2431c2c71c5920468678170869738fc39c855902120cb44318e1f00c6082c7018e2706961b1c714922d10a61c2c38786df0eea38d471d881123e1380e10580631b761edc7e990051c0536ee006800f20c926b604882652569204616e87050c02387c3158e21135a38ac10291ed0c32024419688111c6e4c940b58e230f9a1f640d881ad07da0744717846d21e526b61968345068e389c7178265204520460848fd48f2b1ce481e47059c7e158c2b2855f1c6638ec71a8e392d82139c64491a30ca2199468f8705135a34aa1cdc6c91c6638f407a80df01b6037406b839b1b6a045c0898dff1c6e388c715873b065e0c341b48811107e254c71c439b84c609ec3648e331c7a03d406f803d20ea3c9c3cd879d0f4638d48038dbb0f2a203c715832f061a477c14583690dba0e6c39d84871c6e14fc2924dbb823a38dc6dd85550ab238cc722c6c91c7d36ee08e8e37007a36ec9008e329b77046471180f500c202443648e3f06763fb44308e1f040636ea70ec11d1c6e15542ab8dbb1c65386e197830d1d3642548104e1990461b2426d8e329c2f04046e44e158aae3d6a377c40700de088c2ba91f301ea1bbc7158115241e36d47128e152226389a70ac3791e991ece71682bf1c491bbe20386290aea088c8f987b31c6a18ac9f88fb10dde3e223d9c4070c5215d411191f31c7203d40318553012603543f48407013219ec3d9823b03a2117490c939123b2007c018869d2b1d383e3e892b11c170b347124e09802a005c8324e05905220ac7b98fc702d6380e00982a89c0320e441a87cf2b3d37fe034811501e537f604883390f6d37de0c58e2c9beb0cc419b8e2b209638a26f8c48b23cd37be08190748327064c7164de99c560b3e1678e2c9bcb042439d85929bc70c341b443cb879638b26efc109067e5a126edce311bb314fca514db9a1d21c260a38e3c8db318ac64442ad818241343fe8817055a1b7436f8e351b723222156c4230e6e051c19890d70e1215642b28e371c761b641328e29069a417c6da8dd305591b6639b833105521ff442e8fa10db1374e7f18dc98f3640c2464cf7f1c5121fe43f88c89b7307ec0688db90af637249018e2303fa080c6e94dc98ade01bc39b833123e638a4132904d1efa1ff47f1830d102e1e6c712870b0dba509c29f8e31228e36d4166c2cd1c5936e639b80d103f60cc471b80111c6601bc2b7848d1b9237647178db923e638a482687fd107e205c82c870b0a5a1b742924dd9841e081c6e9ce3b0c5638826e4c48d0ade1cdc7ac852b0a5a1b742c790d71b8b214c41e4db99c6e0044719856f00de1cdc1988db91c4208141048dbf9c3e36ee3008e3a9b7303443158e3b041a080c70f8e23026236e490c8e29209a1ff441f88170b26190c3874db981ba051c9fe487f8006003c43f4d458126154c03b4cdb854e387a008ccdb23b60cd439c81090aaa019c00884dd10563ff4428885310721b5c36c912d0e1e164c8b18d450f6d004639c833502121554033801109b620ac7fe885110a620e43db86d90e1e164c6a2c42d0c863e8266dc5551016317e7fe84da961f0afc7164a139426062c7114a1383f607f410182011c4238ec717818d0c0236d47198a131ffa1e7c95d4a138c02404c71488031016284c7138351057e0b0c1f48e251c561144131830d07d64082509c601202638a4719818d1b6a17f404b806b142638fc1aa90e90efe425c22d845d08de1014715876506d61ccc8984a13ab564dec004913c90c70d042ac86011c7638e43ba820f0e1e48744238862941f06347164a09901227ee22f8201244d27e61c3874f022e0b6a4faccdb0c1a33224f9d3bd19c527c65ff842917d52786ac68c5e93a35634451c9d10852559445149d197f218345fe49cf99a2337c3068cea939b2d2459c860d1649271e07f8232937b333c537814917090f56ab983d4936f05e40cd49b5830218124d1c3ed05e1238e081909111c525fe23e91dc92b713948e2495983fe05c24a9c5550cf6164a4a7c65f2229253602f84ce926703dc921491980aa059a473c05d02cd238e2978b0e91930cfc03b48c1820622fe84885929173406c2c748b38a82509a458c7112ca922b65ab8adf050a310a451c42917d1222e3388dd701e521de09b81c690eb1ab46804797ab6a172638b87488a7754741e24483a386131a14bc033099905cea998172850708bc7d14147828e0a5ca998147052e0a0c0b9c6950e324a546ec86ca828f0a0c9348283052e))))) (q (q (q (ReplayFast.packedGroup 6 0x3df4802830d101638a4437834d1c5d1bbe71e814700d2019471b811700ee06342b480f31cfa0d640c98e2306a60d3c1aa8e271c5238bc22f82cd1c4a1ffc7bd8800831b019471b81171c7a051c0c98e2300d201dc0c68e3f0ada03cc1a9834f06aa389c7148e2f209a4014405935b1c1506361668e2510c6383a032c3fb0dde0cc473e81931c4607fc0328e330aaa3f0a032ceef1c02064c71181ff0662019471e873b1cfa38540c68e3a9c03064c71181ff0662019473e8e3d019638046f24eef8326388c33d8e389bff15cc1a48dfe9dc339f48494e099bca38f266dce1f0416336a702c6970d7d1bae07f86ea9bef387c0a38e7d1c56268c71b807700e21f444348e33018a03040618df71c7641840368e271c12381426e4df79c3e051c73e8e2b134638dc03b80710fa221a471980c509b620a44168f730f4a4c7c00280788fa336d407f8e231bee387c73e8e2b068a389c1a38e2f01821f4276fc20324413b5e0c58e230cee3ae622f823a941f04745074e45a5c2389a4d6d6a30c0d238e3769680800f05d400396569023117484b47d39cfa26b21fdc8631c4d0b3e01f89a311c6163c71a852d156505be2038e28800f05d470f82cf0242001c2a885750ade15a471d8e351c6e083404989a31fa5001e0ba8e1f059e01dc0038e3702de36d40c983fb1c4607fc15a88111c4d05be0b78eb91c5505be0038e37004a00a403b8ed7023a283c8238704800f0b3c4d18edf1c7606346da8eb902de38ac3e98f731c8a3f1c3d080071c4d3ae60b78f730f423ae276fc9a30bb205d470f82cf024208342ab8fd3011e36ec7108e27026e0df275cce7d2061391603b8ed7068a3ae47224007800e41d20b7c1751c3e04840b74ed782ea387c0908ed7068a0d1c1a18e271c5e38a487d91269daf05d470f82cf02420094014807701e637fc07a81191b6a388c0ff816b1fa63dcc00187a120e93b261618e269beb15d42b78e3b0c3638d2375cdf71c451b167fe922486fb1b1c3b242cf859e0df471f86c51c3e04cc09a83368d8b033c090816b0d8a38cc0698e9a8d8b0b3c3648e3f06fb0df4167446f880e38821fdc0250052045c831437d866a39ca19bc6c50ec90c762088f8308150b3e713833d066e38bc71483fb1c4e0cc4715807700520cb4167833d1c5e009407983371c520cfc71f802f06123e14375837d2ada1142167ce27066e38a41988e2b067a38bc19f8e3f065a00bc03b82cf063a116c22b8309074a11bc3759584863b0cfc71f85731c6a15dc71984810af238ec19b8e29067a38bc069812107d6101c710929725da1f6a167c33f1c7e15cc71a85771c6612042bc8e3b004a37d471b83371c520cc4715833d1c5e034c06780cd01920cb4090802f0ee61ca41818309063a0fac2038e251c42098430d92970fb61f843c88855007a19346da8679059d37d619f8e3f00ee15b46fa4a13819e083c50983c91c5d205e1018e148c870cfc15487fd107e205c3214eb98ab2158c2af8e371c6638d404d88689ce30af47124e6b8b1a14b47ac8e698c321922707ce2704c238cc95787fd105a4dea507c349201d209e07f90748fd70cecacc46ef941e387a0c6c5750326388c03480770c0238e470f818d1c4e1b2471f8e3d028e1fac3778e37022e59aa377c5590ddd1fae03b832d066a209a377c1ff00c6268c33d87351c02164a0c6ce3d0fd6063471b85750326388c03b81470dde0cb419888279bfe38aa377c6011c3e07fc3e88e2f134643f47ea8e290dde38823f5c1931c46180470f81ff01a620423e8c7d12d1906360c98e230aea180470f81ff00d201dc08b818d1c7e38f40a380f302e20d3c3e990f91c5106360c98e231c3e07fc7074077831a38dc4d180770aae38ec3f58eb91b691fae71c818d1c6e01dc2ab8e3b044638bc1108e1f042e388c10e91ed134619ec73887ea80ef063471b89a31cd2389c0fd80771c4639ac4138e2f043e086c1118e1f23da38ec33c8e391fa605ac19f87d51092215430a8fb5243939c622f8de8904f39a4713818d1c6e268c73581fb067a209a735c18d1c6e268c7348e27011e032471082190436387c7018e2e80ef063471b89a31cd2389c0fd8193042208546da8e211c5e023c19e80769347040c0838e6a859f064c711418d831a38ac4d182cf1b6906367348e27134636d41668e2504c20d64169833103f6063470f87d10551268e7348e27134603fc71182151c5e39c43e98fc72d193b1e3a285bc9347268c7348e2703f63b247198fc3067a38bc7638fcf20613b267648e350126268c7348e271d7238ec818879b0f3e1f2c90f8ec71c5d3b26273848d1cd2389c75c80ef01da3b24718803f20ea1e6c7f1904d1c523b5c64492230baa070c76ed22f06113b5e34e86ed0d993b2629f942723463a4e34e848293473a4c71f80c51d7238ec2b08e331346372275cce691c4e07ec11082231c3e4b847174e93818a034c7348e2703f6159471d822119b5268e3e59007018a39a471381fb1d2638bc4d18e3b04424b8470f4e93842a087c10d8e231c3e47b40b649a3818a034c7348e2703f603bc31c855d1c6a123466d82191c42488c94d86dd1c5209944d14e699ce639a473ec105020239ae71181931b6939a673e81fb01da38b416382bf1b6a38f471280611d723a4c3d18e3b101e3b247178333244238d47358e1f0426) (q (ReplayFast.packedGroup 6 0x1946da8061001203d41558fea855b01946da803f05590aae001800f05563894156879b1fc60aa45878e26855b002407a806520ea36d2155ce2f00ca36d400680111c3e082c00480f502d63f3c817419384ce37c2008c3c903263f8c004801101ea01946da82ad059a389c1c18379209a0e6c71483a107960cfc71f8f870eca0aac2ff8e3287970b3471381931fc60ab48268e29001200441c1839b0792046471180f500ca36d403091130552389400782c910c24dac0fe846e8793002470e801087370b3471381931fc64134714884b0012004408c8e23023a38dc07a80651b6a483c7129113268e3874067833f1c5e38fcac1877f0ee638ec1a5c6790c9d0b361e582ad80223b2403b81931096002400881191c46047471b80f501ba01946da82ad1c66180471c819f1c76080c90e877307d20b2422c807b1c4a38bc2159112855b064c41180090022047471b855509b5064e3cd806a802301946da8e2b1c2e064c71986011c7638e40328db51c563b843f38839002238dc2ab86751c11004642581931c66180471d8e391c560044713833100ca36d400480f500c2046c71182030cee3b7c11d8e351c5a117422f8e2f079255043b9864f0c96159430c8e3f0e4632220c9ce2b0022389c198806b0f36208c7f182a9002e1362035c0651b6a002407a9030802338ac00480f501ba036406b80651b6a001c03b817b002238cc2ff86011c7209c471d86c909d238fc01a8e3d0aca0cd401b8e170e6e217c38782cd0ee61dd49018e2f215a067a008c00901ea01946da8dc9001201944118e2d03160afc08f92251c4a38d426d935f0ac638c471f8dd907361bb47144009832639f40048e3300d6004415685750c8638ea156c34b1c5e004403580091c6601bc0328db500ee135c70f8205041a388471d809721d20ab471f44d789ae38dc03580091c66064c0328db50c0238e471d86751dc220e4704434b802200242a88e3280231c14714809909ae38dc03580091c6601bc0c980111c4e0cc40328db51cfa018403b87d10f6e024c71a856f06951f463828e290132135c71b80091c6601bc0c980770fa20d2e8f980f31c5e0d3c1a547d1a00a01946da8061032639f403580111c4e0cc40048e330ade38d404987b50fb215d471d9221100e135c71b85771c7e1ce41b5845d0e0a38a403b87d31c5e1f443b9918d07d6101c1548e21002637d40d847d18326004471383311cfa01946da806100d60024719856f1c6a024c3de885509ae38dc2ba87d11c751f4e0c980111c4e0cc473e80651b6a018403580091c6615bc71a80930f7a21542ba8e3b09ae38dc2bb8e3f0eea1f4690e8e388e0b01ac0c980110fa6389a26bc06b001238cc03781930022389c1988e7d00ee15a426b8e3d028e03cc1a78e2921fa135c0048e3300de15a403b8e3d028e03cc1aa87048e1307fc71147059c5e1546105820f1b7d135e00880091c66064c71f84d71c5e01ac713833100ca36d473e8e031c3e180471d820f10fd135e0048e330ad201ac0328db500ee0ab61568e3c80d701dc0048e3300de135c2a881930022389c1988e7d00ca36d40358cdb1c5e47cc38244d789ae38ec0c980111c4e0cc473e80651b6a01ac66d8e2f001238cc0378db889af064c0088e27066239f40328db500d6336c71780091c6601bc03b85570aca157471b8e3f1c6a0d547f9406b81a2002471980651b6a064c73e86011c7238ec2ab85651c6e38fc38490271dc238bc3f38ed71c59002603580d1001101ae0328db5032639f40088e270662135a004c7f900d61f442ad80091c691f460c980111c4e0cc473e8fc280131f4471b80771fe6064c0088e27066201946da8e7d2d0a38fc1a78e29209a1ff47f1882d0f36136400491448ff3134c0c980111c4e0cc40328db51cfa387c3ff8e3f1c7a051c26b85611c761fe4717930521d11fe6b4687f91fc63dcc3cd9127000a45123ffc1930022389c1988e7d0ac63f0a3e8c1930022389c19880651b6a39f42aa84d680230ad40368077002238dc7f98e350ffe1f4471947ff802238dc03680770ad21ffa3e8c0111c6e01b403b87d11c7615ac3ffc70901e51f460088e3700da38f42ad81931cfa01946da8077028e03cc2b68e3f066a1e4c321c6431c59004603680771c7a051c0798e3d002213ac719401180ca36d40c98e7d002238fc2b98e351ff21bbe41687a520611bae1978de28c87284c1068e1e8327064c71543fb8a7e16e20c9c1931c790b3633a88be84cb0d2484f419380ca36d40c9806b00da01bc6fb8e271c6638b41648e2504c200f483a879b10463f8c15480d309b5064e0c98e3f028e01946da8077059a389c132904701e638a43e88dd320990b360c98e3f028e01946da8077208a13ac71982cd1c6e159c71a848123ba20b43d282bd1c4a00f403c42cd934639c40328db5007a15448ff4265867e051c0328db500ee03c42a882cd09ae38cc43485750ade38dc71d8e350e6a35143218209041e09947108e2f1c52101c90782611c490b360328db50dd637da0c9c14700ca36d403b8a0f069238dc07989a30aa215dc2b985791c6638d471d8ff9012620ac7fe8fc71e4e00f471282bd1c4e487c82688c91c5d063619a87b680cb37a41668e3d0dde38fc0a3806900ca38dc08b8077031a15a40798e2507f638f439b832d1cfa064c71182610552) (ReplayFast.packedGroup 6 0x1e22712c6652901388eaf28f4e8aa3108c2a84e218cca17548cc4e1f808a127c8ac80a69c3b52643584e1b8d221d4493986f29c330a9c3af92c69c2f0e3c7ca49fba0f21bda19bc2b7066e09c41d5486f93f621ba70ad50b1a09383e2aa913e9c1707fc11a4e09ac025aa48bd4e038cbe380639687809bef12d4360455f838e073410e862e8023157c0084df5813a0c3c1704de986a243c26b7c02f006652ec6b784cc9bc7017486c4ddf821a02e26edd56f0edd374e08992849b7f1844420884510461f9c26e80d1018a08d26dcc5610cee1374b7a86109b6b428c3c24d798d5a01e496884a29a8b159c2914cdb8a5e19f264bd63b2006209a587d0c11f9642ba3e0c1250f81284e2ae91fa940f085412e80dd08a127ae06b80e104b90abe1578fa893bb04bca0249d99c964eb24e3c2551f59268e1f282b30872559a464c6590d1a15a430448bf87ca05ec15b87d31e920f5cab386070ec210ec27494ed2b1e096403e819c8a770f9c0b185f30ec617442e9853a90ff1ae48818699282d218eab996990b9a0df47d4482b89be173425d84ef2ae64c1c7d482710069202e09581c8900f04ac10881c89003015405a47ff8bba176c14a47f9aaf61d923e9c2b71f52559c0bd95c50ec61d8430286072b0615d411184e901e6563c1a3807d08b20b423e8c6a5054d1af68c286bc8f67160c39e47938e261e0a390d6911d4e3d6495c470986e61c82382d60d1626461475794b48dd705dc1d093cc8c9f1c448b7464b8e2e437a321c5cd23465a642f8816102aa13a4ab99342873714a41cd8c392a02342a2a8c2dd07e114a6294839b20f914a63b389eb1afe31044f6817b056e3d241f291970c0e3ea41ec865909d255cc03e8459033a485c16844d78d3e549a22cc05b00a2066a1efc39907be3ea21cdc767073635fc26b845889b33ca478c83ed1d9d135e3b389ed188227ac15b96631a2a139c2d694cf0d9e5094afb803488b31d9c62083e50ece310415b84590d9e37843af869d1dd6180a22cc76709ce34521e4c39902f60f7c7d4919d0d9243a4304439b87921c641cd83cd08b2342a238c32b08224fd42a544598e320e6c39183c9079a35e44ec961f0e5a1cbc37d84590cde03cc2388cd30ea21b8c2068c9705ca105c59344719af230e439f835906c62c9c15b9613010e35dc16a827b24b911be2a7854b090e14aa22cc78507921c641cd83cd1872139c30483d10c06139c90443cd8df648dc88d43cba216113c32d8a0687930f2438c839a87931c8c36a83c91a1630e46f58d7687931b541e583c90cc21e14227821f2ca230321e5d2c113b90f26396872f0daa051c07983cb0cb60f221e5c147181a139c7a294c287931e142118755285a0f247a28d0f18f23434b09923115f90f266c480f2873724d46bd433f8cde5572198c5670a82149a167c09b0ae2484203bc0771cea39841868e6e859b0e84ae542c38de614aa156c7c3029d0aae17f8eaf22050a9e28e86f684cf151c2a68261822202ca0c9c557041e21820c6c355242905be2a1852881b304140c6407780ee3c4c1888eec80ef0c4c1878ee680d7086cae4406586921d141c54037820e443a008c47f23f1002628b9142800f004471382c30022389c0328db500d6001c069800901ea38ac08f832f006e38a47198e5d1c6a450495c8dda802338b400380111c3e01946da800901ea01dc712902f0f361f2c067817080ef001c19882c91c5501ae0038009023238ac19a8e3f0662389c069806b1c321e6a01bc007066a38fc19886c91c4d001e00380371c4e03440088e1f001203d403282a71b6900de06880111c3e002407a80651b6a2c3c71292b7205d001e0088e1f006e1c2401b806b0f46203c3cd8823200e004470f820d1c76081471082ab02de389c16682ad1c560024003920300ee0f341338e3301b238940c982611c51064e00480f523be1bac36e87330e72478471f40d98012036406b80070326428471842678022387c1068e3b0bf60df203bc009006e01ac3cd90070022387c1028e21055605bc71382cd055a38ac07a80dd00ca36d40038077059e38a413387b2859f486412791d884cf098c70d4037855605bc71382cd055a38ac00480f500ca36d40308feb006e00fc01e82671c610b360038091011e38a4710826184de486420f91d682df05bc7128261222201aa0b7c2ab0022387c00480f500ca36d4030816f08ba01ac3cd87a1059a1fa471181ff138e218404781e0859b11c4716416f859a38ac15580111c3e002406e80651b6a01dc19f839b040a08340ff8e211c76388c901806b0f361e947f1883f059e38cc6ef8e3f0efe115c826816e859f00240088e1f03fe388c901820d1c76081471080d901ae01946da80070bf60f2471882cf0e7638f21e4c05f090a3e721cdc2cd1c56004470f806525f236d219fc0111c3e002407a80651b6a031c15342cd8022387c00480f500ca36d408c8e2303fe0a9a156c0111c3e002408c8e2303fe03d40328db500c24bda155c0111c3e002407a80651b6a38bc1058e451ce6002407a80651b6a01840088e1f1c5e082c15587b7200a1f3c1568e270552004c89342ad8022387c717820b00ca36d4030800901ea0aac430879b055a38c41668037007a099e71282670012036406b80651b6a001c01a8e6d090a38d43c98e32859b004470f8e2f0416))) (q (ReplayFast.packedGroup 6 0xbac2ea822d0c62199c31c8fbf082e104420f90d1083649142ea95f911b228941178fa10cfe108c3068b4b16e62da4b4c815502c244642468e73006a0e4e138905085d7175411686310cce198c31c8411083e4344afc8fa108aa10a496e80eb0df60dbc1758ca30dfa1b546509551193d0bae2ea95f9082e104420f90d1045a18c48c780eb0cc61154333863925ba1bec1b78fa1085a10a43b38fbf0a020c2c93389cf190e123466f86010c723e8421185d50c32470409e83b32d421d641c683930eca06c43ef880505d61b9c5f68da187b609c48554bed97da1a948554c87885217543038da11d22438c2f8961b2d32124c643886517dd273e214822d0baa107c2088417139e181c7428e9182f62742742d1c12d3204f49cc8a3a9b4310a463b96992b15273e2148fbf0baa104424684e718ee42b4ac5422d8822107c2ea81a1226a424431c91cf1b4208b44e78ee9231e181c8e08cdf89ce568a5b9d063144a4f1430691c116d1273e20b8411083e44d484891cf1b4208b43b385d50c0e47043b784e72ac508b620f84112122473c868841b045a2dcc65391c121bd08b6208841f2122199c0e381210c56473c31c91350342105c868841b227e2e1c8b390110672260c66f8a71238233444e78e4b1ce23a1433e8e91040208b47e9513f9b42104420f90d12122473c31c841b227e2f2c51c93c50c1a47045da50618d5a418289fc411083e4344804827b03424044211916705ba0e3c848866710ee473c89a85d50c0e470489f90f3222144fe20f93b121e2077c233809d06b20caa6d0c41f082242448e781a1082e434420d913f157a36845ef8ceb045e47047388d74a27f104420f9091239e18e40d0841708360c2c8e0913ea28332947b193c514b544fe89f8ca51ec6296c5b89495192544fe89e8ee988523ba4add513d937a3de45c25131957a2f7c65893f71ae944be8c6832aa25b175430251278ec21b32848c5d5083e10448485115a012320a889d419172d44462148a50a21f565461b50fd8ec2577a84ad09519d236ccaca8cae86df0dbc3a450fb845e5652545cd431516510469d50f9978628c41178b7ea1e70df41ed50f19ac608bc54b50df94ba3254a208cb0a1b3194484950d78ca2500a7e9c5531fa543462ea8665219f42449ab50c58baa42b67e790aa86f30de4195433d867a0ce477a437986da0de444550ab8baa57e4851d1a3213f4b2c81550959b3a4e3455c50938baa45fc848d1350c0941960e99594a0c72db45be924517954186922905f9ad6518c55849f193e2314a82cc7132e01413621490109dbb1d8c76e504ba74e2ab281ec137039940ae0aa8161006936de0fe8db69dc3046c770502383fa57724e3c3e9138d408601f8c96a03707fc8154953820e254a809c0912d393f8e7f18faea01f156c96c4e518a5e394272ec11d1cb940162d78d889ba701a46e945298ce614a26ffc09b1bfd019608e80649dd71dfc7754e9f8d3a5a92136c26d1d3d3f761a38fdc9ff7074cb1f4ff980da5902121c3e30485201e0f288069feb173497441cf8432073a7f6c1112dc53fae03496149fd30e94ac24fe3a586544a7edc43f29d50ffe33583fe9f9f0e8c8ca4fcba6024c827e3c4ed21753ef6950930d26213eb608693349f3b016c7ce4db781f236da7c2c34524253bb618790c49daf104c20f95b087f7159c1fd4de981f63ef266dc21b23e52f661a786ed22c92f5e07d8ff501492f56107877524c12f360b2815726812f1625a8546975f12147f44ba1a52a37a47d74b818eda1d443aa86af287a0eca4e4c60d13912d6e0b191a29393170c96b8cdb0c3923de4e48bd511ee3e12566c67d1f661872519c13d235927265668bd713922f14519940b175d2b364e48bc50e662f5c7768ba10b061b545e68ed7159a2f645c094e116b62e4e37d949a946727245e28bd9170217347cc8a33045e2e4c5d085830d0218e48cb8b5a9f2b19949ac942723052e4e8718b9297b33e545ec8b9316b610f4711c3e302f6388a7cac7731f0923e61c496ca91ef23e447b960e9f131c649b246698cd24452776cbd50daa3bb45c9482d905a590a7c2cb5b17ae51144e48bc5172618345d78f7d8b9a3dee0bd8f4e9eb705847abc4bb0be93c9e34a92bf0d960d4c78d4f25892654524e4c9c917ad3b1e25485f09cfb069430f49c9939239f47638bd5139218e422a86d5179a2d6cb68949a9e3715e43984ed797aa1b5476b4f1589ce5002789c2b727593c3e27393b89ddf4f8c85e4eeda7ce2f325b7d1c91bb2460a4e4d46917022724344822708c62f642118b5b085206f45b74ee78af61a2a4e4c8f711f227242208b80939327243c24ee18ada06324e4c9c90d113b5eb098bcc9d8f3b1c5c94e31a34617347184ec78b5a3b1c3434ec98112139ca6894af0ada1b2a763cec70b5a2e4a763c7470df62f5c31c865b25ba2f62437c10510dd3a06b68874a9cfb196c5ec4e7593c616e43434e738ec60e841d181c72bd10a5e14b82a49ce305240ee4e6f9e363a041878f249cbb15b47634e4b99a205245384e4581460c6a71fc723228538f634e86a1061138ee09983aa9c730cac20896809c6f1a5c8e581b29c6b5b343a74e338b9e468c32891251bb218140c1868c9c6352cc3444e2f871e0ed2716cef507da3bea715c2bd0e91056e0ad91ac9c53160c3a14e278846) (q (ReplayFast.packedGroup 6 0x2e1e11395948323095c20b84112db6196c036865902f6051c0c880f296e7465c554c17b1e912a8e7bc8fa3178125f644f83e51109259e7d18d588037107c20d84110036220c4b188db028e11544b3876d25021d54b0c83b280370f9400d48978062008c0b340e996e24b9c658402599262dc4a238a5a8037039c20f841b0822105cb6d817b112e03a400d8885074a59644bd8659044e03cc15991712acd006e00d802500d22dca4bdc17b03322c540278166912f095c3478117162922168ce8fa906a2115c44b907c81d305ec7fa928122324b2c87e8a6a81cf221407380e9071a4a4a074c0e7234604f41d980e892df0e6c3b6488581ce446434880e9082e104424991a306161a7434a888512de051c4bd929112f925be96591a31fea17344b74885827a22147bc8c6e910b04f44428f7918d5221609e86af0daa4e2a074c41b082e039c5c29281170e03a44428b8294d75a64aea9292910b106c20b80e711c2237488c91a31fea1734442896fa68204a430292e30cba1964361836e910b238446e8ff50b9a2d34ac784852d310db697286950962555c7ce40e988aa1b545ba961b16fd039e20b80e901ce32d4a658bf881d3105c208841b083e03ac07380e90d12089c1b68a5f18c229845ba436d8822039c344920513c61a1c2cd965102f6062c0ba8e4d20da51d42eb836c88b31c9c8a1436d86da0a3443943d59582537a074ca6507aa319a073c65b0c7203ac20f8411082e25bc20b80eb083e106c07480e714ca33141ead3f716f5039e074841b0c72107c20b80e70b86333c5bc8a63034a1884280916705ba4b7437d86df2131039e0748639083e105c0738e7d14c5039e0748a6b082e104432e865b00da05ec073863907aa107c20b8e7d14bd0f5607586590cba18e42d0806f0b42107c20b8e7d14de22141ea92dd1e8a0bd492040e994d6105c208865d0cb601b40bd80e70cb218e4075830b128e319c63285c318c216847a28c6300de3d4463680e905ea108c22c4a6b81d618e420f841714d628f45fd8ead17f129ae208841717c125ce55487e692df29c46398cd91d5a3342073c65b01d6107c20d8411082e1a3c113896f082e039c34782270cb603ac20f841b061625cc7b18a6f170a335c6678a61834a39c24b9c4170822106c20f863917c225cc5518fa092e72fe49fb8b4c81cf0f94073496f94e231cc5c38cd91c963e8a22cc6f70dea1d841a9905087ab299453591f514c1039e20b84110cba196c036817b0d1e095c32c863901d6039c22b915501e60b3caf0854b013225cc4b8896f0dee170c7a8897c81cf1974347865b0cb2095c073817b0336105c208806d032103a67b18fa118e501be7ac848f0c0d01b60bd806d00de03a430384570ec641420c8c1910c0e57941a89360832313a40bd8411082e064422c804d05760f647ee912e8323038cab983d481cf105c208819101ce107c20d8ca71fba115c8c683511f520e9448c93550655329e0c8817b083e106caf095672ada3fe40b3891926aa00747c2832a994705246494ca1969628ec0a48be4992b2d84643ca51029230da634caa314752fb620884170daa584c4f84b7382ce066a14cc08f0c36157497f428d851a0a6401a4367820a0d9c406823a95531f3c7f34aa3a22228f21eacfe507a92a5e07184568f3314c42a9879894cf501c3474a5d8b9a18124e7c785112f446c770923a86f3089caec42eb8b864eea075c41101d6107c86c422d8ca244b2075c4170822107c86885d5083608b4318863905d603ac89890d106f22f2c51c8b87176a08bca6c437986f22aa465393f71ac50de61bc944119a2325487893c51ef2443c68f87df827a4fb21bcca5d14e22a5c306926720121dc43a9827b0bce4b9483040eb882e104420d841f045a3efc2ea863105d6199c33190d1234605540b080eb0be204f47368897245e3dc41bc8b871ef231ca1bcc41b083e10441bc8a391ef229721bcc41b16c210441bc955307650de611781e3013a0de2175c5d5045a3efc208841b05d61f7c44b8b5f1c2e2fc244bc5d50be2121c86247df8baa18c420b841f08360c2c3ef913d1ec51f7e20d84170822107c8688639112e1f7c54a9587139e1df23efc4170822106c20f85d521a218e418586190fbe225c5338bf11ef6320a533c4290efa273c5278f7b2749273e37d822f0d0211942bd83590e721d3484a48979ac22f2465293f7154d1f7e8a0913d1dd210a43be877b0ea61d541f8833b0fbe35845e493bb154d1f7e047867f278a4cb41158231112e2a5406a85e90fba3fea175c5d5045a18c433386630c72105c20f95f908361d9c17587df139e4b7437d8aa324c619f453396490af61d1c6668b8314da05242f68e2f092609ec35686c119c12a8e2ea822d0c6218e420b841105d6273c7d095631ef627424e7c2eb0baa08b431886391f7e105c20895f9139e250c7d0842317c247042f89699090e017430095731b41299e208841725ba1bec4a1876724c659241b78c6e939f2a8c4e74a2582764d024e7c2eb0baa08b43188fbf082e104420f90d1083603ac8e085f1090e01747bc85d50c62198c7df95f916ea42ac87185250d4a56dc5a64805a81a468a3efc41708360bac5be841118d20e3c20f8a670fbe4ec466347df98d2470409e8f7916f90bae2ea822d0c6218e420b8411083e434420d82eb20c6) (ReplayFast.packedGroup 6 0x1c8c3108ce70a0e330c8718cc0804b0e4c208886317e203ac208839310c6191400d8ca5004a039c20d830b10f632741178cb10c7a07740d1895d0b9a0edc1d9875b071a3b1465580e9050e10ac34081e301fa1e64838487b8726104443180250b9a3f3c322801b194a08bc07383b7076609ec1c692930d3a3e4c21181e308ce1e0c04e83591c71218e0738f78804b039c00d8393083e03ac32284111ef23294117846310c6009410381dc90c7258c4af90df117e557a012c22f0822257420f841b0616119c231833308463ebc3c28783195e18e437d872306ca32b4b0980250d0232ac0f180450f323f12073c01b0726107c07586450836104409e814910c64cac073889f1109218e8d18d608c8b104420d841f0726191451b886314b60e3c3ef83b290c7107c1c98a7e8c8b107c527839390c60e4c3228f788727218c322801b08220e4c4aa961f10f617341d98be9071a468c2f8929300ba31ec27395f71e4121ee431841100360e4c20f8a570c8a21ec6474883896a440a43dc3b7288e521c13d84930d82327a1c9c41110c619141c9906f0c1a2f940bd841107261914431801b20de568c7a48f4e8727104420b839310f522062e691a32d3240ac24285f090f7251c4a185cd234617c463084a920563f3c5f043938b9a104420f8393110622048d185f114a612a48158fcf14750e4e11788630726236443d4393845e0e4c46cc35908cd0e4e965822f07263e4a43dc411013202540a3894b0656586c13d8e1d12ad0e4e21185cd0be2468c322839303c602740aa841b0822390c7ce902b245e0caa431c645003603ac20d8411082e218c43d8b6d16c62dac43c8b690b9a468c2f8822f08c6236c46c842307262d2a43dc41b01d6006c431887b11d22edc5d585c3034a187c31c8b5729962e3a474c01b083621ec478961f0b9a468c0aa85f102c223a45358b5691d323c446ed61f268121ee075841b10f623745c685cd0be2468c47688e9095240ac7e78b5491bb03ac20d887b0c8a49645d4487b90c6106c20b86451f4608bc43d887916f121ee32288631f4608bc43d439382c21734b4c8a6b090a1d841c9902a90f717342f891a302c2105c20d88e111ba21ec3038485205609c45a69573299921ee0bd8b4c90f3183491e48638036106c20f8a2f10f621e4431860d144e28ac8d19119095240ac2e68fcf1445218e20f841b1446107c20d83e510f221ec4eb8a2b0b9a468c0b096990be2121443149d7883e106c0758a2d0c8a48f2484c5011c7d235e10a96a88c8b27b446b8411083e03ac4eb801b08364cac48493810c8a298c1f28ecb034a2e324ebc1cd0272275a531c9090836107c51349ed8fbe235e995801b01d6106c20f89090c8a2d5c5a98b5511ae288c30685c3034a493c5b0961316b24f647f18b5c93af40f40e593e5043a557410d90f292fb55cc01a86a525252426484813d083e105c4be8149147a4fb452f497d827a468c20b841f121203ac3228bf914c633140d2901112f70f9421195ee9213191409e801b01d624248d1897b029225f49f68c2c92fb22140d293ed185525ee20f813d1212468c4bd93ed148525ee00d841f027a24244bd93ed148d25ee484897b01d6107c09e93ed148925ee484813d083e584ca8b890da7da2922484c41f121a24240a4897b231e2a024bdc909029224344bd87708aa31c8c3c185512d8125ee09e91a3028e3f8c20f841b274e584c9a54909827a468c20f8a7501d604f48d18cfd0c8a24244bd490d921a25ee09e91a3083e006cb754967844e0f940cc490d827a468c075841f0c8a183453a8cfd12130694442cf912012459c1ac827b05ba5084195464788461e4a322c13d2346104420d864516ca104420d841f0fbe3282322c6450822107c0a4841b194204f49f68a528c8b107c208841b194204f49f68c7686f315cc291436f88c60de492241919fda38e2073cb711946296a00dc01b01ce03ac20f841b0822105c0c8836f027a468c650436f81ce0dbc344822708c603ac208801b082e106c20f80e703222f9c4838bf317e20dbc44286470c8a1a24113846708222fcc215841b16962fc420f8a3b121624240f183b708aa2fb46f44885a5ba1a2411386fb08ce11541ac87370e922fba1b7c0e70836006c2088417083e03acb0f819117e2241c5f986390cba19647d092dd0df610445f9890d08aa0dbc5f68bee8323241c0c88429110a18e44b39245149e30fc0d2904c92cf3e845af49078cb61e1491d82151b6906460c8813d234632520c8cf7916c101b632e89b48037006cb4c9119090a468c0aa92cb25023fd42e684112db6105c7e7803501c6115c15b95da803705ec00d865b2a0d006eb6d801b01ce107c20d8411082e01b40c89595044e25ea44fc1a51aae05245df4885970e1a220c8c907027a107c0c893ed1501064620b84112db601b4483813d083603ac20f81cb02f6006c4b381a507ca06640cd8227113e2214b2c81911d9d259e6ac81491781241e20b84112db62dcc32d806d083e106c4bd8c63082e1044b6d8b730cb601b431c841b01d6107c00d8227120e25f44b38f791d5a2f02483cb730836107c075801b0cb6318c113838d15460ecc51c489f913e275c4f68a61120d318e20b84112db62dcc32d806d083e106c631897b87ca25ea633ce89113925ee4bd8029074a2212631c01b01ce)))) (q (q (ReplayFast.packedGroup 6 0x1192790c5031e4233f46818d010a0e3f1437d8d051a02341c36a8cfd1a06141c3c0907d29d216d467f85831e6d389e71383f29ec7069c0d48fde9e43140c7b18f851e4234446948d2f07df1a4c28385c30932179c9488f4722ba1da41f74f218a063d8c7c284991e42344cb108d0e9e43140c7b18f8509323c8446185071f663f12790c49925223c846954fb38e6a14da7c2cd211a1a170c7a38f51034a18e453d8dd305ca107c5804f7bac3e1e0470187850df60d5491b92989ec731fc63e8c8119061b54a774f358df63c7a799d07d1a153cbe31c8e1c9e434a1c93a4f1fa0fa568a281c5031eb238fa247c48f0c4e4412779d33f20fa33c2778d61f0d2e147437b82ff1de2176c26191029de3147434b86f708024b1a057c0af0a9502ee05d8e6700ae3812774d1a70c5d3b7e38c97009d97341ca9a8d24954b587c2ed8aa500693ab6513828514f53a6e22381bc9d232d1457f4e898eca3a16b0f90789ce7587c32a925b139e392a737d6d91a0d393e391916e9c9719543c046a38d46596a71cc7132365387639187809c2f0fa423c4e0985ba0c5a6f4c413083e2baa6e9c7850f02108c37d83f10eb21b8a6e2cc0b037a31da6dac4ad0be1368620381ca9ae704748224ce188fa127a66fc7630c0d08f62c28fde846f08f4060823699b3155426e4ccd8c32148a662c6190359329e8e381f89947080c11a4c6f8972440a47fc5cf1e85231e3b284092cf1219e1a68edc906731d42c18c808df3527c9e446c7aaae17bc7ce42c7889e5aa2138ce092c021e0a03bc53110cd01a603486c9106501a6034807d056201dc04a8035056a020c16386c704e213ac0ba80f30df2231c47f85bd048a066247fc547003657b2474c5472275231e04a88fe8df301dc034807d0562025401a8083056a1b1c16381750df20b3c47f81988df301f41588077012a01a401a85d902ea1812170c1a522cd01de15882b5058a020c03e82c70d8e1b24160806909d6231c01a80f300ee0b8463788e923e10b8603493c880ef1b2403b914300363e0a03bc0690d8e0b1c03e82c10d920b1446382b1006a17643fc827128ae0cac37c80771186329c17091130daa328c58242e18656333459e8ef31cde0b841868cc4999b0cac6668b00994f0b041389457058e1b2436386f900fa0b1415888c700ee230c1958ca71b522cfc666ce6f05c21cdc662c6df1e3d329e160827128ae0b1c36486c70df201f416282b1118e01a403b88c3065600d42ec87f922262c1c651c2851de5230ea188da5282636ba03bc6f9065601a401a812100ee3cbc73f8f1926a63ccc7788f35118611fc94e48c78132026c4634c9f812e4ed24a1c943160d32562b796a284e30b1c27782c500a60b04034848518da1b242e68c7302aa09c401a8e6d01320254463c1471b9a0cac03b9353118d31ce8d18c6c98df006c7a64c6da5ca1332635c78108b5318e04680931c9d189e3138571091d2fb674d816a92ab19e44aa4457881e115a387ca631b8a156419a87390e1d2f8630392e30ec62dca5dbcf410bed2e1e24c853c96e7539c98444d580ce158c26a4b6b8bca36e25b1d02b0be9128e2f2804909452b060e8937895471d942edc5dd0bb529ae7a785d727dd176e2ed8034944b1d7c5124a638ab21ce42c94473823211cc1c54a578d1e085c34346bfa6aa239c35f49ed84ae047a352cbdd288235ca17bc6a505ee1bca4ebd2fb0815257e2b9962492bb02649b74957811e42124aac553020e3b7c84d48778436101443b4947804e460a4a1c60d15fd23fe034804f2d7123a60e0866722fd194e02984ce84a70684129818f00d2062432980e3069a0d5447f89430ebe23a24a1c1a104a6194c1a683550de523fe35185210df123a63b086a5128d194e08982150ca611b412e46538226085403486531ba603cc04d95f90ebe1bda329c51f0ca5094e0898069034223a447f8253013606344a186310ebe1bca4a1c1a111d201a408982530136148431389430ec21a9403481a1031207cc4a3c13b00fa00d23cac5590f29250e0d08069022623a412988ff01360634379425391fe085431986350ebe1be41aa818d0efe375c12990fe91ff039428f86330c6a43a43af86f891d3044c03480991ba6147c319863521d21d7c37846538ca618ca46dc03b104d2366048832f0f6d22fe08e85bc913f403c8249224910b169c43dc74f0a96043c431c54b266e151a3ccc5ad235638d434346458ae64a9231dc6550f09188631c8f50850f0e9483441919ea2141ca7940eb9f661cf2012c37b053645b4012874881cf02740f04025883e0a6c9d5874f1582064200dc393003603ac20d84170c8a00945e48b85177e08bc07386390c7618fc31e8bdf0f0a4a543c084230df61c8c47b846508362f6c2088b71034a105c5c2822f120223f4185836506be584c3da8bd10f523e8c7e2850722be010405440e788360e4c20880250c8a03ac07341a3843a072a073cb71177e069448188ff16be3e6c3218bb2804b006c1c980eb0c8a105c18580251ec6335c1c781a501ce333c1f984231f3618e4aac878519d503a62e181a51f3617a433b8fa281cf105c1c9830b004a3d8c32280eb19ae069400d8cdd01ce33ac20b830b1ec6459c16e950323261bec36f96c119cd039e20b8393061600947b1864501d6335c0d2838f07e6108c3c287830c72) (q (ReplayFast.packedGroup 6 0xbae63c841914a60bac20a8b6488e3105c075c0e701d633f463b8d0100362bec93c8b8b083a29d41fac1a5252a3ebc31c84231f5503ae073847101d6211c1fa8589166a344a2c4c6b51a3a29fc0748e6f0eba2e5a1fac589196e342c1fa8a768b13170c2f48589092e297a2c4c67d1a3a29fc0748e6f0b122e5a33ec5c30cfa4a5431c93c52a2e162451345e98bd229ea423c01b01d610744238d0d1a262e3457e8bbb1a15211e0d380e7083a11c400d80eb108e4e044a1927910f34e8c68b484790f2211a461c5fb2cf121e620e8879172e49e458348798b864b5c24988792a2e3a4243cc41d171e52f45664847933e3f8a3aec5c3083a1ad438c8a728d6b170c306867d892e29e22c4c41d0b12297c2f4c1a5297a3e6a2c4c5c3083a16242bd849714f252f433e45898e322c847d7455190c602cc0118f6e8a931a744a4450b8d5a179a24bd4bd1cf911c60d380e718fa320c2388c6081d7069c07580e688e331e407595a318f611c4a8b8b6488e3107452983f5845e52f433f40eb8b4e446a073c0e701d634146808d07082a2e2c36a84172d662bea075c0e701d60fd46418d25082a11c488943f585d20fd436a8c15091f10f494683e31bc2180478943f5882a2e441c793b1083229ea174cc7d0daa3202075c0e701d60ba41fa8415172e11c620b8b07050a10647378e2e87eb069c07380eb05d210541fa8d110b8630549468639083239f453e43f587ea2e3420b96b315f90fd62e183f5087a4a349b286390df6187439e873f0a0215ec1ac841707c611e42a3854b00b240da1fac41715ae2d3c14286b52cc2179471742e99902320c5f1843d22160b9ead193d881d7039c6868c7d1a4a348c2e1899d133603ac69082e70ea2304494693650cb618e437d8d171f36187439e873f0dc6183443c85890a16142419782e925ae01247b142e7891e1bec17340ebad5a3042073c1a701d633f46828cb518ee340468386d501ce340c948849300360fd457d40e79a02341c36a8c0b08e22beca6e8f3b0df615ec24b827b01ce0a145c540e787320f7420e91a114ea04f46f181a501ce153a24bcf390d620b7434886f288e3106c5c5838f0aa103ae0d38497108e03ac6868d111a2632dc68786d51e3e4a445c6849308362bf41fac36305ca3cec18b915d0af60274280854881d7211c24b85c319ee03ac4618cef0d260fd46978c17056e11c4583836305ca56f4371827b0d5a0a1437d85eb172e449c09e83dd078911c62e1841b222640243568cbd0bd50fd634986d5182a0adc238911307320f7420d83d3160a108c17283f5034a107482544718b860e3ca8b875d126a346a075c1a7092e211c67b80eb1a5e34ac92e827b198211c49488af916062e5c2f485e5076517a62e18c750bd132f620f8e6e9607170c53943c980362c1a075c847092e33dc0758cbf197a2fd41e48b7528d6006c57843c9ac3e25b49ec956320fa0f2432d89e281d703ac3b68771126a4faa075c847034e125c67b80eb1e3e2c0c79093d920fa4e02790c5c327b2183483e841d1b8e29e4226844f1cfa18e499d4b039e3e1beca6e873d0af62c0c47b929129ca3f1278fcf1f1de7461c3b64b038df61cf42bd839927aa2c0c8b992909607106c58140eb98264a4407586fb1e3e3bcc5a74f1fa7ae17949ec4ef38b8610743c08a3f0c7239f2075d291092603aa67bcc1118ff0adc63f9127299931fe15b872f13122e441c79009276209ec53d83e505a60b5c20f81150715262615b8d210732106c1ee8b0107a60b947758dd2908f125c0d38c7d1902320c63f86d52c42124c07586fb131103ae0758fc4892f211c24b8d111a261c8c36a8cf727b60e6a67bd33f1e6533d660a86d5182d33be65f86d5198132ceab193d898eb29cc5cb82851cde107c5834af98b860e3c5cb8a738f02107431c8e7d14fd11c637d94dd0e7a1cfc583857b06b2107c2388a7f013a106c0d29175172d272616e96be9317187431c878093133c7c9ec4847892e3432351c2b71d3d125e71f85010b863cbc30e448fa67e1cf468b857b22350d2e1a6963d091e40d20d4d1010d4658aa0d3c1a7035233b467785c319e631d494a8faf0c72108c2818cf50d2639f4539834b0eaa48c400d8af886971d741c7841d171106a60d381a91a1a33f4689952d2a66342c3068dda835306a40d3834b092e211c4c3c9911fc5211e42383ef12ab26ac7f14847a52a18e469589c92a66346224ec57b0a6d125e0d481a7252a5a447d78ea70c72140421182dd0c3a1d6c1f84465ac3e1c4c3a3962d1d161e0487587928697069c68085c306963484a5e8f5086971c4c4cf962d0e8e587c3c190eb0f010b9e99f907d1a2d06a60d38c7d190631e463b8499035231fc28392d71e6a3f120d4cc7918ee1c4c78f92d6834f140c7908cef19f231d467b8cf519da33cc0d38cb30352069420c8a7283533e6c31c928d1811069e36a834b034e06a437d86df1de61d541fb41a9834e3e6c31c834b130e1b5492e827b1316543ca7b873d27ba2be416e82e712aa0d64195809d0836077c5c48a732a2e3dec67841a786961424b10849d092e1b544c48987034e06a423286fb20fa502ca8444658daa53dc39e93dd05d20b9c0848fde8697170cb10849d092e1b544c489870ee63f148ae915b0c3a1bfc38082e9034e06a41f68f6300320d9442387430696) (ReplayFast.packedGroup 6 0x1b543588b4e85070df41418e9b18290df64238b810506039c1be86d51d36305a1bec9430742111c2e6905106fa5a624a1cb4f0b9a250a65dd6c301e52e061418e9b1821211e2078283850632ec0738cc119de2d6c5ba86b18b9a2e02141c0e7050626ac3218c16850739dc42386b501ce1ac41418891934a039c3218c148507173436a8b810eda1d4435784932362472409e8163171e2d941418b8c8d634ea42e6876d17021d4451f8a270d62058c4484e779822267c32180e6939f273c3c04e018b9e470483586552821378e06e8f5e997319b40794ca7994e32e4298852f1ced32e679585351cf1329e73d8f310a663cb252fc6610f09261e3368e00929356a4b548fb092872e0460b4879889a5842423cf9901cd18a63148b968c17087c30546b5a502039a314c285160d0baeae08f9702ba09342fc868f0d1201642a28629194d039e073840d05d509c6b6b82708b530e0c6f142eb8b52261c17545e9821e02e22d4c6b5108e32e466085a916ea17a4a208a5e908f1ad417580e70b52211c43c93811292104c53f94910822250a363d61f0d8d2edeb0f8bb692bb587c4ae4c9fac3e327a5f0d61f17c12a8eb0f8aa28bb7587c2ed4a25ac3e28924e7d61f139d2dceb0f8b7296c7587c5b14a6bac3e29aa37cd61f0df12206b0f888092fb587c4be4eafac3e3e72146d61f05190db6b0f836c8f33587c3cc43d5ac3e0f525e6d61f17993a46b0f8ee099b7587c66d4e35ac3e38d273ed61f20b527eeb0f89fa9057587c415453bac3e14ea321d61f0c850aaeb0f82aa8d7b587c35e47ffac3e1ffa167d61f059d35beb0f8d6e93bb587c4ee4e75ac3e4a62737d61f2a451f4eb0f87d2916b587c45a47f9ac3e1fe2325d61f0c9509c6b0f82709cdb587c7f94df1ac3e37c2713d61f2c95283eb0f8a0e831b587c0c64e15ac3e4612445d61f111537b6b0f93c89bc7587c82e4dc7ac3e5a6a6e2d61f2cf53626b0f8dec9a53587cb294d19ac3e5a2a688d61f2d91343eb0f96009a17587cb034d03ac3e3fc2680d61f2c051c16b0f87048373587c0dc4cfdac3e4ff267bd61f1cd933ceb0f95b6997b587cab54cb3ac3e55ea2cbd61f0b2d31feb0f957298ef587ca044c75ac3e54721d3d61f074d3186b0f94549777587c7574b8bac3e4a1259ad61f208d2c86b0f9212960b587c8f94b03ac3e485a57cd61f22a92b36b0f917894ef587c8a54a73ac3e43a24ced61f21d50dd6b0f83749337587c7b64295ac3e0a52079d61f01e52626b0f8f44806b587c01a494bac3e3d024a4c60d13323f8a423c0e705d61ad420992950c7220cc9e29539147d20cea9c8c0e8897587c22546b5aa660baa225c65b221641f4225917b0b663622175c2eb01ce0fac60584471b8916a620780e685d716a417586b5197e32cc66046b58bd216a407386b51a5e347453f822f262e1d762088b068d6b17a42d480e70d6a29f468d9441081e2e5235ac2eb0b521ad407342eb997634942f48a7b0b52345ca208b91045e348c98b82ea8d6b1b549ec8f1f270255d42238dc68b53587c32d907d0b5225b44e745a9ac3e16a4073910b08961124211865b20fa1ad44d58597280e1a2a35ad61f0df6039ca1686b50eba26944e7475d8daa53742088ad68d6b587c4cf89ce8bd3104c07345a9a0fa196c88d856d1ce91626b0f953e834f195483595490c65039e0738edf034d125eb0f8785089e16a2220d11f0c65069e0d380e70882162424b85e90cca105c35a45e99a5e330473986650bd2347235acb070baa38843178d2b0a020b948ae45e98f021e1437d84230bd22e5c20d8b072c0a08bc20e8a7e8bd342e480882dd0342386431985e91a5519f60d09356892f039c33281a7092e039c2c484410cfa1d542ea8e2126ae18bc69481a10a023f1437d8e268cfb125c0738d051ce6499c68d44978882069c07384970cca4f6486893570f0a0684211841d20224e022f4c5011f89162622080e70bd2341468386d51ce616243b845e98882125c2f48d2f1c2a4fac6ed45e981ce17a467c8ecb1a3a219428090ec8bd34f642c4ce252ae9125e73980e68883039c22082e7182111c6b0f8e032cf511062208d01034e039c6088e2118fd11066918d01034e039c67984711976110468b8879014218e49468c108883587c4cf844088e333cc2388b91071e43b42ea866526ae06841fb8c1105ba46d4b5f942688e3348c2388d1710f2160c9bf841d14f511c632a8e1d0f02262460842eb88362c020d3c0e71dbe069a174c499230e4cfa0d3c0e7034e106486842e78cca4a320d3cc7d1902320c1748c77034e3c7c5b241a798c231f46408c8301ce069c5f182e72c3e252c32a8e4b0f0a106c1aa8423089e2bacb028597044e55da0d3cc8305d2039c0d3841b15d5069e640836329ba1d0c37d88331c9631ea075d61f2c1e3ebc070908681cf587c0d380e701d611c41758c771322340457d96d704e216ac1c4874d0df61c4c6ea8d0285d7587c23880eb034e039c17585890bd2250c24b96d70d6a18349d28d131356069413885ab07121d34389867d1a551ad6b0f85e92dae342c4cc8a7904e206942d583890e9a1c4c68c867da46a10541c793808bd3587c92f8440892f568c64142eb81d6039c175871926ca3032175c0e701d611c41758589082a170c2f48497143249e451345e9a69648f22c4c41901d5))) (q (ReplayFast.packedGroup 6 0x304c56b8bf5049a48ec60c86fd2942538431c857b2ac13e7e0288c149f3b01445a7902b05833cfc13d82c09f034b948154e43a216196c94f8d0e92db1064815860380a22d3c972827b275e28fa19bc1491f3e4eea160d03728ad0206815961320564b9414f860320564b94924805f028e3f8c0d980512aea02042648f81234e135cb3182c1066d180e81592e5053e051c8158fe325ca180c13d8f9c8c0740ac934902b25ca09ec924805f028e3f8c0d98e43207a180c04084c905834b94b3182bf0581180e4b693af27010b0658992e52492017c34a81471bda175c44b848509ae598c30182bd058219740cf8d110e9d40f68159249206f124c6ed4e43a056051c7f18e4303661082721c05118161034815838525ca0a7c13d8051206e390cae350378726103481592e52492124c0a38fe30366014414f91b30df640d681a90369c874b94924805f2086390c264503791ee4e745255035a06a40dc55f939d142d40de17285e70eae1b8a81acca10bd940ae141839300a240ac207836ea05740ac0288c18a05701448c78c1100a22d3c6058c132a1a2b5a7fcc8dd0d990b3616683da94ef29dc23c4e679cce03ca7f2d62f21aa1ca42914b63889a45f20abc4b916c501f68db86c102ae01f22e9c5f10d8217442e98fd280a33f940284ff38bb618ba7f8cba311ee141c5de4fe58d2a0adcb31956d028e3f769728fd396260a8401a4e33929638ca7e7c0dd01e216ea32bc6570d1501f6af581470d721d7c03e4dc1811237027e2c6972ad93ece1818343273d3ec60a38bbb1c2a1ae27d5c4b929393e9638a92a482ef05dc22283d89f3b463c79f8bb48b6316c4279819f0336378c8364f9787c63e3621d817707b13e1624286b89ef7535c0134b63abd6051c35c875f0d362d8a7b6c0351c2a3d8e25786b88b3316ac2cc80f294bf113c52f4e679cfa22d2175c41305d52b2e5658a3089ff399caf684fe9ebf46248f14f4d8df61e0a7a2ce7d01e616ac3a74cbd895232f2740c68108ce15ec1ac8e809e830e141fa4f37ac7a1bd279ac5cf2d693cce38887469e6306947a344bb897613fc02785f49e5f16742d880f29e5711340794f21a84a237278fc443088a03ca78dc3d307ae110c88644ad898217cc2f884ad213d13062e8894b213e13042fc4bcd8ebe2f342f94e33a13e17ca70bc75f0bf61b2a6f0d043021e144a040c1471bc1014602880809bc3169c566d4031c6a250a45ac5b30e9d17de3af85ff0d9d01f675785f680a30adc0a3817b07ca533445a956700a23e94893807d0e321c7416b955500b606523e9cacd235501461f08385137259fc02882b7028e0e943e982430106237421c966f01e52cee2e78b3a8fa70f9415b814720a237841ec91270aee05dc38e80f31cfa020c4dc433f895200d2040c33f01020a0c1f082b7028e268ca6688b52ace1d84893936300fa10ec70b84eb12d603ca19fc14701020a0c16ac3e50fa502066e3875f056e139c9b19501028e3c6cafb8e330e5e0cfc73780f30102509427d811d05a9142e3b787530a163cfa73bc579069203ca5f0ce7705ad138e0a3898901e6138c7c7418d84ae06320bfc17f17c1273e32d89ce9e37139c0a382b72a36371ca8094cf0d3a57dc9f480351e3602041a484fb05ab017c16a4f1187c225061c18478874b0e944a04ee1856e371c3b094cc85730ae43674e9f8e5e1cb40794b3b87fa4292219c43307c22cea73cc3e5056e571273bce332a360adc040808718fe0f4c1eb844d221938ce272872d27f5385e0a382b713721b341b883830e4a385c21d80f29c2f051c16c83d9070605dc0794e0186c6407a6e3c2b7123d348615b869d123d343674f8cf59e9a5afa1abc2b506ad33be4ee876498fb175c7374be386b21d0a5c0c58321792d9634e929295d7104c52946a9a346446409e86a894a70dbc60b4a278e2246ca4cfc6391c611aa60ee835d03c10fd612c8e1686df0dbc6088be3082a2d3c20b83f486df1aa414183f318322f8c51f8bf506de3e4c607496da65e29d24a1c5a70d1d1aa61418c1918222f8c7cc8847083a2d3c1268f11071e302c3b38c0d0b8611543549008908f55d48c74833a37e38ca35ac2e529f119a6608866919ea1152334c283183118a6392872701e50fce5fa958b18310e261d08221043a0c741ed41a98e2606a43c9437dad7646ca1bac71304e20e247c6428381ce1034141434b8b9e53ea141c0e705063e241be837506960fcc5a783f5a4f22b5a1f9c41701cd0df607382831f122f8a1bacc7d133e039c141834b1722105c580841914f60df46868c11251a0f8c334866b06ea371a1bec38f050606944cb837d07e5039e07383f50505039e07386b5050618a41cb88328c53104c74d8a3e81cf0a0c07383f592da3f8a073ce770696039c141801b07ea250c423862920120a141cb8afe8c53211c0e890d10c51250e529894320120a147cc8a1892873e6451343f5803639dc1a580e705060bac700894314a618a4804828507ea2bf2529cb6516562baa4a1ca271432294c75690089123124c998484798f60e5e1cb8f928c530fd45c6437d8c8e34821a5cb5b01cd06a61a581a8850722440738283082a39dc1be8b97081a105c6418629265638ba1bec0e70506105473b86d50eda1d44357837d092610f49b283e30df64f741ac85f10bf211e40c195e486fb) (q (ReplayFast.packedGroup 6 0x2e7c56585390a02141c8928bb890bb0e4c36f86d526ba15ec040805115c2180c6298c2f1842313452484932942028c0a484e724de18e442e800691af24ac36fc6df11ae26ea36fc9bb00a2064caa183930af6274456788f717462f3c51a8bdd217a028c356853928b23fc436f91a916dd27460c9839313760144aa189d0927b351c49e8aac93a315ec5728c4f149a309462a8c5d050a028ca2c85390dbe141c3bb8c3d0c722dba4ddc193072615ec469896d80a2313c0288ae510a229349a78c24927b42f459e44718b3616bc68784710cc258444c4492b8daa014445149258ad615b463548d7a1c60202469c081094f139c0a39515299e129c25b803502ea29aa456c5af09ce442c32d907d204e1822451cc43185e2d64a208a4890db0144428860d188d0a8e04382a309e616ec8d8856b10bb06143044859833e04a40ce48578ebe52ba428c05118661b5461747d39d0e37c2398c56d0e611e3e4a585f31d8e427a3b7c66f0f010ea65e1860d175906fe0e1863483270e4c0c9413b875217640be81bf02751da647c82708e37054467e870f82ea4e52383c8d72b9d1be66b28d9328822aaa1cec761073a0e7c5dd86b88a0b509c6ec84fa889735ac3068d98845317548bf862f226a509c304419384523e640c94229832608a404085ad028e22643e9871b09ca4f0a114c1930102014420986f90452112a0adc3e702b5112e028819308961be43b485051896499c61b45058ed2104c040805113a214147d0444b80a2112c9248493231e376c61b444ba08e01448c7876f0ea6112c62946f98832064a36bc2b51e5d195e111821f0c11112e61491e3186d0a66273906683bf091c32b4193832649a40a38fe303bd08a638c8ba12735077e040844b0b5a077c114819300a20a64533840f18d1112e114805114a2112c0ef8229032601443b3918f081e31a4231877b0cee291a225c1df04520a660288a3c84530a64114436182121c3a14cd667010108a60c9840f0452064c2c280808453112c0ef873300a21b5c1b087690df2118c7c9896d020a08a46258be9188a2b7c492877b0ef246ec38382e50532457237cc8a30cff30dc3068c4a86c31dbc8c78755283e24fc629893d15d22fcc625835b06c20b94918822f0cfe53dc2b28bd48daf014437c846111461b5a37cc051231e1b5e7c88c4a8897077c0c9808100a2112c2c2c3e70f7914163bc84e70c722ada225cc0717fa50a45fc42e380b600d215fc71d0da1077e20a819380a202040ef93e7028e3f8c924849325ca09ec39986a70dae215c42c8831057e23dc5a88a2311aa234c55f8b6101461d9c29e94531c8a516408485070a0a21b419792dd03261de215fc08103be051c38292e504f6492425584bd00a20afc34a90091476176437c42bf8896020439981df0d4e1b5c42892e52492124c0a38fe327ce586c13d808100a20afc82a8359275e2b6c7228c1a857f01449d78adb1836246c61b8c2d057e2fe41718e4528b215f42c2842d2459112e0ef80812492124c0a38fe327ce586c028845d23660e1437d874f20aa15ec206878f2dda112c521478f9f020afc225c60d20690afe56d90bd1835077e0ef80511446020482382bf03be1e3c22547bd8112051c2e684e7260e3d6ca8a94cf067d112e028814716a22afc5a680a30f7a3ebc22584231f262d5a3dec7bd235641148d147bd96ae08bc0f1813d0b9a3c3cb328f4f23823d520efc1df057e01445248a4b142e0a149058891076d077e0a38fe30f1e411c399808100a222b436b8c5318422b84626892d12562ffc42c885d0ece5bfc05187d91376119caca846303be0d6c1b0842d036247443de49bb844e08bc8d58c42915b01443c782bf010222b456a8ae91376119c1ac8dbd15be16b434394c50e9536f674086391e1d26ee113822f23562b7a456cb2b057d1e3e04082bf070a0fa443985cd1eb6429215fc8ad057e126e0288b52857f22b402882bf14850b8e5fc8f9318590afe4568051185e22b4823808100a2412cb7f8adb18362fe4618891d12360a14051936d06360d6c1b0920b05ba0b8c1ac849b092a13fc8f4878f011236f46e182bf1375412e456904701020e14825805115b6306c618945905ca10345f2504b84f64172456c051115a412c511505d87d221ca825c0510102411c456904aa0b70fa41c28872a0972d445ac8abf093242f4824c57b2cc922b6456904700a229045248a4b29e2285a225cfaf252a088c2d6844b2cd922b604093af02920144935860d270a22b4249953ca08f020481ec5a32cc913fe9ae84fe982b17042f94c0b8a0e124ca29407d897e01f2040c0812c260204028841106dd02066058080933f2b5c60a920717e902060408051207a19a45998c1315ae305451f8c09208e303c4cf92811831267e4cf94a0a08f028c2c19161217a14042838493181a46f42e78635027a06840f04f359e6a470281ec147207a3f8c0d9808116664b9413d92490926014456b8a3f18123914a2e90bca08b089c09e81e2a07b0204028836f18222b5c2e6840f29f62d3a81bcae5184a42f4526502b926a550a7cec0512a861dba718c65d1c61399e0a38e669f032b7c85e8c1e98173e64040496d97fe29247c98c428c072b8452490bd184102068159613010201446054081810240ac14f8f8081033e74815808112da180c0288f9f2aea) (ReplayFast.packedGroup 6 0x288c5ab8abf29122d721cbc49114460e5c5ab44918b9a12449eb4495a522310c6108c4f295a30ea1b2c45516c22eb42e6943d27ad0a0656a80811f321db43b884550ea61d5419b95750cfe0ecc1d88047277e2e841608c691236306c48e8c2d185e30ac2c187b325220a047a88f470e861c0437f84950c7e04941b28fde98d318342f2929118852e8627387190da2104c5d04ad581022ffc5a6946b00362b5211ec495047920ce41991188aa3250c2d390d72806095c2a8851298c7168c8c842298ca2103c1144bfd9cfa1d321cec29f07ce02241ce82db08362f5606b80e3071513066fc829309825aaa5ddc4bf2379266e6f0899a975b11549488c529597104c6474ab78d2a4a4a549cf6f004d19be3378cb894c72d4c61796b315b528ee1418d0894133cbc3a749d9820e529a38dc0f70e350e26222838893a3042453149bb81ee3bb2365c02b0d9519b6064866c8b63041c2d8459b820e166a4d4c0ff1c1d24f610d8da0912b169c2a74473868e11ca0b9c1731fc521b61418d268d331a647b14867811e318a426c40310cd1fd613496868f3300f46bc43cb81ca0f2a3cac5631cc91cb619a87948e37011488446df84122132155c09905551b5e1ac8df48d9700846b7469f87c22762336c0c71b7500de10180368bef041450445b18aaa43822cdc2032d3d012e049804a8b0b55f4583453bae063622158c2b105ad142e3fa828a860f106c1834279856209e2270c7610a1632ca1eec48b00ba133a183d2691112105420783dd060e2d6c1b78357811216b4b2f8f8f09c20d5c267925f24fa38d4a014357803a1e62183cb5b07ba166c229836f09ce5994a8a94cf0b463a1c183853b2cca1674273951501120f9c2fb8585136e16c467e8d111cfa0d5a2fbc4e7299e59940af89dd1a320a6436b459b9f5e183c7f143dd87ce225420a83dd0102103c2cd89070cd2139c76496652a2a1a442bd85a109261abc20e893c8b372d6c1ee808105821dc22cac69f29cd0f7644483dc8a1713a43694505a49a175473743dd87ba19a226bc08108a90f7626b839907ba0adc1e995011dd60adc1cc83dd07ae17dca3a44d7883a105420784d70a0a1684b3245058102135c1f385950a0a0224273966524de166c74394af0a16393497146038102507c3b64595920e135a29dc01d005a133a285c57b09da1d0c39e94cf06b21bec43993771be1135e28280810a16139cb3284d72a2a165429f94af25c64fa489a8fbf1ea9135e1f3808909ce599427d857b1f9e1cc43a184d706b2133c14e88728a1702041f3850b0112139cb32857b0e861cf41ac86fb05b23c5436582b50cde4b8c7268c768a17141404083e70112599427a857b0e861cf41ac86fb05b6135c14e84ce89eb139c27d84f5010e16ec396856b1e29141620a840f01120f9c0b1819b0a76372c72642a381021dc20c9c0810ed9056e3c1866d1a1d028603882d6810302040c9815b01421c6c1a986de82b7051c04081930142056c28582a282b702044dd80a183260204050871b0c061b7a050c15b00a21b540408193188626a443688510112129c27396651842545428280a1092618e496b9137187521b64d4815b00a21b5443680809353056c36a80510c1a1c6c617486d8b9a438ca3a8c210c72028238dcf9916b60a8a301c089049a051c27389cf2cca129c937859b14763a1ca5788dd13524b8a2c2c3e72359142e9f396652982139ca6a8fcf0ada0ac4301951482b7064c028815b0e3616141518b5d1f3201446278c3310da142a2c2c41d0b091c6e2c28081028e5304a6a84e72cca0ac415a95150ada180e38d8bba8b0b056c04082a313a2161430149d1828e02041ce82a290af18e4a3a415b8102129c040808913a2056c151824d24763e640c981471476139cb32926f0b363a1c42b94af1e9e23744d4c9a914cf104c0e74a3ba24a1944282956093a3056c151808103260d4e126923b06a6139c793956082b72d6c04086df049a056a4ddc147073b0a7c1ce83e7078a054c38241bb837656924b6c32523a51b7e151926905461b7c040819307ce02240a3926f09ce59942538e870b3622b4a5788dd27d20174342819e8dbf0a8c93486030daa014452482a30c061b540c9808100a259942bd84150dbe520c42846df98864dfc5ff46038326014452680812cca0a8c2bd8415032601444368c4726fe300a29ec493288d0b06623860d18650a8e151966501010a8e15186df25020b021c9c13d23790a8e160808121c6064c1c9805101020b0429e86d52c3615ec301849309ce0a8c27d453d83260144526857b0726064c040805115ca14f461248d380a22d72160c8d30dbe02040a388ad05810cde5ab860d16a50b06160805114460b0419b86d5072601442bd8b59157e3bbc5a842c187261b7c2bd8081058225b45498a83277e139c54695150a0e54a24b6c051010215ec60d853d15b524ae249927085830e4c2bd808100a20b043068a470c1a307c56f853d8146139c792853c85830b0449583378dbe02040a388ad032601445ae819312da0e4c028833704f615eca2b8493206d25b61c981930af625b219bca4d188e30cc306833690bb09640cf46df83261b7c0408353a9aa53041a987308dbf020442e90e310ba0e4c36f86d50af6014488c84930c05235e1f487bc90bb234c1c986df0daa15ec46b885d11ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31d44fc8278851f054c0af82b10d3a1c8c67a8dcd0da6138473785fb0f01086e1588415120d065620a83e705620a7c10d8a53011246b46f1819507ce46b4b32828f0ec61d8414c8d0b29910a3e1f38595078a0a3c14e8c750e4e05d4512428f878a4f1c63a421b88360ac420a953320fa442c83f860f043e301c10d828f073e182c27486c918ea0b4a147c3c5051e0a745128a4a97fb165c2a549f78e263a2c2cc8bfc889f22744ea896313d203a44fb422581e619bc227822493e727cc6d64c31834a4dca611cc311b4927ee37b86f10e564832370c7350dc127e63dc8fc10f05262610a87848e4f072c10d821d0f090c1e20d83068a4300f46f74457856e22c21ebc5ad22350f4e32586f2805b00b404d80d72bf6218c2d184cc873300d429089fa860f26241cc83e7082a0adc1eb830707a6087c34e87650bfe1b4c391872708ad0ad615a891a93d701443b84989856210540c887230d3a103c67a86cc83531c4c0d4878092b738840c847d38e4641f2229c71106ad0eeea0a8f3485630f9c15843b99a5633e42838d12873b028c18b43578d3a532215ac02f209d0ac6934898916b60ad41ab8989056a40f420e840f082a114c15a8989073a02245ad82b103220eec1e1828f0772308c3e992708777105420782b513120224158841d16b6114c1ce819118aa0eec61183c50ec202244ad89f887773a1c1dd815f13d6133a62ad27113110e7620a898901120ad420789e103220ac620d840f073a0a3c1584c138c962ff2571c71d0b3127e616d89b71cf927ae0168c7c9313105415a840f0836302c0c88c16832b39344f58194853f0a7c35d876107891cc6a3789f901710e763888ea72b621d2215acc5501121054207841b073a5b1460983c3033e066c1228e4d13120ad416c8c4527350e7620a8c55073a3164249841b083a103c634827b0e62064462d89e115c6366c6738ab5168608bcb0247318e6231a662a84150836319e6098873023a599262cd27118ab103c9348a52989b1a7422c920d0ded30c665582e5167d2b8e9058c308e630ee414e828f15c518ee92f863a8cff35b433f8c928bc717b42f185e689f31cc427c4c4586920e2a618c19118a1304e044887318260b5a614c6d505d1246e37b891b0de1308e4f58c6698270d141c54c0b9d4e1a743888ee2980f03b406d838a980318346b54bf79a7e183469b4be1841a3b324c4c0f31312139427e460b8ec6088c3054bad89522eb228fc51f22712eb626f84fa97430b9452d4ae3a1ca298a56ccea7284d2b560939076959b15ac2dc4a638d3a292e9e38c7d006900c601884cc933f085c80549399a5e33e42c18d1c9263397c81680f71cf5246e1a78300922303e47eb48bf9db6398c1888ef48f6715a445f476b81fe08ea33fc2e5164519569f58d04845b05ec11645d39cfa1d3a149c4b90ba504468cf8df9097e3c34a0b8057176e0a4c05980df022214ac3c5463b8b422b32220c5f12cd217eca1541a794be18ec32a8e4b088215cc29281a70062071a31dc4470c7518fe2d385132805180e1418b98892b4a3c3b54353856e2f82114d04d20ca3de20c8c353032231141148b5b0c0508a624a8191188a08a452588f7288230c48718c128c0730c430682a2892b12540c88c010452292c622822f0102180c571845518b24c5c0b98c548c07584c24ac191189a12540408c23188a0ba461881630b9a17d42498ef2892b06440408c23188a31341748c310d6223da114c22906a7064449886028453064462280811f32502c6184191832202041a987b3127208a49f3867e8453125411481910102006c3b689390c7e40aa24ac229032219fc04084950eda1154815863f180e2ba4a6a86fb29b918fe3a8907d1ce61bec29486e10a0e244448d449588360d4e11484950322020400d835314c618fc8858423133d298e31f876d20fa40ac27386fb246e3e3a1a9c191049a48ec0408939032208a41a9867e9273115460c45518ca251b48924229832219fc5318081127254cc00d855104521db422a852915d230a45288c0b249124e60c8867f092a020449c8a63849a21c491d81b2927305cc31f491b97ee141c5fd4911a9ba2b62453d6b3142d19fe183867e8f67103c483467f8102064424a867f0f66229c31fc4550eda1d5431f48a78322006c91d89cf0aa2089c48888a7262e24e23d9c081049a48ec5d684550ee22d8461b85e527ad19fe00d8a630eda1d4433f907d1ce61bec29486e10a0e30845a8946b15b119fe22a8bad18a61264614463f94a22d849d88c36892b2d6c040819108aa12449408b60850309ec9444191860e1254140819101021dc49f39574892b0a0404082a3092a0e5a140c19116660644040828086cb124c88c428186ca438c1414191850202040c882a312360c1caba83370eda11543a887550cfe0ec4b09817329aa0b0437d873f0dc61ecc1868ade83230a040408f990c7e058c20d876d0ee21d4c0c8463f81020a047cc8ba10eda1dc43a98ad50c7e04f40c8d1c1235e46c42498c090322291c56f8c390a0e514a31fd3d716ae2d44511863f157d2e86b098280832306446064ad5969a4f5c5fa813d235d246e60d860d183d18fe117948a85030c1c1404397a90630ba140c08105020e5c3b888a3092b55d44959290872f006c56a828101020d947ca8397092a124c8d8813d27ae) (ReplayFast.packedGroup 6 0x3ac5a88c1f1482510477993d71122306a27fc279143a28d451c823f01d61b549728669132206446238a4d2882214427f8ae508222fbc1c78f93076610a409e8c5d2382140a27fcc47149a08bc1858285014613fc72d8e530b9a062c7a74a39847e1b546014a35943a4b9411f82791de619a424c849308aa064451a93d72d624cc461b4a3588aa03ac27a8b60943b287411f8a258322114c604449d8a02127250ed2e5047e287450249a3934658b250ec19108a62872510c453032128761b78a3f08223a9c6858ad6940b03ac17c49a386b23e4217cc19108a62d3a13cc27913460be44d9c6d51849268e07582f925ca261c4c889a30daa4a0462e49a38daa08fc6018a4d04522fbc2088b2b15c9223644683b093231b545ae49878daa2d7436a88510932511c52642f99de6124c88c823f05f208fc0c887d3120d0be607581910eda1f4c9c14279847e09e417c81910d92302246bc71328c10be611f819125ca1b24753969124da3ccc1b782dd05f214041ac857b0a6e1ab418a8ad684f308fc0c880eb11ae104413c845521ca3f8c58c8ba684f308fc0c8841101d6115438890e504f23f8c4d98b6091af08fc0c888d706f649b246bc23f18160642439cb890c1a3df45cd482b81da0d341e947078146141c741449588ca020211fc23f091e4b9411f828307d221cc04483e9130e1c1c6a343bb81020ddeb58828286cf1c643a4423f86ce0ddc1dd83e90f7a08fa1ddc36725ca0eec1bb845510da4b946a58d9920b636ac2c18be307d228146298243105626421ddc367077608fc46b8376847f0144972823f0cd10eee1bb8367092a11541dd8cfb20ba3c3cb32856b24510eee20b849508aa0d9c07583e907764174a9083590bd20adc4d189b395d235e452849a397ba38a45e543bb86ce12541bb92e50cd20adc2198f970776301a4c8d1c9180d125622a838507d221cc51c8c18889703ac5138bdc86ef0d9c97283e9159a0ddc2258051072e12548c7905e892b03ac5e18bcf173e53fc5c882271449112e1bb836725ca125422a844a892b26441bb92e524c62ac424a8d6a93230ddc07592e524c62f4a1bbc367159a0ddc02886d505821b547ce437786ce2a2c510837707d226444398d1e93230d9c5458a2106ee0fa44c889a310e633b24d1c60d10e633c24c8c367151628841bb8a3508ba26cc4c883e906ee21ca4c8d575132205ec4d18243138e03cc7a484eb0c0d26ce306849924ea28743ab89b29443288451a4ad3856e5482545ca3506ce0fa4569837725ca498c545887324c627b46ed8a3a95a754449318285196528d656683e901d62b4ca0c86d510e62ec45d183770932412451a4ad381d62b341b383e915a6498c0759381197231541ac90490e853156075887327012b4e5e582e9976a0ba45d34acd86ce08fe1f4838510e635bc11f436786ce2b4c12c9547159a3152592c3a502cd2b4e51c8366959f014422a4a39870a59fa1b3c0eb1472051c1b38acf07d2405ca34856b190e0b5c16d8e311ae52b3e1b392e50cd20fa412c8a25811246b4512927094730d9c592901728d215ec31c91a3027a4a0488c849327ae105c0759383146a2b3c5698ba7217a28e2567c77b0e86108c1ac83f4946b28d45d190bd159d321e0448d66964b4b9459284551cb2314a592d2e5190e105c72c8a21ad6611549eb8b2502922882643c41701d611546438e5917a5321e72c8455190e2b4a6bcc285014639826b7c08307060b6a6b3c1170b71351e1c183711bce03ca1b3c3670e63289c040445b870a02043a7859f23661c5c0a385b301e6091c22d8a730d11116e1c280810e9e167c8d98717028e16cc079824708f2197497a4367882e0e14339845d23661c4438e871907d2096420683f51e463b6439887b908b621ac78c81fb065e0d9a69bc86b11a1349eb818ef093db1a9c4f645d18ba236d21b6c36d249120ae41596988feb0d343fa4d1981d6429240bc107102d0dd67458374954b050455243cb81e20f2a687c6510d1532e665c8ba299eb33d46ca4d0b81460b749b64cfd95622eec6b54cf5955a51046b34cef89322ed265ccbc705d22ec258cd6b3163132ce59c8b1905d22c92643c76d2d664e0a4f6c499147516be2d7808513d931f6b83925298ef16b49b44c7599ee3fca3efc7df27ad31ae5b182c701e531a634b86f71f4a58ba166c1cf0599319e0b3819e98b312c42f84c5587c2096434786890ad616e408b89c71d460b4235fd5570d7d2b36a349017023a2b32603c5cd02f653b2183c299130e0c1a5fec4ab03712eee0a493d6944b2164473496d8e2658ba21bc4370f25241e22a8c8727ad23769c1876c892b052424a48898666117c1b3474da2da0202364c71128c1183e1068fca8c1758bc8cd830101e24a922cace15154513de2cb8bfd15f21a3a274c71929911386391962e889f377c9ae868e887f180427b43e79e864f9430243c58ada15ac3c343bd9a9236142838da4873f1cac39480f2860f19bc6e242b185ca0a7e91883950dc50a7602b896c853310fcb08411197760442147cd97155e08bc67142798bd24d743a6421b929617ca0cad1030101057e7ed920c81d7103c07541539ac212646a040eb9112107415890d1083a106c10d819502c604f4183844f082a0ac40758195051e0f9c0a983bd24d2319c529415382be054c46e859519de)) (q (ReplayFast.packedGroup 6 0x40c228bc1f50a96026c28b8c1287030e0417c86a708260dba1c0c3810923112c51043818d4e19a41c082f9049a49f222dc1510e1d0e06075849105f2107c17c8f990ee20e04225845b032113d6aa68aa4894f107c17c44918d4e14f2225c41905f111262248be11d29112610282091d490cde0d294b685f303ac22484a7066e1b5424882f9149a112c2088ae488971a9c142844a894f0cdc0c882810d4e129c1f38282894f124419b819105021c443278ea728f20b74229833703220a0434e92db17ea0a042968ad7183228fc5a78c0d1226303c48a8285062a1d9c117863d075e1ddc340842d0e59124622486a706de129c14042f985f22d72224c4f52d661244224860308222eecb5986b115b5180e19b81911c9e285a224c65f0922112419b84f50c06191c0c886b127ae05246508c2b034a27248b3465f866e12444ad82808c8f4f5c77993d9027a179424985f91485180e1e58a4d27621ac461944f588920cdc248819105022d345ae84f51696180c7278abe8c07288c98b94dd045e1bec83e8b5689eb288c7108b550eda06943aa89c907ed124646e86b1120d112600d8281066e06441c084210e261e4cb6b876f089227da1cfd3810ee10cde0758337073e1a9c1dd43e78e2651ea1cfc2810d4e12441cf840d21c60dba1cfc33701021b541f3839f144e13d21f3c33705021a9c1f3853d894e19a21f3c3e7108d13d63528d9e8923103414086a724fe0dba19bc0eb09220cdc22a82810d4e438c30144918d620cda1f3d45b05010cde206841707ce0cdc45396b315be510456d433787ce0cda1c0c4550702237222dd6b12ae90f9e22a809f07ce5acc4e78ae887cf027c4e788dc87035acc5744337866e1dc21bbc82f21350a0635380eb06ee0e0414086d5144a30921c0c2810daa0ddc3988c2486ef039c1bb83e7070209ec944888f130d0f9e1bb845d050228144c8438188ba06441f380e686ef0a041c080e706ee116c13d844b14422fd222dc38106ee0a04073827b0e62112e04093af07620e345b2885086ef0a0436a8377140a2e0a1bbc28101020ddc140845b0daa02042258a2728322f1c8c7860d07d21ef45d8445b8502116c4c843e7a4da1c4434e82bd0d990f2e1c78bee875342d4b3843818702288c14081470daa0ea45388fe314d90ea604080e704f60e7c24a9009081a29621cfca2715750a0614080e68703135c22a86d5147a289c52640e781d64b94073818d173e2a141cf805107024f5a1cfc18d25ca039c6104381827a05248d18d3484f31e7403c423f8a020b7437b418d81d6063413c823f0102124211fc279047e06440c680e725ca3df45c84279831a0e7c1c0827900a2124213cc01b04f2039c9728a4915c2028c621822f2656078a1c0c18d0752039c97288f507022e421d4c0e725ca2d621cfc18d25020e7c8d1813d07660e345b2439fa5ca039c5e981a788aa01445ac418d831a069c040823f0322039c972839f0df2115467e853d0ee21db45dd96d30ea638942738d530c424ffa1cfc081073d06360d38081047e064407392e5031a11543b6875107522eec27a89b31ac90ea63a8823f0322039c9728aab13662ac20c6c081146223d427a8b91221641f445683cb0319069e972823f01ce09e40d383e700a214f427a83a927ae04f40a48d5b045e3e4c211879319ea53fc9f696d2875343e41d4864708c514f607392e500a22a84a058a9087cf069c97280e70a7a0f9c5ac43a9978643e41d494ff179d14f697280e71491069e97280e70a7a014422a865f11262ac432d81a7200a29ea29eca4916b230bc608853d24e1197e3e984f588aa35ac5dd8bd287cf5214617439f87521dc213cc0eb04f10e06b4c85cd27da3d6c26f815512f909e6972823f01ce2dfc1c091a3027a09e21c0c0eb073d06360c68380873f4b9411f80e714d233245bf814904f308fc97280e727ae01445ff4225803610820d3ca5f073e1e043c1865f1e55039e07580e7044a069c13c80510d6201445ce88730ee1089607381a709ea09e402886b125022e9a0d3c0eb034e039c13c80511de61aac11293d7027a05249f68cec844b2e6ca058b9c834f09e407387df09ea069c028822527ae04f40a48d3b1362297c85b8e0310f2020c0794225950e1aac94841a791ca2e9c52f81a71712442c83e865b07960f9c0c69005089a08923efc0e704f213d40288ef30d561f7c9eb81490fa634ea3efc7d3174d1aae5148a8327ae17943b84503850633ea27acacf04f1039e075827900a23bcc249911901ce09e40288a350a05039e07382790a06111c3b98051047e4a24779849309321aac4f68b790fbe23dc3b689b31f5e13d23efc44700a21e4c5d887df1c5254dc5d547df86c61044563450384f2039c1d0805125ca140c51c84551de6124c301876d0ea647247878b65178218e47a888f68a0709e4028850300a211543ef4a39947209e251ac7730fbf3bcc3ef89ec93671d4c33981a70736141ca398f5081cf09e451a89b304f2014411f92e511ee29045288f7d01cd29463b992910eda12644f6875316d228ac9df8f311751290650e85029473014435847df80a21f7a4d9c9b304f228d60288ef327ae124c09e85f9027a0144779845527da27b250ec3651de526ce972827900a2115469086028a0711546778ef289ff0b74aad4279943a13fc4d984ff04f2) (q (ReplayFast.packedGroup 6 0x3c2c3818f010a6223d42c647039e162a4477b81191da6019c08e8f0315461c0c7e888f5954a20e2381ca911dee04647698203023a3c0c2ab80f501be1c0c47a8efd154a20e4427858d0c9a14b430c92a4954b3ff49bd4aa39da63c2c046811d1e06205c54bc7351e112a460468067023a3c0c19a873913a2205c41c8ed315171e7c0898a50927b043c08582d88a4337cc2908eda85c704747818f070aae2a2c49e8f01091a0b8c731810b021e37cc77b8335065e2a0c7858ef51072257c3cf854315210b8e783811d1e06155c17187ab0f621e7c41f8a831dee045452842e39e0e2a2c49e8f01091a035c54b8df3022a044c77b8ed3066a0cbc7858ef512be1bb42968c8926064c4c76d8e8d2d2609a41714aa18f3e43da54bc93d1e02033c08e8f030aae03d487b879b0f4a212c41f8e6a950f075475a493d823a3c0c2ab8a87107220dc3cf88310f5224f477b810f022a398c528d0f71be524f608e8f0306660cd41978efb1e163bd454b8e630a624c0c76d8269127a3bf402f90f71be6044c5508a511da524f699e90c70c32186c0e8893d1d692a8606b8485006a1b0caab4a9782163aac6f94a91ac2e3bf2543c11d1e0603d42c685311cc6043c5438ef6951704747818f070aae29dc731810b021e043477b8a871be63b4c08e8f0301ea018441c88350f3e00dc0019074950704745438f0294ef04747818f070aae03d40468a831d3a018c1068a76950704747818f070aae03d406f80dd01ae2a0c76981131caa37cc77b803920ea1e9441f8a879bca3c22542cdf30072047478185572db92a0e7838203011a0474781855701ea2a0c53bc86125fe20d430c858d0a5a14c453b4a83844e04740308df3010e2656346899494fb3a3453dca6d1e0129de7ac8f0094e307647ec932294db07440ea8eb502564c9a534c93326060c2c1878edb17b23bd208ec11d2ba129662038ef494a34c4c7464a418e32526a51cc17b0d5528d69f381b292fb10a44be4a318322315a514d43703c523be34b88ee944f141ca4b4a258b823cc23a0c4230f0a1e0c31c86fb0d02117c3a04399838a0e6215ac6970a3a175469382b494474edc3714a21949e052461a49c781d623da36fc62b2cb50b7e3d6855d012603e48a480d5046609f416f94db06291a7e5be8bc706c62b222d4c09121e911aeb81843987c216a2041c61b0dbd00ae34f8439087a03ac206841701065c0c015801d054a1064072809b01323cdc873925f01ce258c97790091205020e12c84170d3e10ec21c83e1081a271c235868f1e6e15b40798083189a0b6a235c46b0d3d271e0bd869f0876096421c868f138e39b234fc3e102f6096434f819c940b1394568479793621aea139cf9f01d62e541398c812d9e1e5c69889a5a5ca0a0a139c273082629f23cbc4551a5d09ce3cb8f9f1a5e074413980e7102b09ec3ffcf3d0ed909ce3ff8d23102a1a5c1398f9f1a5e3414a208d1b134a115450248159a5e269404088151a0a510422a8d1b140b273c69848159a5e02043ff8d2303a2044409e93d71a5d1ffe353828303a234bc17c8acf1a611e5e0758b948e4309ec8b6466b888e1e0a29dce0314be21e4079449d874e102a1e1c9a1220645b402f84870ace4a9434b809b19e6026c2b389a10d2e45b488192a5090e017c29d83c3220645b402f8697093914ee3ff87f8893b14ec1d3849c8a770a44551449d84d638ea1e1c9a122060f0c2b3912d2549122e3b28f71026e389a1e1c56722064a9434b8721090647048b6848b0cd614ec2498639027a09ec3a483c3093a1bec1db8ba725ba2e92390c66b0d2e026c3cb8f2e8cd7159c88186672549122e24588150e2615c488187470e924a94335853a89174f7c29294d70ae61e1a137c10d28a10946094848b1d5d05963538a1d028e02040288ea7116209bc0b283810e41059657585cf02ca09424fbc413060926e613d89b893db112c0c849b980a24a2225bc2690b4626e44c884b700ae153a4dcc5a323961a5c7d949b38e2a1d1a4d8c4130b9309a4180920f0b9256b24c8c26901d60a924c3c41308b113fe3ac84ff1c3525f637e94970efa186c8264459a1aa1164906495b8932511a489c285122523be4778314922703ac5af49078bf63dc247fc8932a5e4cf247ac53511cb3d74b2148a781f62362449c5530a5e3fda447c40523d521ce01f90752c2e03fc76a4031803e00c22b0ceff0ac23c1a428d3531415211e1aa87488fbf38cc4a58c588f7b23fc40585f285630e3c15847319626574c7b6470f80ae517a367cb63070a10f49468a770e9d16a634a949b056e1b3c2bb870f1f1a16a2387c2b70d2a3fa4367967d1f0a3f4a32fc6b90d76017c5b946298c961d1a27ccab5029235b2272cb230292287a0b2c1651ead0dc66e384e72bee3c8216ac08901d60adc16a89b915a6197c7cb838507060dc42d4862909ca533c9fd967109f1197e15b8f9726ca10f432f8e9e8df32c241428b9884c3015c13046298d3a18a2358cf591a8a3e3a355cf4f27011a9602d82a48c530adc31486cc8cbf095478846478b6602c428943a3861a0fc20acc17b27da05440ac803513ba137c30342af87460aba28bc6290de50e96b738ce085ab0adc1d2951b051a2b4a036c2b702f6559cae28f490c0a01b432d8a9705a9094665e8d288483090412885168c073e6417c453da072) (ReplayFast.packedGroup 6 0x35c7698133900e1864315933d1e01035e33d937d112607449bc8f0081ab01ec77e803d023a3c0c07a80db022a042c08980d51dee398c7698eff0c023c1474e867b03fe29c4746804f01ae1eac3d687cf108a1fa47f386111c163ad42ef81d122564e3a06bc11d1e06431c89081d103aa0c3c75a8ef50802473a06ac07b1dfa042c7318045023a3c0c29a9643104a20c43d4893c80f70474781807b01a603442aa85531dfe3c043008f091e0a3a7406a83d902663bec242803d023a3c0c06b81150226014c2778ef708f23b4c1d3845f0e760fcc7d78cbe82673c2401e87610ec6047478180f501be036c06e80d71be604cc7698af91642398c77b80390e7641dc588812706160c3c75a816d918e3bd2099cdf3023a3c0c33d81330f361e843e587e902da3f9c9be812115823ad2099d0331be5035608e8f0300f6155477f86011d3a3c142ac8f0b1e1203d40998df301aa05c476987cf0cf61f9c9758051102101ee782807b049e04ce01e8763023a3c0c06b81150226014c77b8ed30cf604cc3038485074e31fc7db87730efe0d84785413382263b4c0858e63022a3bdc029803d0ec6047478180dd01ae0f3c09986011dfe02140c28e8d03b201049668f01090e33dc7f583a704ea1b5c1958fb715fe162450c424f80f600f408e8f0301b637cc06a8ed30cf6093c74e83cf026618040cf8eff00ba4af43f4881b0c22177c16181fd1d6a1014951888e858743040e8825181d6059a127c0d51da605c47b982498f4240ca0b8c0d520363b4a06ac03d01be036c06e8af91cc643dc3cd88230f96035474e8fe71d6a21dc202888f049e1994a0740d5807a1d8408e8f0301be0f3c3008eff04ae09541248cd9244a281caa0909708f63c042019359058501ee01e87610ec6047478180df01ba035c77d807b1cc603547698113164237cc77b833302e2081c1058eb51d3a180477f90f70f36208c66c922508f63c0436f848b0a5a14820b8cdf30072023407a902c81ab3bec11380d51be6045423c8f0501aa37cc08a8ef708be0ccc100807b1cc60474781867b011a24444ba85af12d10356100807b1cc6023401e811d1e0603d403080391e0a19ec413879b0f421f2c43087e9067a36dc9be81711d6a074474e8409226901ee08e8f030216043c0868df31dee3b4c22f820100f63c1201ec11d1e060b8c1bb8e630c4e3bf401e85590aaa154c7858eff1e0217ec2a186e8807b0ddc7318f0501aa37cc0868ed3023a3c0c33d810f1dee00f447188c0807b189c77e83771cc6043476980d51be60b8c08e8f0301ae001401d803d1d1a3b6c3d88eff13523a742fe82508f630ddc731810d1da603546f982e301ea18048458e9c8c4f3c1406a8df306ee398c0868ed3023a3c0c33d810f1dee0b8c47a88730f421e943f4883f13a23c2c54180d10ed6117422f8efb0efe4d24aa043778c4e035c06f82e301ba0ddc7698b211dee03546f9811d1e0643dc49987a506160c4c187883f1db63bd484091651e161bb440b874b8aa63c02313c0d701be0b8c06e83771da62c8477b80d51be60474781852d0a6214d47808efd2ce61b743138f0b0ab20cd439c90f70f36217c38546278a5a0b8c08e8f030a623c0431386e886ef03546f980391e0a0b8c08e8f030cf6209c3ce87a10f4a1ea43f4883f1b6e3ad41bb8efd0e9614b42988a868e97047478180f501b64c4c053858d1d1a154c53d437781aa37cc7828039104e1e9441f879d0f520474781867b05c6036c29a90c711264c4c53e40d59e0a0b8c08e8f0301ea036c08581131cc63b4c33d80d51dfa14d43a581d103b207547468eb514da202c78086190aa60ddc99e474b8216398c08e8f0301aa3bf429a8f0502263b4c33d80f5218e1eb43d887e9107e163406890c08473180474e40d581aa3bfc08a8ef705c6047478184ef0bf63c2488e873b0e9503560858e63011a044c76981151dee3c14171811d1e0603d406b8aa31dfa014c555852d0a623c0424386272ce6588c36f86191d6a07540fe80d5035a048474440d58aaa019c33d87e10fba1f5c41f80d50fc6254c1af823895570474781855502263b4c78282e30b6220e441b8ffd10621ea4859893d8216398c0898ed326263a3407a80db014e24f40e881d50c322a964058eb49547044c769810b1cc6047478185350b6220e47fe96428e971d2c13945219dee3b6c290902526052a4675a8a87acea3c0249ec0f501b64c4c053900f14f923d60858df31dfe03d401f90750f36047478188a79046590a40bc11d1e0603d478490f70e7647da171c2e3080f04747818f070cf23b4c089811905b10b8e78382e31dfe24f473184071da6044c3818a851e011c0e0898df300721c0c08e8f030aae4ab408c8ef7022637cc08e8f030aae037c296853512be3bf477a84870a4a1b7440b8aa11005205e187832f00ce0bb48ef825f1db6389c55088a70412083475a81311d39101e0468067023a3c0c2ab80f50406101c40b87b7154237cc08a8ef711c71cec78444078e060474781855711ea37cc08a8ef706660cbc77d8ef5150620e441b8ffd0f52101c9128f00880f047478180f501ba1bb44af93031db609a48b288e30616101c54380aa92bf14b429a895f090e3bf247ac203023a3c0c2ab80f501be2a8441c884f0b1a14b429885351e023bf473492a48e070474781855701ea)))) (q (q (ReplayFast.packedGroup 6 0x3c1478181331e0e19d42ab843f1da6049c74e81851be6585c81087a503a220fc2018ff6824f080c08385570cea0b8c75a81271fce40743ea81d1107e100c2c642e385c6100c2c6967710710b8e0e881eb05c6398a21fcf0302663c1c2ab8f050cea060c74e843f041a3ad440386190c92063c4278df30f3e585a21fcf0303063a747f38f730f42585c203c18f1be504ce2038ed3031e0f3c24984071da610fc74e8f031be6585c3cd87cb105e04cc127440789260f3c2038e9d087f061421f4407879e101c245c0891be5101e0b48227080b01c40ce4403800214b429a88011cc50fce1278e9c879f04f403b8f0501d64e041d9838d1f5255d2124c1831d3907b62a2853f1cc6045478041db9fce05760f68eb4823b03ac4734077827a177c782807704923a742018df3023a05740ce8a79044e1844420881b0f961e847f390f703b504761e78eff07e612142f7811d1e06100c6f981031e0a092474e867b0cea3b4c78384051d6a3f9c7b987a121ee40bc7318edb012a241c851440580ba025c0f2812b18c2473a1f9c4031be604747818f0504923a742ef8efd2392585c3cd87cb080a19ec1f944059d1e585a201c11d00ee063c027815508063c147818ed30cf63c2420282cb1dee1cec3a78272880b3c2477e89991db61af43568d16880704747818f0500ee0f3c77f818f1da619ec4cc815d02aa17bc2428f0908060b2c68e805105f21d3468b44039fd60b4a124c1851be63c1408e8f03079e3bfc2ef86011e0e19d430881831036092476943cf9e0a047478183cf0b9a134c30343f39da63f9c4038eb4879f0f3c33d83d983063b4a1e7cf05023a3c0c2ef8611030a206c95e8df2874b590c0228535074901de782811d1e06177c0008f09028e057487188011cc63e3c26f909f079e206c3d090f700ee37ca1e7c6110c2619d407389071e0d0d8633d8ed28603489477f411da232047400085ef1f8e0c0427984a91e120d847a98dd90ace16ec1bb83cf268a086430243cf83f637cc36f8eb5042e08847698e9d01fe2b521bbc7330dba051c77f800101e6192c1968f0b0ac65bca1b0c30109e637cc08e80011f8e3bfc02e8f01022a471c731432badea184a180c11d00023f1c2db856d0da1047688c84b300ba17bc25f801b1a3205541698f091cba0472161c185038d093e7f38eb4838f04546f941719faa3a7208ec1471ff10456240855b259e43da089c34f1de9043614e82d682172c0c16c40f58a625b9206ec1471e11036e1a4857320d9035607e88b9014d033e2ac85571e16340478340ab914e2062054c5351c3d01ee7858dff1e0101de2779118807b14c42c640018002398c0858df300c2043c77b807b1e0e01dc7698203023a3c0c33c80cf0aae00f407a80db01563bd4054830b206622243cd87a10f4a3bec3f4883f111e08ec7e88eb506be255a055c0610406155c46c879f206502a60008e63021637cc030810f1dee01ec78380771da6080c08e8f030cf2155c01e87610ec603d406e82750602231c2018eb51df6023c22f8e96800301ec78380771da6047478186790aae03d404680a90b1a20dc41a883b0f521fa406a859b014e00040218039006e3b6c6f982cb1dee0d6c05540d581aa3a3403b8ed3019e036c0e881d5154902a608e8f030a6a02a477e40d5823a3c0c03d8f0700ee3b4c33c855701ea01040ec82e31dfa02a4a8c80a68153033c08e8f0301be14b429892a51e0101de03d8f07007a037c06d80dd15f204647318ef7021a3a3408a87db00ee0c2c18780d51dea3ad410482750602075c09290a680ef04543d580db01ba037c57c8e63022637cc01c80cf023a3c0c07a912100ee02a477e8f010a5a4a9208ac0db01ba037c57c8a8b1cc50436067807b1e0e201c75a8209007a043413580db01ba037c57c8e63011a044c6f9803902323bdc08e8f0300f63c1c2ab90f712621e741998335065e1ea477d8f0b1dea213420183010dda0c2c03b8f00821b036c06e80df15f2398c04681131be600e408c8ef7023a3c0c03d8f070aae03d476d90f712620c4c3ce8335065e1ea47858ef500ee02a44af8f00819f01ec01e87630c3218c406781d1023a3c0c03d8f070aae00f406d813710ee071c77d8409041e3bd408a8e630216043c0868df31dee3b4c809867908be1fa43b54115807a033c0e888771df604dc06d81c708123bd403d8f07041e0474781855701ea05c477b81151be601845508dfc82e300f406781d1026e036c0e384091dea024443b8efb067a01ec783820f023a3c0c07a81711be6044c769867905863ae20b8c11d1e0601ec78385570072397a067c0cf00f6101a067c1711da6044c1278e6300f63c1c19580cf14ee2a1477f87031e010cae08e8f0300f63c1c2ab824f1cc605c476981131be61924550884e82e30474781807b1e0e155c07a817085c714d4a8c90c6858701ec7838203023a3c0c33c808d0aae03d43f187ed109620fc3268fd10b1a1dcc3ba87330a623c2c4b58f010dda0cf453b886100ce3bfa127c11d1e0601ec783855701ea043476981718cf2080c32488550fda08d20b6cef71da63bec23c904081af408c75a40d5807a1d843b180dd06160c3c0b6407b807a0474781807b1dfa03546f996170f361e843d288230f9620bc3f4883f2c863bfc3008f051d3a05c47f38efb1d6a5b8410581371d1a) (q (ReplayFast.packedGroup 6 0x3bfc02e8f010ab601dc06e8f031fda398c0028673030a063c74e8ed301f203140ea91250c121974552405d81ba3c0c07a8df3090e14fc6ec809b00ee3fb4731805d21ee1e6c3d087cb103604742ef84cf22da028414a8166823b3c1400286730c2103d6243853f1bb23d4c04d84f32c1650540aa8fd322d9037601c8eff00ee00042aa80dd107220d43cf86c51e0203d473190f71be606140c78e9d1da607fc09940f58a86200206ec0391dfe037407a85550af60014339811d1be6040c2c6852d09fa582a08ec0391dfe037407a8f05031e3b4c2d8852d0112582a07ac07701d6225a06eceff0aaa01dc00286730002037424385d11e02454c73180fd01e903762ef8eff1e0a15542bd80050ce618444208845104620e49128f01023a194406e411da83a1a3206ec5712cb64a9c2968e6301fa163201ccf0500ee001433981f7007237cc0c7811d030a177c74e80dd0d1a18444208a570ca21f2c405824e81bb00e46f981851d3a07dc03b811d000a07cc731818f1da60d740b180dd14ba20cc32e822510160fac75a81d5211100e60f98e6303ee017403b807100723c0c08e85ef01ba14b4b5589330616346416b40dd83ee01dc08e85ef00ba2ebc06e836c807307cc731803900e207dc002867321ee1e9441f82490a5a14c4780809b0ade3d6417188c10e66077c54b8f0a83bf15ec242867300023c246f28ef7069203cc0ef8c45051a0b5a171c5570ca23c1a124d0f70f4a20fc3d087e90f3a1ea407b8077000a19cc2c685570ab2154c7838f0b1e024de404d8a691d6a3bdc6db80cf1da507ce03b8fed1e0609246f981030a7a07ca124c0771fda00140c7868e83ef121402e8077000a19cc000802f005207b473192fd10023fb478181f1095a584c26641f380ee3fb4781800110020014339810303b507c62778df302060b8a0f6c1291d3a04ac75a820502420014339816b0f9e3dcc3f387a11b6e3b4c0c78a5083cb01dc00286730806585c81c8ff680ef01dc0fb8e6283b714b42a1874b0b19057607b90f704921e8478387e9194501de03b815c824f3bd44dd8ef680ef07cc76980771be600143398db715421f9a062c1ff1c1604cc3f14077830a3a740e880050ce601dc0c78ed31c16076c3f3407781f200f61268ed280233ad4002867321ee1e843f48db707b10016002803d1dfa004403b81d1024e14b42a08e63008a07ac6f981851d3a031405387ab03b71f3c0ed40c5879e001403b81d1024e14b400885411cc600f477e804503d637cc2788eff030a3a7406280f921423b4c41481e51ee6093a0f5d0f701ee441a093c077024e07cc7694127807a3bf41e78005002201dc2b3812703d613ec0c289ac83d7398c0e884f11eb23c146f9861921ee40843cd8f070fae2acc75a81fd0ff608e2093c1f700ef0044002800100ee15044004077879e122c73190f70f361f2c03b80a1825204ac1f9407780ee0284069c0eb26a9004678280111cc601dc069812701a6061401e83cf09f600447318df31dfa07440f88ed3204218047834127825203ac48c40119e12051c0698185007a0f3c27d8df31dfa3c0423f80050e3643dc07b85330f3624cc969882f06161a9c3568edb00b6060c4c88ed31dea075418780111d6a3bdc7858219069221a208ac32d01e5034e74e8f0101a60f3c00284f11dfe48944148f73031e256476940d39d3a3c0401e8efd000237cc01f80d300f21e6c3e58fe71d6a12a40ce407980f237ca069c03d1dfa00fc0e8871b1cc607c40f58ed31d6a420c413403d800a0f3c03b805d09e613b46f98eff007a3a740698f01022a489473188291fda3dcc0f5824e81a737cc77f81ed1e1200046ec84870ace133c2dd83c30cae0dda01ec0051e12051c02e8077000204a401e8dd90a7e121c2b38e850b76133c1e1882b221900f678083cf000a13cc6f981831da603fc2768eff1be61bbc91240059e063c1401e867b1da6060c06e8e9d1e0a00141e78f03007a19ec769818f09f900161e78f03024e3bf401e8f050cf63b4c00280d3018a15642aa85530afa16040678f0b1dfe3c0477b84ef1be63aac3ce87a30f52203c53483691f72398a01ec1271dfa3c0c1e7803d03063a7421f85550aa63bfc78084ef0136033c16c443f807a049c77e805d00ee001477f843f040a3ad40f29123081e4e3a002c0051e0e085c0938efd1e060f3c00084ef0aea3c246f98147020603cc1968fd51d6a0794254d123081a4e2221fcf031eee04cc3cd843f1bde37ca21fc18f007b0f3c044803c8267208c3e584dd002a05aa01ecf031da6041c0028f07024e3bf46f98133087e398c87b8249033a1e94110883f14da3c042a9803c887f041c000880105c714b42a18f010aa64332099cdf31e063b4c0028f07024e3bf40e882490266398a124c107007243dc3ce87a10f521fa405391fd1b6e14b4548413383a237cc7828f0303d63ad40fe90ca800b3c14781813303a2001474e81851be609241718ed28493001412442e38406432a002c13303a23c0c2ab8f050cea08342548df305c61f2c21f816b1da6001464b44a982d218e40938efd09520f3a099cf030aae3c1433a8639024e3bf41e781331da6060c74e843f05c637cc254c4ef0c1110fe10687cb10963f9c3248eb50c32201a171c1031b9104ce1e78133044e49ea099c1271dfa01dc094811c824f) (ReplayFast.packedGroup 6 0x3c1c77a855702663b4c06d84731e163bec10785a882e301ec06a8f031e120b2c77b873b011209ca03dc0051d1a05a40918e9d024a3ad410c80d51e0602740008edb05ae05c418588bf06263bdc1a1838b08ba022478480051d1a06247828ed30cf609cc86d87350a6201ea0b8cf0905ae3b6c0028e8d02d2048c74e8013002a02a406a8f0301fa010405287ab1ffa1fc442282890516050c0b88f0504e61b540c483610c2d05c62778170833b01d46f9417199b23bfa0b4c0a9000a3a340208169090e05c46f981eb21ee14b43ce8fc9029e177c0ce82d700be13f4264419d800a3a3402080a902d205c46f990f70f3a3f240a683ad029e177c3cd87d700ea0c2c0f5852d090e026c2b794271eb20b5c58586b705b218640028e8d000256d407981fb1fa64a840e08eb482e33c0c05480d5000a014c0b884ef04e6468c84692e51e120b2c39d8ef682ef121c98d8f5882e33c0c0548f0502d20014746804102ee14b40b8814f0f7e1f243eb8849033a3c1c0e3c6750c21067624380051d1a1b7cb1194d71d6a18647fd92a11da6081c1298efa82e33c0c07e81690152121c77f855502ee14b42ef81711e12194c0ce87350e763c2c77b85730a4a0b2c8b6419d9e063bfc2aa80fd0b26317c41c41718a5a3c14000867b0cea3b4c78382cf0dbe0cb475a818902e105de7818eff0aaa03f40028e8d0082029c62f87aa82d33c0c07e80051d1a01047808531014e1eac3e1814f0152001474680411e063c0429881eb1be6014c2ef809d259a3bfc24284ef265102a67818efd000a3a3478290c70f561f0c07e85e5215e005405440d59e0603f40028e8d00823c1406a8efd0bca431c05487ab002a0ab206ac7331e060014746804102d23c04298855301a905a60b484851e0a1ccc78180051d1a01040bb8f070cea155c06a88c10a5a37cc7ac805309de4c6a0bbc169000a05dc0c7c601033105de0008899059d05a678187331e0a3bfc2aa80051d1a010406a85311e02121c0bb8ed302d23c1c3048675118206246f941698e663c1477f8555000a3a3402080d50a623c0424381771da614b42b894d7042e05a20bbc555000a3a3402080d50a623c0429680fd0cf6254c41d87e9046a36dc1018eb50dbe3c1a0b4c3771e11058e000854302bb006c91941558c8a182a099c0051d1a076433c815c825f1f3c9914127800a3a340eb81250f361e743eb87a9035a001474681d7000208241038f071df615c45c58b03024d00660ff80051d1a048c03181d901f201040498001264629c43e687cf1ee619cc3d48fc90fce4c4c0a7814d0a5a14cc2ef8efd00a613cc264957108f63c1c16f8018825b001446d8e8c8227001474681d3024a3c1408990af1be6047477e40d9800239b42b380051d1a1f6c83d80d91dee2cd41a38e2c81b30014746812503fa1f6c0d68619000239b40958f0b018a3bec1a680d91dfe322434e91f081b307f404780670ac60362095c34906aa3bdc0628efa823b121c02984f32639044e0028e8d03fa430478180ff0f823bf47a98619204503d630c8f5281bb089c002819881a7430c3df40c5820a415a050d64529c642ba03cc001013229cc78380051d1a3a442b68ed319b604141018eb503a6186c11a8ea11ff501deb238e9c80bb3c2402986731e06133426486a70a5a01742c582731072410c42d82cb0e9a1b6a02ec0531e123c0c39d8ef7059631b202ac52d0a62132402c8e62807f051c00085931bca1cd477b82651e1500e60028e8d0442085c10e8e9d1da63ad40e98e0a8023585c81c8892800b004477f80391d3a180401c8e9d000a060c344403980723bf402a812b1d6a01746f9803f210601e202ec05500ba004477f8001000a00e403b812b025a007c014802f03da398c53195a5100232242a3405d8002001402a812f00ee04b400f8029005e05a40088eff0ad213c40f68fa914c6292c88e8f090c0a398c45980811a561a54720865d25fa200427b82f314a501560b4803900ee015420280a11be5015602a8eb51e0a00143398fe70faa3dcc42487a10c22177c2038077000243dc73192fd0836246202ac06300723bf402e8f07041a03140c78df300aa3c0c2ab81e480ab01dc8918039100e47240c78df307d618640088eff000215a464f92df065a0014339805500b6398c76d808d21ee03dc3cd92ff200e15948f281131e1503160b4803900ee0674050c04f2232094202ec169007201dc10e93792266202c78085f10c3201740ce804f04a1017601c8efd000a19cc342818f1e0623fc6f94045807e209a008c01100724462008c00100ee0044731801b25f900462698077000a19cc02e8f0300223a7430486510cba1a144058ed3018a3ad2008c04500720274008854c808b01dc00088011cc60284780804505863a72022c0a11e02156c00080771002398c01c8efd0a66011423e8f05000a19cc850889f104a20a430c87ef1ee6206c2508fe70c2a3ad417c812b101605dc0e640a1800201dc4008e6300ba3c0c26980050ce6004474e80a10ac21a1476980c52d7a3ad2062c9731b6d004601c8efd00ee06146f990f70f36208cb228f072c720042050c0771e0a00e477e80050ce642844148f7310363f9c30a8eb501ce04ac069405d80723bf403b80050ce6155420180fd11c900e603b80391dfe03747818fed1cc6017478081c70072))) (q (ReplayFast.packedGroup 6 0x3ad47ee8695005e04dc5254077800a035c77e811d00ed035e77f8f0503123a740028e8d0bca0e9477f80051d1a089c06b935f0bca20a440d86810c21035eb238f752c8901de77f80051d1a3c0c03d81d103ae3ad40c48e9d01ae01dc78340d7a266181a03bc1230aaa08345f640418a02036c0028e8d00823c1400080f90406076433b90dd00f608d4296811d0fce3bf47fe96451dfe13c403b40ad800a3a34782800100ee14fc77e85e50a5a15bc04e85010baa02b4783912d01ae16f433980db03124c2c76940db9be603dc03840d7800a3a347828efd0bca468c44a92492da6465c1c08d0681ab062476940ad8c32001474686010c563a7475a82051f7901de2b794271eb216e42db8c950d3a2b64ad286510eca10240f4909280eb01d476980010a8201dc2788df30202043477b40778a8215bc2db81f50036113a03ac0ff01f237cc73184f1116622c4b7840719e0a3c040028e8d1be600ec0388f030cea41d43cd87a1103602a403b80748153208c780856f0ae63bfc9bd8f0a80ef3c140388f030cea37cc2ab80051d1a00ec83a87a5107e1634296879b0f96591c74e809b00c200049528619238201dc079832d12ae3ad409880a5098e52ec71392e4814b37cc7828f03000a3a3401d90750f361f2cb238e9d00ee1e9441f86750aae13f401f8f0880ef001474682130432035c76940718c7200147468df300760004038807720ea1e6c41187cb10be591c74e80a51f8e3bfc2b084da814b159c00085bb000a3bf4b228eff284e067c36e873301360004836832d0e2e3c2c2b2870d0eea042c77d40778ace0014746803b000214b42a08e6320ea07ac3cd879d03a207640eb88130f961ea47698eb52c8e327c9c48e9d065a117423b846d226a3bdc77d83eb14d2083c21787751e1501c62bd8f05000a3a346f9803b0ce601c429685a10a8214fc2fc85a71cc63bf42f2907504e624cc3ce87a110ba1fbc40d8cb5094a185c1b186d50e8501c63398f05000a3a346f9803b20ea1e6c3d087cb1096206cb238e9d00e201d68f78efc80e319cc6f980051ea637648e080710b5a3a4a038cf530c3218e404d80051d1a00ec00083fb09da3bfc2b087950c923c2c10790271df500f6784803d002a0b5a01ecf09028e19cc185807b013a0014746800109e6014c01e88bf05a60d0c03a838b08ba0964769835d21b61b2c29694a922da01c203ac3430b4e01d4038c4c7216a086a01ec07b09e601c407580531e120c2c165826d1dee0c3c77a87491e161cdc339800107f61fd43788efb010221bc01e8ab880e33c240a38673061601ec0028e8d000215b403882cb1dee0c3c77a8bd9069e3c040798079048a3bec769845f21b621bc2968733190d01c62b68673061602740028e8d000222fc1698b350e8a0194aeb824508ba14b486d8ed280d701c40358f0880e33b6c1898ef7013a22fc03d800100e20d0c03b85a7014a0b5c17580532bce131a03bc34306160fec1c580eb08323ab48cd840d2b7101c6054807a80d700147468041002a3b6c78580711dee01ec04e806b00ee02a627982d680ef22fc1a1830b1db601dc052c30b01d63ab403ad16d27e501ae0028e8d0082005476d8f0b00e23bdc03d80751be613cc052837b06e601ac50c833b00ee3bd2052c07b00ea37cc27980051d1a010400a8edb1e1601c477b80010f6616d41fd8eff0a5a3c04912914f015901ae03d80751be603ac2798edb000a3a34020809d070a0dec1b98a1900ee3bd403586a722da41cc6ec8e4080d72bc4002828316021be46f484291df601ac87f407793ee45b42098ed72c7a14fc85a407186260cd439b8bd6802b01ec00a8df309e60b2c77b80711e161cdc3a4827280e300546f9807b05963bdc07d84f3028e00147468041000215b403887a7014a029c185830f0a5a3bd464385b717b226c41a786731e0203cc03c824502d901c603d856d002a37cc16584f3028e000441187cb015201c435b829b00ee16dc7c5873080ef01ec2b68ef7000a3a3400080d51e0e036c079821900ed036e339834f06aa3bd477d830f143217dc01e40d58ce601ec000821d14e61a144ae8efb1da63bd418785f680e313cc02f80d5098e423429f807081ab00148d140a98fae01ec2b680151be60b2c77b80fb09e609ec0028e8d008202a418580a50f5e036c407873306d20cbc1908ef4815300147468eb5024a1f5c411807b0ada00546f982cb1dee03ec07584f300be09ec020800101aa14b429f80a70f561f0c42d93110bbe036c054829681b7001474680411d6a04943d587c3029a1eb43f4807b000216f43398db71da63d840c49009089206aa054c6a7028e1ccc36d808109a2192c1f580a881ab03ac13684f300be051c1d482910fbe1324241848500e30c047804015828e01ec0028e8d0082000403880f703d643dc03a852d0f361e743d0830b10463f243f4900d1dee005475a8125262205342ef83ad161603542b68a0f0e8a311491481fb08ba091c1198ed2815307ec0d540159dee0c2c02f80051d1a02a478580d5175e3bfc8ee847b002a4c544a640d58d6e1b32054c0010ada1d141a48c452452327c22e8673046e3b4a03dc17105b205c40ce830b1be602a403d805f000a3a340b481251d6a025c0918e9d0016048406a8f0301fa010400081eb21ee14b4298879f1e02121c67b86df04d2) (q (ReplayFast.packedGroup 6 0x18440028e8d024a210c4208fc90f9642bcb2381d301aa3a7202bc0411cc600dc0268f05000a3a340008eff00ae02d429685410a863c0c0548efc80af005c7838f051dfe0014746800d1d6a04940208e6303a202840b18efc806f005c78380411cc63c142808df300e201dc08080ff1e063bdc769854100ea0a7477f81f5000a3a347f680e71dfa17941959644802f015c0208e63000a3a3478285431dfa179402485410a5a00dc0068eb5024a005c76d806f215e1f244108f090d5a1292037c0051d1a3b6c7828efd0bca17e478486c10d5a35a46488081034a16fc6a940178082398c19480051d1a3c140208e6300ae150c77e85e500921504781852d001a3ad4092800100de02cc0e890af01561efc3e387c90f8a3b4c80387d7101e20843d082cf094a127cb0b832d0d4e005c6f980ad0596264477b8ef51e12042481f873b08c60daa056c0050082398c02b85431dfa0004746800d1d6a049429685411e0601bc05981d11e0a42bc02485e50f9220842528edb0d5a3c22037c0051d1a3c140268df32c2e1e743f79635015a3bfa02bc571000a3a340068eb5024a01047318f05000201bc77e8057017202dcaf681d1004637cc85787c10a461efc06086192191015e0028e8d00de3bf40248571001a3ad4092808f0082398c000830b017e008c02680570a46535c6f98edb0c321b7403090231da60b3c19682f51dea098c17688030f3e1e44b0b907508fa3c0c03a8efe817f01047318001245502ae0028e8d1e0a003475a8125215e1f0c0fe8b0f1e06035c11080dc80df01040b18e62806f01047318f05000a3a3400080ab006e179403740ab8082398c0028e8d00020124037cefd0a861044919403787d60014746800d1d6a04940208e63000201bc76980370fb61e7c3e180ab029e3bf40e896f681570014746800d1d6a04940208e631e0a42bc0e880ab1be6585cb1b8f02815710443c64037842e000416780370c320fac0028e8d001a3ad409280411cc6026c0d881af01a2081410381d11d3a3bec5398347086a3c2c77b9637031209747818df30ce61ce4460403787d615c40068eb50082398c78280051d1a00049538efd009217940378ed3059e00dc64483310a4e3bfc781852d015302acb1a406f824a074c987907a806f1b740028e8d1e0a01047318571254e3bf42f28049081e0fac0068eb5024a026c000832d05fa3bd401b814f0f7e401c87780a905de3bec12f8263061629cc76d962f26e900de0208e630002074401b80b50046596a01bc0051d1a003475a81d31da6010473181d10136146c01b8761074e56d4026805705a100de17e840b08220d1c387878d05a100360208e6300020034783862b043a00dc0e893790396007c20880b2806f01bc7818f050082398c0068f070ae218ac9538efd000a3a342f28049043a000404d80f3006e3a7409190af0f7e1f2480388231042590c77f8f590db214b424f80170152068c0f38ed30cf62762054c6dd065a0fac17e82f11de900de0208e63001a3c1c0f79638801b01bc78180411cc63c1428080051d1a19d403b80bf01ea079c769820301b2041c11a87e70fc61f3cb238e9d043204c40068efd0a8602a404d800101e6036c292400d820e19d410182350fce1f0c3f1809b0a0200147468001215e002c00680a9022a00da07ac0bf0082398c280806f1e0601dc78280051d1a44ec2a18efd0bf217940448a74817f0104731850100de3c0c03b804d1e0a19d42ab809b000a3a3400081d1227614b42a18efd0092179405f858d10723ff43e7881d108a5914b23849f094a185c77f8e9d08f60be42b7913518fe3c6a05fc06f1e063c140208e6303a2140403b913b0a863bf40028e8d009214b43c686750aae068405f80bd020e04247698ef703120c7c7ff8e9d1dea3b6c131860f0b96188a03bcdf3020601c2037c0411cc614042a0806f1e0e01dc0e8913b26ba37cc0388101064e3bda03bc0770c5a0104731806f1e0e150478280f5036e084489d8fed1da637cc8108efc81eb00040208e630a8239b407a80b526ba007c97840f580ee0104731806f1e0e15042b38f05013614040f3954d1da6080c06c852501b637cc07f807081b71b74196804d2bda00d418582f504be0bdc77a82ed2a9604aa06cc677000a3a3423d8487091a3bf477f85e51b7d01de0208e6300de3c1c2a085671e0a00147469631254e3d6429181e71dfa3bfc23d8b6b1da501be31581ef2c61010678280051d1a01dc76981d9008201ec783856701b23ad43158f531dfa179406d8e9d0246434c296806e81b718ac533963881b301dc76980411e0e001474681d900f63c1409281fd01ba088406b87c3215e044c77e87e51ea61f6466240d78fce036203bcf050136001474680771be603dc87b80d71d6a075c3e0812700f603d477e40d780ee37cc06b8eff21ee1e6c411850101b63c1c31580fb1ea64d7c77e40fb8a0201dc06d8f070c56035c10b807b03a23d0cb1c860681af140403b80db1e0e034e00280ad8c02066a03bcf05000a3a34000807701ae3bf42f2810d09e202b40c48e9d01f63ad4069931081f7322434e809b0422340c07d851705fa5732086c077000a3a3403d81d103ae3ad4108818901f64de489681c881f7026c017801f027204dc3028a630db1035e246809b000a3a3408e84ef00a601ec8d181d7211a) (ReplayFast.packedGroup 6 0x8ec7b381d103a60d7c0598eb51dee0c7c192813127ca31d4959862e803300540208e6300223bf40058f030cf2041c10180191dee00f43e787e7046a08ec0e89339067a118201ec00526463a3201cc32d002a0104731800106820cec77d8ef5063e445a00cc0051d1a002c00a8f030cf2041c0068f010aba00642c8812f107100660028e8d0246002c00a8f030cf2041c101835f04761f9c3e7931e802300540208e6300163c0c33c800d1e021574101852f002237cc24981070b1a20ec3f4823503a223a2009c00b002a3c0c33c8107001a3c042ae80051d1a004c77e804908fe14bc2c68839103a58cc782401380263bfc00a80411cc6002c781867904060014746800109de37cc02b81f10031004e00a80411cc6002c7818679020e080c0068f010002120401c8efd1e0a33644148ffd0fd220e400990c0807300347808481001600547818679020e1574297858d10723ff466c401983a2454a00ac0151dfa00147468f050bca00642fc800b1e0a19dc31c82270d1233fa00cc00d1e02024c00a8efd001615741018019008a37cc0028e8d0bca11fc2788db91dfd006600c8227000a067a00cc00d1e02005477e847f00160014746801909e23bfc5b58f048033006474e800b0c7200340028e8d007a049475a8219007244dc0e7403d80323a7401e8ef705963b6c06680c3002a3bf40058203001a3c040028e8d0002013477a833d0676098c77d8f0b0096409c72e87e9012e02543398e470469013600c8e9d007a3bdc19680151dfa002c0028e8d0132013478583411df6087c4348eff00c202847824061800a3a340e881d92dfa398a026c00d1e02002c2ae80051d1a283c72e82190ce63ad40e98082807b0004199832f066a3bec77a8f0b0132409a00cc0cd065a003478080151dfa11fc0028e8d0092002c2ae82030126048c99190bf0f9a20c401e8df30032398c02680611ded0136026825f001a3c041658edb04c63bd418f921b060614b436e850e80c3002c0068f0106660cbc19a8efb1dea3c2c03c86771e0900f67b987a1025900e604b8001065a03cc2b68f0b06820cec52c8efa802b3c1401c800b040619dc00a823501f201dc73140158fca1ea403b8227000a3a340058203007219dc02b8df30332398c8a4803d03f2025c10c8015000a3a348a480391db601ac98c8a0f1ded00f6279803d14f1015e01d882720064df201cc0051d1a07440ec8fed1cc5002e783800d1e02002c2ad8eff0c020372005c00b1e16015c77d82011e0a3c1c0068f0101260014746800100c637cc01d80ff104e01843ce87a106660cf43d487e91dee25740328039043a398c33d8eb5063e3c0c0e987c1211e3bf2031c00b1e16015c77d8f07044e0014000807b00c601c419e807512b9018e78380671dfe018c11c407b9e0e089c002810701f204147818e631dee0254507807584420662038cf0700163c2c2bc80571df60804782800d1e02024c0028e8d00021ed43dd88610f52203c3f180651cc60254026807103a2074c0598eb506160874079834910123bda038c201001a3c0404987b50f5221843f180651cc61edc40e90b1018a43043398ef71e0639742798f0900e23bf2032c201000a3a340ec804122920314119830b1dee1174032400b80ae3bec1008f07044e00347808093000a0d040058e6301f206643008eff09021352030c0611f76209a005c00b1dfa015c77d83411e0a3c1c1138005031e3bfc03380751e0601de847841f1fd901d6100800d1e02024c00081070cf65a0c858883f002707440ed91528017015c77d834104023c140068f010126001474684930bca01146f9801300c6002c0338e9d1dfe01d42978f030bf213c44c64075801a3c0423f80051d1a012424f8819103e20bc3e2850d029e18640e881d327ca3ad2009c00d1e02024c78280571df608041a080451be6001474685e50926004c08380f9020a3c0c7318ef71e1201c440c882312fe3bfc27882cb1db61b042fc887480e30034780847f000a3a342f280490946127c356852d053a3b6a009c00d1e02024c1008341008a37cc23f80051d1a179402487b70f6a455c3e1881d1fde1f8c24f852d0a66398c026913b2bda074418580c5215e3bdc009921b0fd63bd2022c06101fe3eec022406f824a3ad202bcf070446000402b856b160a3bd4113800d1e0200140cc86011dfe1204784814714e626747858e411df23bdc8ee87371535005600a8f0880af3c14783800d1e02001474680011e060104083867b1cc602545398f0b00ae37cc01d8011104e230477e879b0f4a1ce402c9007107e3bdc0ed80b724360a741858ef51db6098c3f54057801a3c047838f031e0a19ec0208e6300ae3bfc000809514e63c2c78492250e6a3ff441c895280af000404a8a731e16088c2ba805701e60cb41a38ef713a21ce441e88530e15015e00680011ed6088c5828e408083001474681d900f500de0a380010e761cd477b8e771e15005e0768f031be6040c030800102163bec10582d9019e2cd46fe8ef4801b00140208e63006e013402b800d1dfa150c2778176801b01bc0e88057091a15bc0068eb5002e3c1c10480051d1a04940208e631e0a179485787bf0f921f5c42481ad0c32148c2a081c71e0501be0208e63006e013400b8f07001a3ad478280051d1a000405a85410a863c0c77e86750bca))))) (q (q (q (ReplayFast.packedGroup 6 0x1d8434d93972bf216540e294350c6a102c28a8dd90446174a016c04d005a015628e84691c321f4437a839903861c5c3258599015d00b620880550826016438483ff10f6166400ec01d247200b202cc0550822104c4428dd700b20e1c1b988630b32070c7df4059882201342098055110a375c3a4874f00b22b8c0e1947d037d01662d58a7306aa18cc0e1859880af244c6284055881e009c28a809b00a7199c7a28e7d2d8d0136208804d0a3a1464029939704ee3e0c28a80550e9e247c13b82750042199c59a810f252631b42a740558822013428e8053272e0bec04c86670b31014e2078026809b10047df404b84b6091c14c8e0301e5012601480f280471c8c14c80231c39011613d8e44808309cc4698041178e23ecb3288ad08aa2f72020c8d30072502c5d8403f81ce26e41404039807e2f3c01c88fb1f32190c140403f91f600f697286952232468c25886c68077505c059941b04cd00e68718b94806f01443b6402389c2230c2a440198066008c15240118022006c58e4017ad9e4b92008c0eb175600446478037002d0046008840d198d005e6168d5d1ac2005c6af80810022331c26b876d1ac61d443aa841526ca2eac37d83b10dc60c3439f40178032358c0088cc7081a323c6b0801709ad00660088cc71c7200446638d610032103464740199aba0b941f58011198e0c2c04091b30f720fa478c4011985a358402884551ac603ac5d596b31ab600446ae8019191e111c3c98d5f1726537200cc0111aba006401bd00904f60a148b68d5a803303ac5d5401787d60c2c60540118dba00446b084d70102358c3b680eb0ea20ac45d5401386c60b9436e80810e7e0c543b687430dfe1c043a88755262e1b9c18b83f700865682008c6dd15962a3c0088d5f06c6358426b80810e7e11846b1876d0df6108c0758e250ea61d5498b8789175635441d9863903a6187a008c6dd191e358426b95391ac500367e690f68017056c3c04005805200bc0bf40018002005c783400180023bf4008801509da3c0c0068f01000a14c473180590a5a002c7698fad1d6a004c6f981030c360292002c0131be600540028e8d007600440008efd09da3c0c08190750f4a20fc0068f010aa63c24782800b1da616342c786751e0e085c01b4001800a3a340098df3007609e40028e8d1e0a17940098df3001a3c0423f803b1e121e6476d800b1da600043f78fc9093e14b42998e6328a207440f3806f215d005600a8efd0022002c769800d1e02001474680011e0a46c42f280190a5a14cc73180390a5e42ec78140398a5a0934683826f0319006600280151d1a3bf478285e50026066c0ba89b7001a3c0400b8f070aba11fc6f9803b00163b4c24f8819104220bc3d2850d142643dc30c8eb52666398a00bc01301a6004200ac0151e06005c74e80771cc6001474681231e12051c0098df321ee1e6c3e5816b2dc2083477d8f07133a0b6200bc0110ad23c240a380051d1a004c6f9803b00163b4c0068f0101260004109860120da3c1c196855d002e3bec1078019141e3bdc080902c80333bec7838f0b0d9a1e243ba869d0d2a377469989ed10d9005e00885691e12051c009800b02163b4a00acf09000a3a340098df3007600440058ed3001a3c042a9810320ea1e9441f80151d3a084c300803f1e0e19d47824015802637cc78480051d1a00ec08190750f361f2c3cf857b028e00440058ed300024c847f3820d1d6a3c1c2ba8017193d004e008800d1e02001400c8f0300721214277801323460152009c011007213bc242800d1e0200647818553000a004c8d1805c8027004401c84ef090a002c76980530032003400280131e0e17ec00a91c10992423431a961324ae152a009c011007213bc782800b1da6062474e80eb001a3c0400c8f030aa6001474686752c8e2e3c30787d52346186c41f884919fe3ad42c68615029203f4009932e802b004401c84ef00323c0c0058ed3042e15d4338828302e6005413940399e0a0064781800d1e0200147468efd009211fc29785e5093e206440f882f1036394436e8f090102184a00cc01109e2002c76980050032014c0c491a3211a1a5478486cd1626051c5259659042e34447b04019803200147468f051dfa179400884f11e1203ac2fc8d070102014488182f9269500660028e8d1e0a3bf42f2800d1e0211fc024801109e2002c769800103a206241268e9d2176048c296814f0f92208424f401180163b4c00881891be60014746803b001a3c048298efe802b00dc784401383ce398a008ce9d001a3c0477f9225000a3a344148f732df1002e00a80411cc6004477e8001001614b40ae400b802a004c0058f030cf218e41138995001600547818679020e0034780855d0406024c0028e8d003242c40e881d31d6a00547818107001a3c04005855d0406024c0028e8d00724b1474e4039800200540208e6300223bf402c80b3082244d200cc0150082398c0088efd00b2004c04a800b1e0619e4083800d1e0215741018639000a000419680191d3a00f402580451e160cd419d8ef71dea00e499c873303a21644a8f823480973bfc0068f0109023ff400a8cd91e05011624285770d8603cc2ff87f90eca26d40be8c73074e09ac1d5403d802a010473180111dfa016404a800b1e0619e408382030c72003478080051d1a00043f38839046a) (q (ReplayFast.packedGroup 6 0x3fc02880e32d6603ac0398455013503fe07f849101d655d45a28b4e81ff03fc1c086d501c65acc075807308aa0ba207fc0eb00820a141608f3e81c71a9c07f80eb01c6020436a8465016d038e3b880eb02021a9c141860d01c6040c7cc8b5301d605ec7cc8f490d55040e17c8f7d1455040607580730d4e03fe1dd96b281fb11940c840e383a20be402896b31de6124c88c80eb00a21dc493893808137502c5da4095882e0e1421e80950d9d026604c809b01c6039450a40fb81522e5a07bca89198608bc6a040f58de60de437b40ef88222cfa04ac147012a026404b84d910d622a206cc69509d1016e02d80d70d81016e14893ed01b2111c21e80eb00b62774b4b84df1d5e054411240dd80a21ffa06cc0d90ec205ecafa40dba012324a06cc6b901af12f42558c7f09ce1a5405f8a4a818b03146e2800b0e5619ba06ac5d5192a596c30440298052132a01dc4c1131e174408884bf02c2472401d40d381021ffa068c0eb016d033e73983e70c8d033633089892c11017e02f8d188063160c3a08460805300bc01484ad0061031606f80e50e52002a061c45925c90196b6b8c6a803f01947bd4005803e0012060c3e515a502fe35082b881730f9415740b780822f6a004c725001102d62be823c81670c4c9e840adac5e0b7479c40ab885213fa054c08300f202a405580ad016a124c05984bf016e014422a93d71502052468440b794fe511c68340b5882602a2059c413092602cc972829109ae4b9435b83a1135e197a059c41107422c1c53f8cf928a60ee4a238d070b9e3b12056c0790d2a02b2057ccc106c62c1a056c6b900f102ae0548fc52e061a5c1d094e71fa61aea054d2e504f640246428acf190502961148cc081435b3c8b6408380f2020c60b874d05220a84040827b0d2e245c1d8838d1495020e60c8455182d01ee9c2849327c20eda03ccc111a4a2b3c436407380362f245ab807900a21a8c039407980a211545e58e9b010601e4050807a80f3028403c9102814302845ab40238e464d9c01140a181421c8ca4d40a196ae02945e3808115921a540508771081a2df4a6e943f0df653549c040a591e23f8c03c92488143020447b806b05ca1db43a88755053d020e03d8081159223dc0358bc30eda1d54037407980f201ee26b8bca80f3124c564869700f228bc03d8b9d25ca09ec03b407b80f2124c25a84bf27020ad4ae1407980f22e7425a8b8e80f314b403c807b2c5e191437d92e500be2f2c3b38291235213d203dd2e504f62b2434b82dd0f2e0c5434f846b16ad01e64c392e480ef516411f945280eb12ac924407388aa2f2a038c28506c60c6c1db81d9262d01be6ea8395246101ae5f48ca500a201ac09e93ed18f501ae07593d716d9019e6d9842919d1012e02584710d1d015e02b8ae680cb0064549404d8972065200acfcf0b7603bc49283c4801b005489293df001900b65688b23140a4e12006c04d001a00b4a6b94330d15018e65083b680c30f049aa405d881a32b202cc40d190501560758b96804b56bc35d4015802a00343444015802a41549728695057a247a00ac65d0cb200543a787490b66009438e80f2804b013432d81b3005a009400a874f26ba2c4c9cb94e900b201546f3819080ab051c1f284551a6d0056589802d009a196c0d98025272e196432e94e9001a0d641b98e7d0bd2399c04b805925ca0b2416582bd1e323b3c76c8e111cfe005422a87f708c201ca026c00d0b4e0134abb96092926497c016899a809b0034026927d0365013602692e480a728845af404d801a524c2d3802d009a343c289404d8b4e3ffc3a7400da5ca01343428e350e9e026404a814705920af41658e111cfe3c640068000809b00b4a0186870b5a2684026805300aa3a4402e953303650176236842325ca40ec113802d0036051c02c819108aa118c341942d130901660a388cd113a282c4e1870713d101563439403005a2684029846d042a4b947bf859f0e922c0c1a3814726760b2471583f9299a06444284053a806278c01686870b5a167c0268053049a096402a80eb162600949cb84212796327c9f291a480ab0964122802d0d0e167c0c880550e9224ec73e4055805a1a1c12c8191048a24ec688405388ea4b941df802d28061a1c2d6804d049a09140c5801b044a59647b48a5d00c6569c4eb404d96de2684774402d805a169c3a7837b009a046401684770d2e169cb8180eb0d72574c3a38241095e18a443d8421042a0844029404d8d2e00b42d3970329260134075837b0d72574c3a38385070e12bc8b4862914e638dc10e887b0842014e376849c809b410c016d703009a00b48cd87150e8a295c73e402d809a00b4b8180532b4a070c28f8e7c80a756742cf89b2809b00b434b93c1009a22d4ace86972e0656940e1840107a5013682a9703233622d43258e31234e19740bc8604805b56cc936401d95de2d242148af68033104c016840f0822007428e80551a4e264425b801907fa018200ec05d00b210440268515003a014a031c269272d0166208804d005a103c00c887b16760162030c0592252151a02ec02d0822103c0268019004e251c43d80598b4644a4130854c809b01340a094350e610136208802d05224e5c2ea8699005a0a84afc83a70e62071431a840b0a2a088c73e88471e8900b6208802d1a4e1aec36095d30ebe) (ReplayFast.packedGroup 6 0x5accb778b1b01e2286a080cd5301e22a62067c41f019e0f9c0c840cf81fa033c080940b1636026c6a940cf96c6168c91f8a5f092e253c06780f2820335dc0808b26821703ac049c01b012503c6a20896e817b03c405491cb0b462f14a6983e727f100fe208803f01d602f4141809307ce064422385110f061e1438f83891cfa427207ec3e70101024e6c18093002502f601f80bd01e34f9c13940bd88265c24054c9931fc500fe075801b007e09cc5c6828325ca09ec24a87fe807f00fc97280a9088e042c3c140a98322119461e403f815203f45968d8313ca273c01f40a981d601442238faf00272ef459696b31b05000600d80910002004c05480bc81db0b7447740bd99ae2cbc6e78b2f1afa104ca448a9e815302440008013015202f494580ed01e21bec0878cd5021a0144a6e410fa5ca042c086c7230321042e1d084472bea042c20993e50815042e7c3834f0eca459409a82aa81e319acb58819081db03b40288c0c81db32dc14194dd0df6526c60640bd812200040098afd15ba0e842238dc71a420adca8092d508264f941ed4013815203b400980bd165e361464e8cd7050a0d8cade80e3987e34846c54013815203b405e80e3251633544ed8c991a1a004c6c040e396522bb436a80c7071e3bcc1d987710bca438c58d40c7961a038c77940bda5ca09ec05e8b2f193a335c1b195bd018e362a076c0a9019731e4064d6cf1349000604880a900020a0c206801718f100062068419000102f6972827b052203243ff4001817a000464e8a9f019603b2063c2910d2e031c88140ed871e381c9d88d56819727a413d8291054238bc09e81491aae12e45db4001817a0244972827b05220004064c081032a1a5c063c9fb096a0552000c091018e10f41f0846b0e4e27e47948f19056e3b3c3fb8000818f40245f340bd812202f461d89df07c20b5205ec0bd089630fa05ec0bd028e22ecb5989e8817b0f8420680bd165e49e464e40bd8daa4a2413d8352815303ac5c68ee116a902466c88091015202f4294876c817b02f46c38d151afe502cb0d8d58817b006c598809b2d66345404086d50d92363a054c0511881024e0288380812303ac5e0408f8d3a0a9a046c317298e1b92045c0030bce171c2e28fde801f19ec79d40038006022c972827b0229000e045810b001e2b3c028800314065acc08640038116042c00780510ee2000c3e9809b13de18344e58f7d0505022e085800f00a21dc456780030036233c3e988bd0c1a22dc7be88ae801f022c00780a9082246e4452408b801e042c04581091259022e49b800302160034493808b08461e4c49f918f0c1a2454637891c811724dc006892700061a5c01286b9162602a4007808b08c23e4c1ac887d2c5a2ff40d9400f921603ac9b888d48007000c8b1810b0102000c07588f72d660232001c10b015211740c88003001e2b3c506408d80362312007c10b015211740c8800f0ea200da007c09301221b9a001c10b015211740c88e251d36042c054845d0322000c15b810f001e03240478093011a02447248ebf1d6605bc644833105523aec75e8ec1105a1ff2001c10b015211740c89393000602f4076844d059902f60e7939306123b7401795a907b5000e9c98113017a0c1471e800319124fd436940038616003c00180c9011e024c7588eb70a160aa205ec10b015211740c880bd0196031c064808f012603c4226872f0f12046475b866d1d323f0c3008ed08227042c054845d0322044c13493932b5a3f84b40959b064603b407882cd10ce046664493f90da5044e08580811d86043e0858081012602440e789492cae322478e40a98216043c0898037089624b4087810b022600dc225876d01d60464b09811d0152042c089876d01021a74045870509ce553a08cc12111e5044e0858113021e023c04987530ece046409280eb11d6048c482412581d6235208cc10b0ece1d4c089810f011e024c9b88125124224fc4858119294904969b8810f0866043c08587670ea6044c047809312ca2544091d28d023318e43124113821e103408980eb02322352090c10b0e9a09ec14d8115114104660898118823b043c085876d0046020208cc08f0122459c485411381d6043c0858acf02262414219937112c9044e173810e803f4f7c00f410f821e243c00d88ab02160144b598979121e044c1d0810b00a21dc45678983088e442c55b8deb2ac50456046809106310436075890482170454086810b11350456086889b011e02344f381e1027a04548d189d2822b023c049915a8227023c048894522ce043e07588de821b03ac480937108262582085c10b01d62402085c08f011a0434465917513a607840858392821b023c048841122ce2582085c49301260234048936d13fe514c25f89c08207040c07f82f90d4e05943344103820603fc4f6809b0d4e2bfc334864f06dd040e081860d1ebe040c07f83810d4e50a4281410381fe27b404d86a70cd20dbc3278afa81ff27b407f81030c06114c085845501fe040c30189ed08a6042c36a82c1231d042e6258c3718523172084c41305f1040e17c8f9901fe27b422981030702042422a918f0daa2fda084cd3b0c1a24ac6ed41078daa0342081c0ff070227b46a184532a8a34fa07fd6b113d9038e249849922322c6a04dc09b007e0d941c080511de500fe01f8f990137))) (q (ReplayFast.packedGroup 6 0x1064007805f081a105c042810101cd0216141840d00be105c04f80eb018a438c04282550b4a0fa41c1819f10b2246408f405f881a0a0c043843d00be196c27386091c9a012a02fc087087a112c07582830546006c1cb90e30b9a017c0734087ad52105c3c186fb1f5e1034054872701020a0c3dc80d51d3e021c247844b017e139c39e857b09f903567118de6817f2ab46c18ca91b46453459e40b39c06390a056c0eb18fa14aa054c665083217548b590ce812f0fa47e9808910b1020e05983b680ff098443f406f81062d3a036c1a11ce101a65fc800f199d00166678069196a1b24002819080d303ac4b88fe312e201a46658ea72d221a74667806d0c9e0bfc579809b19924f7c012c0251bd901b6632806919962de4667806d002e3322036c457020501a636e8cd109ae333a030cd9b166e56f4035405b8072013c52081912c362552027ca41081a027c7f140398d2e1ae471c961d27be1c4c4b686972e061e4c520876f2cba0d3422884c305fe37b200cc10b25c9003e01c800f0032446424991a3027a4a0401b87550ea2014422a80eb07661abc5e94039801e0064940805108aa586c97280eb04f601fa00cc019001e006c028845500723df405f40398032014406e4019891e03ac007801b000a014400c8b331bd6013c01c8073015201bc79d8ac2809f014400c8049902a4b9200cc283001e006c07585cd00be0452007c01b001301443b88455001e002400c403f81ae4922004c00907ca01b2007c00500a200dc0078935079a41f2007c0eb00a21dc401f8049001e2aa408c40499dc2161201fc00500a21dc47708654801f01443b880090136012401b8755076600fc00793168093558c6f589f4807f04f404d800900a21dc40bd803f12ee558c02d89f4807f259c98b4009891e105c00480510ee2115400ccd1f139a37ac04d8c010159002612c83e302f610649418b151192013c004803f0d1e0b1420a8117048601240b3400987be2c92002c019000a5a4434e871121ca05ec030809701aa169ca018943001201a204bc22d21ca1c4434e96912d2e465c7ac84eb0b4e250c034d0152b7e2c82030c5d7091a5a5a00cc005003205ec4388f7d021d006607283a101c20014028845501d6047400c812117325acc09180970b66167c09280f31e3e1bac828865d048a05ec8cb93ff0bb2175c0da80e700c201a40cb41258822234204bc17b2a0e001408e812102460034263855107421964a748097299a001452b80e100a211541e3868f15f2095c65389c501e5025e52b81230742414418e80971975048e1d084430576414200cc0190b4e048ca0140e5800a03942d3940321ae048e31f894314ae196444c8af881cb039408e80e100a21154002800d0aa202440908cfb1a5a28ec1f78c848243014450e411d800a003403c40e581c200140068051006e1d4c22a85ad18ee18ec00086870c7203946a58f511b4d03960028051143a16b4a9e94d10c760034a8d865281c354cc002c051023a001406ed2e504f611546f580eb00ff03745cc400580fe006c0288455000a02fe03c809b161102b66cc809b167100162e68f0f09ce3d3c05f80ad000a060407080e5247219c2070c5cd1e5e12ec19f919080ff01443b884551a3e05ec6f584e71e9e02fc9ff8cdf0baa385c805899f01c229ac03f94252ad213ec2d183dc823b290414187191f5e4a54273939b1c2e0f44303411980a228e43b84115a1c6044e7cc80e6821f00347a7863b2a7a12244a680e680bf3dc402f86a50be9042e13d80dc80df03ac470805b16e9004600880eb176627542098c9320120a1461a8d6900b6341a008ca9500de333c0858011045e52242318d710846119c3c283590c7250bc340410b80de333c8858423240e35c41eb8d0680df03ac087840d021635b40758bb319260e3c03792e51ad1043e0758bb3021e1034ac8828522da35a2087c0eb081a042a086d27109ce533cb38410b84f65642080c2990e464834b6040b5816a275421c8c34816b02d454a800d002203ac5d9827b199e40247c98c93186a036e21181bc816b09ec0758bb30826036a001c003016903f600190b081e3000c39640d980063f7a067c0030f69032e2da84c712723b2c79640ad85760afa054d4b1172901962c194e122da1bec13d80ac807f0d441a2847880030244000803f1b1a0244000803f0152019414140c79afa3e4466b406593d21c240328c3e817b006c597406580ca0b1c1c38a0881530364689409581464f4a01fc0bd015202f401f88f9018e105c2098095013e09c2063c0bd007e031c24a80eb2e12039c13d80cb0ffe23b2065c0bd0ed200fa063c28308321254075945b1f12112c073827b0ffe2ee204ac3e1012902f601f8273081a03ac5de80bd018e35ec20c8a9d2882438c6aa40c79ba202f422593e71b0502f664d80bd0832039a05ec0eb2d9e2ef201fc03f017a031c13989e5139e032c0758c9b177a402413d92e51b06348408140cb81d6326c04080cb0036004a065c0eb002e2ef2063c0eb018e032c5c640c781d603c406380cf01b23262067c0cf0a52235c0c940cf818e402413d92e501ce11946bb89df01021dc43068d53179a13a2063c0fd019e5acc944827b01ce107c06340fd80a2020446b80fe819f03ac07840bd81d602f4141810b019e03c64768fe2819f438c07e80cf0202) (q (ReplayFast.packedGroup 6 0x7e00280010ee6007c6c68039146a3612022c419000900e600280390016035464e401f800a007c6c28413193a0114972404d8832335a022c27b01d640245df4039883e2cba00fc00100060064597800b193a1ad40714019883e0012005c413000b006461f8019153e00e40268d3d000a355ca2393af12b6124c13d94571b09001600c800b000a2a7c01c801f009a08a464e8d8d1a7a01e46c280831b1610445978363008a45b2041c01900f236140058005153e00e400f8229193a363437e8411165e53740ab800280f300640058a9f0072007c6c680710179013600c89e9009a02e4256404d800a007c00c8d8d153e00e40058229193a01346c2807100f1013600c8a9f007238346ab4005803227a400289cf012100e60758019177d007e00c80eb177e001400c89e9153e007c05c88811aae05249c28035892654f4001401f803230fa005c00b19ae006600780af01ae00645228e0d1855006603e80eb000a19cc1cd8019015a2ee200cc0191666039c13d804d0ffd005e9d980e6800b005c005801f19a6335c06e800519aa026c00d8af4800b002c0758b7b14ca51040528004803f007c6be800f1871007e00b80930072327406f801f0d2e30fc7e280030d72472c1558c68803f005c06f8039153e024c64e89e901d62efc0058411165e031c041813d02922c4c6ab95eb003e131469e8c3f129600d444381a1050d037e01c8d85017a00e40498c9d01be03ac5958bbe81bf03ac5df8a9f1aae1044a488b2e8073006406e80d7012600e452a9441191a029663780028073037434b8039287e029201cc01701ba00e4048876701ae037c9338a8c81bf51040078c2a803f104400f84bf0222058413340dd8016003c0c840d781d6003c5aa409381d6024c516822f2b2a0002049d6cf2012024c9728d85050a02f2049c0e7003200de6fb80028033003c057401781d6005c00c8037177a2a7464d8d8d28823554804827b01ce024ca06919e806f000400c8037001603ac5bd8a6519ae51043b38069015a335403ec00f05f100de00b801900fa29540008429003600dc50d407d800208bcaca948900362bb200cc0191afa01444b74019803235dc17c8d7c803303ac0398c39003235f200bc0d7002e30f40058bfb1872522403e40d7948a005e0078017153d00de005920714c9005e0078017006e01e62088b2e806f002c66b94891af9005e0078d8c8017005c00580910ece00dc03c4017882e005a06ac0eb24f22efa00bcb2f081a32740758bbf002e49e46c24017802e327203cc079187d032639083b480f301e405780c90536039a064c0af0016024422a8195096a000a056c04d0ed901e60578003015a02040ca874d0d2e12d4255827b01ea0b7403c40af85f230ea056c00b08aa0242052c9230079027e9f38002809b0134001407d88222b7203cca4515ba516460e406f81d62d6202fcfb50df60d5c00140078d7e001a02cd00900d501566588caf0dfa32b2001c05900aa000c075800f00be01ba02cc00300aa003c4f6405580aa000c04f800f00050156001800f01d61a9c02a803900dd0156075800300aa1a9c03f806e80ab0154001827301d61a9c5a7806f181e0094972827b2c262b5ca448065147e302403e87fe80ab000c35380eb00de002c5fa400380aa029453f8079000603246994003814a29fc0018059198209cc20f80af203d029605680d51a66016405240d581aa34ac14180a10159035602c8cc1000609cc06a8d1d29120f2206ac0ad071e4ec468386dd050607441d9813d022233e473985f3144a344a056cc830eba0164660800304e601c4a448d1d182e0eb4a9b80fa80b310545cb841914fe02b468381491ef20162056c415172e10344028c8280f3104c641400381aa10340758b970006003403c80d7160e0a1406e8a7f29220edc4468d06800703542088c17000629041414003960e330468e80dd14fe02b468980eb172e269c699863d01f608bc1428f930d020edc1d8842d0856051409f87590eaa0e4423386b30eee000c07840dd8826035206bc41101ab0f240758c83182e03545cb927900f1035635380d4815b0154056841300362c1c06b8079050a445206bc0ad13563f8c0d940ad982e02b435383ad01ab290407d40ad94fe006c583807929220d2c683409f80f204241b74087947a05245a64025810e1a5404f87231b9a13848cd934d091a02b417f8024817f0a8497240ad813e3434b098087801e021c03f80a981d60be4451409f801e017a043c413001e017c20f8d0c810b165cafe8e7480ff003c3e9805f80160642027d0091959008e391846d0f050056655828516e1002e00d848f081a005404f80b300be00549f3800b00be0054054840d0046013c06f80ad0f160204aba8770809f103404f83068017017c00a840d013e013c20c80a9010a002c2b685bd096a01fc9724085881a027c02f8015083203ac08d8117010a2ccc35f873107d255e2042c69500bd013e93b85ab04e1008e011805e802b0054206804f013e273a027cdd1002b003c02f869500be03ac9728291081a0a840278015013e252c3b283ab2aae468a027c0a900be4b94206815f01d61a5c4fd8fe508d631f200ac05f002a0204972827b01d61ffc1cf401580be37ac02f804f25ca0a8420c840d01d60fa4044808504aa0054a68408590b2319a027c04f00bf) (ReplayFast.packedGroup 6 0x194426b954d028202fc27a80331fb9030e03e80eb001e2d62058c0eb285201ca031d00900c502a6871800281375c2c000409784b2025a048d1bd000101f603e800f094d01fe317800080fb003c048807d00fe4a2c14280a907960ec203fc07d0122026c03f80b08123003c04840bd86be589a048c07d01221b54572409181221db43b38ae8812301fc04840299c0621e452f8e730a76165c014407d80fa003c0018871020502c6058807c81732b145bb8b671c022e9a058c00f020e107446e40a9882601f2052cb9b145601dc563406d801e02a403f8227014a02a4122825704b20be44978bff0322000c0368ae10162192ca3040b1a62e313a036c0a904b2029417c822717fe01b423140a9814a02a4037c0030036438c073806f075a0432037c2f900dd02a605480a58496003c001824d01fe3e640128227082627c42318bfe80db10444f840318172056200cca050cfe56040a48ba109f1002e0588aaf019e00c45578019014a32ac0368ce3017a002c00040bd955e02f459f801900da338c80b857b014a472479a84930a7e42f46a440bd80da105c671401980323142018c0a501fa32aa00cc06d19c605ec00c8d97014a32ac6d680bd00023c4c21d8c071ad20cdc01840bd814a32ac067838f14020394557864301e102c603680de814b523c036c0cf00da089c06380bd1ad202c455780c312860292036c0b1155e02f46b4814901de01b2063c0b1155e02f46b4814900362cfc22e8d97051e03ca05ec01901da01b406b8c511c26006c00c80ed00da36b40588aaf07ca0e8405e844f28ee108c222846325ce1ef41138e568187006c59f806d1b52036c90340bd940212b405c8c508163104c036c01908ba27cc65580e1003236b41148aae805302c4237401980323e64063806d051e2abc00c80291a92365c67180eb17a202f400d8f95167e0ef4079889128a502f6063806d155e365c67180c3134636a200cc0eb17a235a400c80bd1ad2107c00cc02901aa2abc209801881ab03ac5e880291a9201b46cb80c719c6025459f40a5a88e124ca9e8eca80db28044e740299402273c50080a501ca01b487185cf23921744974802918c24342036cd69018e03941478aaf01d62f440369356814b029420980eb17a2031c6718d97155e0a3c06a8d69029203cc59f84110149030e06380c281e750dc9e840d5818e0a3c55780eb17a2338c00d91a3167e04f451440a58002031c0758bd119560354557828f014a298409e91a31ad103566cb8a011f32107c7f180d4818f00c42068cab018e365c9408100818f031c2068cab01d62f4420b8b3f01e60354084c1d12346434409e80011c5e06948549166818f352420b8b3f08322abc051840d195603cc6d480eb17a239646cb80c722c235a4280814921da03a4000410181d62f4407ed3f71ad100c60188aae81e703f4079905906ea10dc0d440fd86fe58b4079cda508ba103465580df01d62f445578edf000206944cb8417167d03b607680f3045a3142077c1e3286e03ba079c0f301b7036c62840fb884651da079c0e51b2e3e4c55740f1a76235a2076c45d13e632ac6d680ed1b2e56940d09011019d03b607290fb155d039620c8ce301d62f4407291810cca32aca5580e081cb36b42098cab0832338c0758bd1085203861c7846120120fc4186841f167d006600c8caa81b33b948044019803200c622e80de80332cfc0e88ce3083a00645e88dad071e402401883a308c100663b98b3f07d610745e8838f2012106467189f300321182063cda91a920fac0e880c701b2140479a40d981d62f444328493281a46f2063cda91a92160c00081a501b242f406340d98926036405180c681b34cc40f04031967e35246718427084a108c4fe87830df63ebc6d4931729c200c42c3857f01f900c61b1803081ab2cfc0758bd11b5235a44fe80e1155e104c655838f1ef20ec4b27814304fa10646719207262e08c411584250e82160433d80d90b8a0352070c0eb17a235a433981d102920384147840d195603a40008e210cca36946118dd281c335a40758bd102922cfc6d481dd034203842068cab01d2038e9ab800081c3522467140df8832338a06ec57b2321035e6288c072d1e50fc34e838881ab1ccc67180eb17a20e3c1858363240e0ec42f3842304f6124c628878300621d046a4857b1f4e000c6228dc0819f03ac5e840c399c6030c5579489018f006c59f40c381d62f446cb9281221635a42119207167e107c05ecaaf27ee104465540af9ce60002056c49327090296557828f1f4632aa049cbdf071e32c2022c0a50321007e80f8019861a556a009c0252a55002e0d286a8800b1bf447b4001800a000400f80450016064420f84131815002e007801e8003007c075800b000200640098051187902460078102800300040488455003d024600f805100161b5461d400ba5ca09ec00f80d7021640240058be681071ea406740398d2e4b948e580c322060a440aa401f803603ac5df801f1a7a00e46c28b2f050a0ec41db8759027a1acc24984990bf2355a03cc28500eb5264359404d89261104001403980320014597800b193a01e404880391b1603ac5df838f246210a40264039800a106466b8b2f007236341b1801f00061a5c03a80ed01e901e63b98000807f1a5c86a80f5090e440a01cc9e9000a3f8c0d9803f187d)))) (q (q (ReplayFast.packedGroup 6 0x29201dcfe306ce0e141ac8faf0846118409b4025824e0a140954019803600f408480e70082040c0b281150032002c03889c68033059408a8025024a039c01e81090082040c1b18019000624a47224025807a0424012805f00760454024842902c101260208103007a042490380e6807703ac00c80410206039c01e810911ee01c401d800a808300f40848165022a039c020810101b23e4c0618423037a0122020c019001a002c59589c6803303ac47b804101ce009401e8167022a017c0848229003101060838167022a03ac47b8041288e524413d849302d31b040054167883e0596073816101b3009401e810900be10a423080eb01b223da0b1c22f01e5058620980c2803310440614009801200620afc0092da9002e004800a8127002404940558012015205ac00901690056004801480c30024030401180120042065c0090195014e004805281ef002407b40678012019a02bc00900ad00b6004802c803b002400e415d801228120adc0092b010566004953082af0024272415580125bea0a9c00902a505460048c82829f00244f0414d801226f20a3c0092afd051600489c2828700244814141801223f209fc009113904ee00489d48273002450841378012260209ac00918e104ce0048cdc82630024674412f801234e2096c009184d04ae0048b16824f00245d2412580123532091c009198504860048d40823f00244df411d80122a2208dc009154d04660048ab8822f002450f411580122ad2089c009170904460048b70821f00245af410b80122eca084c00919cd041e0048d6c820700246d741018012366a07fc009180903f60048c3481eb002459140f180122d1a077c009166d03b60048af681cf00245a140e580122d22070c0091199037e0048d9c81b7002462440d7801233aa06ac0091b65034e0048d4e819f002465840c7801235d2061c009195902fe0048c8a8173002457740b1801232ba052c00917e1025e0048c92810f00244b1408380122f7a040c00915cd01f60048c5a80f7002453740778012296a037c0091579018e0048ad080bf00246d8405d801228da02dc009149d013e0048a94808b00246b84041801235b49d78ab4807b006c00480eb11ee2d0c01e800b050a1034027403d8832002420680eb11ee00f427c8f79195900f60048a0b00790096004804519ce0174004802501d623dc55a83eb0082006c0848b42808b006c00480451b5e009455a805b1b3652245a14045808a54e4024405b809254dc02240498012315a022c009195a012402240518cfa0002024c0090092014400d8b4280a300240128ab5045e03ac47b830b01e6522427c805b1b5d012600480eb11ee32b41c7800b003653d45a140459b364a04020c00901d623dc0128ab527ee35b2012c0090832339c5188413001232b44bd8025001203ac47b841f20122d0c5208285001500960048daf240e107c5a1401380122d1c5a186fd169100160048bdf000a02da007c3e102f6578a004c0250012004c007806e8027003c0098045001100fe33280008073553400040338b9e0002012cf990011004e206800f0006004cb0d8008802701f40758b59001202a403e8beb201209ec08940098036004c012874d04f600cc01f8f3f004a0144009874d04f600cc8048be515b60a841488195092600240408697028e55d444184ab037200e201fc013004a1d3413d8195092600cc80483b1076e1d6c0a485e7002600943a682a105220654028814700121834aba806b17fa291a012c0490025002601284550006004c0ca805f00124b94b8184ab012d002601284550026002412680bf00062c4c22d8fb0801300fc004803300261d3413d8051001a4ebc526403f80261d3413d805100be1a5c004803301d6000c4418077008200fc16e806300f60c541b1808680c71d3413d8051275e285a020c063002602fc589800300823ec2031c07700261d3413d8051006603ac03140778026017c05f8b1300063ec40dd80b080db55b4398405f89ae0096009802500bd01260248032804b004c0019103162612acb818697017e37b4012800f17e6004c972827b201200ca02fd2e504f6034c0194009804a00240078c368073290c03b8c1a8013135c00986970066000c9728883220609ec249800915b6306c03b90091486104c5f240178106029a009c07d002630bc03e8013004a2b3c6b54013802e104c009800f004a01f401c89f100be0642009c00f004a01f401c89f10006004c00b8b4119ca21c49038daa8073106400b40138072003c03e80128073003c03e8396802f00e400b918a807300cc0a4801713d601f45244017806601f40018017027a052448640178066005c001860d00fa00e40369547188500e600180330b42510c9c240338066030c075807d034d00ceb0980eb007201cc01980cf01ce09ec06386970186440c2499429014900e601980cf01ce09ec06397030d2e030c3b3802501d600343b681950006124c38284ab014a025c01c8041000203d435893cf05fa466c09e86fb25ba18e4802813b09c501060e295a480731d9c075876d032a124c0208003052202fcb81803908b202e42ed85010a6e1cd442b92dc819f031c4418002818f135c061c025018500ce01280330187003c0758b60806703ac019849b08a900ce061803309ae02c620f8003082600e2019c0b10186) (q (ReplayFast.packedGroup 6 0x106408e40918012003c0758f7900c50196039927901dd001e00d800f00ca024472c80ef010a01940488e590832027c07781210236028c0af8006812303ac3e9807280cb0194007802181d600ec010811280cb1f4c077813300ca002c14289c91e710196050800f8036014c007404b8c3a14e431c8ee6800f03ac34b80bb000d003e00d803b016202fc05c800f009601ac032809100ee51c428380192d5a0292048c41900cb03ac088801b017e00ec02580b1017201ac2c1800f026a522490394e100ee108c37d8091001601940014091826a481c21194f5014a0e34a3b40659f56019408080190c421e22025c0bf003602e40758087007602c404880770206000c14980151c8a0d8c02581348207006c04880eb022205dc04b8077022205749d74091803602e401d80b10832373c09a400f817e006c05c8091001d03ee13d92e50029024601d80af016201ac2c18419026a481ca70842301f5003e0758111003602fc01d80af016202e403580771702124ca448135012202941db816507c210f400a8227001e11e2048c13d012205da07dc6fb007e1e22047c75f011e0f548d340db8a0e508a059c49912122192056c10729ae0002054c01b00a7104c0548e79015a014c006800b013e020402d949101f9014e206809f01520eb473c805300b6036c07f8163010102b60568e7900f902b607d8e9b081a02cc07d83a101520eb408180ad01520edc05980f3015102b620680b301f60e8405483ad013e006408192f300162e4c979800b076e09ec1d9875514460c4416e830d015a108c8e6846101ad02b69e581a103c21b04056804e8207027c0a6817b07ca565c90340fb8102027c054805b01f6027c07e9491001503ee1d680531bf503ce13d828502e503360978149023902ce73c8080815303ac206809f0226009c31c810b00ba018c08783a1015202dca448363240e4c5c039842301e63e6c0d081d51c124f2a054c09f004e18e4085805d0152089c1178073001a03cc00589431f36170c09381d3291902a607d8462813f000cb0d91a301d63c3c2e68f4f044202a422984e71f32002c871801b007604a40c181851eb646aca688bad09f615ec2ce8dd9092604948008637013e157a054c5cd0152468c5ad8f4f030a3fd40c384e72c36006c08694cf05b61e3c726840d17a902a68d180a90d2a17343b2838d027a03ac32183b3028502a607580a90286190a054c01b0152038432140a99656002a042d279001500861f580b700c60d8c0018d0d0032043cade827b0181005e00b80b700c6020c0108e010225008603183eb0092020c042807301520084085408587d6018c024802b021d005e03183eb0286005c04280b30225021603183eb002e196c05b81151baa387400c402980c60fac00b80b7028600a431c87810f0a1bec1aa8103083202140899151019900a6599806307d6005c0578143020205842808e3f1cb21084014810e82c31874057404d810614b4026800d02f2040c20981610ef21bec20c944d0225058600d816100c505f6031877b02c31d540b08c0b003105e621181791e82044a0bcc0270852104c088417780ee052404b4025824e00941d8417581d6044a0b9d16d0015059e01880028203170c00880f481ef010c00080f70202222a04dc1a1013505967bc80b9017e522c03b415d84f603ac9c2849328ae002c24c802480ab4b9402b4005800a004c142805480133964995841901d6105c0ae840d02ce059400c8049001200341be800a82cf059c2068419029201dc09f932b01d6105c0ae805302d749e421c800a82cb1064075932b02c9059e206932b083203ac20b815d0216013c0b58359012e059c0eb831b02e309ec0b7c28502db4b940054167883203ac995841702ba265c0b3416b81d64cac0858419081a025c1c783f50846105c0ae923102cf00640b2c02b00a5015600c80132b7a015204fc09f18c1058600586930d6648c400a4125999a5a4400c86930d6652e40124109a416006203fc63900fd00ce01985f2809b0034005804d02a9040e0139469022501260028048804f009c0848125020602da092c027024a119c1ac90550005049601382272052000a08ac6fb29fa1e1a084c2270d11040e00d931700c5009e02e80730212044408a8125273204f40b080d10076020c013863d296e187c60a810a804f009c021807e804f040c013416180e6017400d948900c5049602e80730036018c4438126822b068408a80430001045600d806300ba01cc1178115262e02da08ac05d045e00ec0418b1f1ec9042602e8073045e006c03181092b2a020a084c3eb00e608bc01d8017016e049cb028363073a0fb444340018c620002083c6350001040e28e80008203198c00040f78cce0002079c6510001027e0e28000811f177400040438baa0002017c0f92031005e00b830b1a190086088802100020cdc02040218616147434e808f1236008401782750a09005e04f86fb000a005c9b2810e802f027c05b80190e021bfc185815b022201cc296814102260d8c18a83170086481ca449317084e08c400b409f8616056c00c94f7013e002a024c049021d039ea32800a8093044400c808301b2044c0ad81430872012206cd5ff08521d5491840c3807606ca038c1270242047409180f701e5017e08b822f01d90126a7b800a8083106402e403d871e) (ReplayFast.packedGroup 6 0x556a009c01300420056000809902ce0032009c01b003203ac00a80210826007c000801305ca012401280d702e23ce2012c00d002a007c37e80d9026e0094348869300da002a012c015003e1bf47544013803200840008013003e005401080e501da03ac031897d0826007402194970a0201fc3be402380320b940a3901f01d9005607584130042021c0068111083e02e40118015004a054403585a106e1008e043869500d90086209801f03a2008409a841f01d6025c3b980b906c604442969207262e03ec10083b7062a0c6c0a5833901f2029c21888130f4d0086011841f0041008e804827b02de003420f800301c200c200fc001082602c420f800101d602dc8048001003e03ac06a800704f6056401b800a803f0004068800102621dcc20980b100ce02c41c7841f2ab6402478b80f0801b104c000807d01fe0294006841f01020b9479c827b06160152006c00d0032402413d801b22da015a008c41f01710036075810e800300ec075801100720004006801f0826043c01d801b00c6020c08880730852007c08581412b2a407c113810504560d6caa380c32702002c0be85ed0bc61904023827f0115007e039801b0106017402990fb02210036006801f201200341f5803b029e006c01c90b908c20c34040401f9ef204f49f68002801b0034209808702ce0292006c01b00a6004404b944700ed000601c80eb00760004063810b001a03d42088097083e008a006c00101d6042c006800b002201e2000c039002203ac01d8001010602a40888429003e049c2d3803b01060444214801b001a05f431c9561004d007e01d801b01060034026863902f90006006800b002200ec0168001288e40240378285083e0392000c039005a0fac33980110e6610a401e904d034200040a4801f006500062f593cf0b821d4ca828000807b003400586730e660744804828500670e3caca901f209a556c08281fd065e0da44068234805b00340058011005a104c20f80b9001a00ca016c01101d6511c03a8077050a104401640398072003400580a9026a03ac089806927ee402403d8285006900e6054813501d6044c01c800b01fe402413d82852e0a03b201cc0eb0152044c00880690076035c09b803d0ea6170c01f939d00f6030c0188705029e541401c403f80d217849c2403d802201a42f385eb2ac604f404490b701fd00ce03c800a802303ac0088113006603b4208813500ca00440198035883e03b2019c01101d6044c2498033082604d401e9008806703ac0088113061601a403d93f700a604d2008c49301d6004420980330216107c07a8097010a02d43604033892600cc001803509324924005403581d6318c09340338022107c07580110066104c01f803500b100fe07580110066124c13d86c10016000c142887101dd00ce01980e102ce0202019c413092600cc01ec27b050a05a2019c03b004b19cc1d8838d0eaa024c01e83e5233a3ea4211958305660ebca0780f68023006c0128035092600440198002802300ec0298010806703ac019803f00a6318c00f8149012a01c200fc03b00de01dc004838f003d00fe02e8027045e18e434080dd000500ce075807302be3de4029806a804b006c075803b018e013c085822900a6025a011c229009d004605c80ed01de039402f9594801340240bb83b6800f002420b8006801f4fdc08c400781d6027c00381270216018c00880191c3a0024075809f0216003c31c803f1f3606940204011801e0b946e9863923ea00fa003c00f0046004400c800705ca0b8401f8dd2800f001c01181d1001e027c07a8157000603a4021803f28e90046007809f00460e3c00893b101e90046007809f071e00440a48e2f050a032400540238012009401180a2804b002401d84190231008e007809f000e00242c18025009e045c09f83e900a2006401180c51282108c80881a101c6000c519803280a3003c36e95890846024404e40258832002604f80eb001e000c028838f001200946f5812c804b002c00d80248067170c71793cf291a09ec249800b015e381400c40098012004400d80f48013003c0038051201209ec01980090b0602bc0508018815f52e4249849902d1028605080b3001500ce007803300a1027601f878480cb05347bc40619bd6043a028c00f00360082025c41f01e900ce071803f034252ac8084009800600ec004801b01e1002600780eb007602dc1c794f5001637ac03e40078076001c09c89cf01bd001e0048007003200cc05796130016036c20f80eb024e003c7bc809f019900ce075800f00e6402413d816d009603ac039800f20123de40908009000e006434986ad00a200cc20f815e806704f401940518a0e1b84a5c404b81d601cc0079009000e00640739291013e054a004c007001e0fac0758009009604cc077806506c6002ca3280608097003c00c8051017604ac7bc809f027a02bc283810102ae3d1c12681a103f2027402540bb80a202bc00c800f05ca459cac484231e9a3d2c372811f024614242129177262e593c3f9405181d6044c0578019024e141c00783eb02b6018c3728395240d002605d80070012006400780ef01d601cc1c78051246902ee003800901de0484048c0190a0e003c17292511e961d5c37d898a8013003c0758019015e02441728009024e1064618805c8013003c0048f788147))) (q (ReplayFast.packedGroup 4 0xc3998049000211ac087400580020014004800d082e02e2002c30b00a6003c0048097000a4ebc03b400f875a03ec004c00f01fa002407a813b02d60002007c009000a00049fb813f022e05ac00293f700b5002620b8000800700340078005000609ec004400d8002105c02940038002105c029800301d600340008417001e09ec2e48ea700c2002ca2d81550211003e006800120b6000a006c001081a03440588045001e001620c800181d6000405482248003000400f8013000e00340698011000a104c067400581ae107c072801906c60fac01195bd011a09ec075800502d900460098007002900360758027004a104c0098007003e003400c8011003602e407a8063003a0e3c2308463076640241af814b209a02ac85c8021005e49d439d8b86802300940098010801b0094009800d0023107c095400d805a0044005800d26a209ec0608002805b00940254011803e1b7401380250826004c0088127017e0514095897d209a068404780ad27be041a008c6fd002210a4a4b8779144e1df428087550c72026cadd401188260042013c035004b0c2c02980250026048c00f8135004e006437e82e51e961b8c37291d50eb2140431c809b07ed009e0128175026a03cc80440258826007c006836308c210a400180870061008607680bd20e6) (q (ReplayFast.packedGroup 1 0x1c004805302210026014801700150006075800500061ccc00d80630002014c02481110012002c00b810f07c200ac69080ca8013006c075800500c6) (ReplayFast.packedGroup 0 0x4f801b000a000c39980eb0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39380 : (runProg 6 (evenMask 217) (s39380,get4 s39380 0) p39380).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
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
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3906 := (m.poolC true [21] [2, 4] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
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
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  intro h27 h28 h30 h36 h46 h54 h58 h61 h64 h76 h84 h94 h107 h108 h115 h116
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u51 := (R u115 Z2613 115)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u115 (R u107 Z3058 107) 115) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u124 := (R (R (R (R (R Z3118 u108 108) u116 116) u122 122) u123 123) u128 128)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s39380 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3519,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u7 Z713 7),(R Z4688 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u94 Z1481 94),(R Z5439 u27 27),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u107 Z2233 107),Z6823,(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨(R u84 Z183 84),Z4066,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z873,(R Z5001 u36 36),Z873,Z873⟩,⟨(R u1 Z1672 1),(R Z5529 u36 36),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z7000 u28 28),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4307 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1070,(R Z5252 u36 36),Z1070,Z1070⟩,⟨Z1871,(R Z5666 u36 36),Z1871,Z1871⟩,⟨Z2829,(R Z7591 u28 28),Z2829,Z2829⟩⟩,⟨⟨(R u107 Z538 107),(R Z4464 u124 124),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1224,Z5348,Z1224,Z1224⟩,⟨Z2038,Z5824,Z2038,Z2038⟩,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3641,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z749 71),Z4936,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u94 Z1547 94),(R Z5458 u27 27),(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6885,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩⟩,⟨⟨Z264,Z4191,Z264,Z264⟩,⟨(R u84 Z906 84),Z5036,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1735 u36 36),Z5568,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u121 (R u115 Z2548 115) 121),(R Z7238 u28 28),(R u121 (R u115 Z2548 115) 121),(R u121 (R u115 Z2548 115) 121)⟩⟩,⟨⟨Z387,(R Z4339 u27 27),Z387,Z387⟩,⟨(R u94 Z1107 94),Z5273,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z1914,(R Z5694 u36 36),Z1914,Z1914⟩,⟨Z2860,(R (R Z7693 u28 28) u108 108),Z2860,Z2860⟩⟩,⟨⟨Z599,(R Z4498 u36 36),Z599,Z599⟩,⟨(R u121 Z1274 121),Z5369,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2067,(R Z5852 u124 124),Z2067,Z2067⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3725,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z788,(R Z4955 u27 27),Z788,Z788⟩,⟨Z1589,(R Z5487 u27 27),Z1589,Z1589⟩,⟨Z2409,Z6901,Z2409,Z2409⟩⟩,⟨⟨(R u7 Z304 7),Z4232,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z999 84),Z5195,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1756,(R (R Z5596 u36 36) u124 124),Z1756,Z1756⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z7338,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩⟩,⟨⟨Z447,(R Z4368 u27 27),Z447,Z447⟩,⟨(R u7 Z1149 7),Z5302,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1954,(R Z5736 u124 124),Z1954,Z1954⟩,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨Z638,(R Z4547 u124 124),Z638,Z638⟩,⟨Z1328,Z5396,Z1328,Z1328⟩,⟨Z2083,Z6720,Z2083,Z2083⟩,Z3413⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3818,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u1 Z814 1),Z4980,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5509 u36 36),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2437,(R Z6957 u116 116),Z2437,Z2437⟩⟩,⟨⟨(R u71 Z324 71),Z4264,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1028,(R Z5216 u27 27),Z1028,Z1028⟩,⟨(R u115 Z1794 115),Z5640,(R u115 Z1794 115),(R u115 Z1794 115)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7503,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4415 u124 124),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1196,(R Z5326 u27 27),Z1196,Z1196⟩,⟨(R u7 Z1995 7),(R Z5772 u124 124),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2962 121)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z4636,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u84 Z1425 84),(R Z5418 u27 27),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2140,Z6772,Z2140,Z2140⟩,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3546,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z720 7),Z4712,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1490,(R (R Z5443 u27 27) u36 36),Z1490,Z1490⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),Z6838,(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),(R Z4076 u36 36),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R Z885 u20 20),(R Z5010 u124 124),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1694 65),Z5539,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),(R Z7064 u108 108),(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4313 u27 27),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1075,(R Z5257 u36 36),Z1075,Z1075⟩,⟨Z1885,(R Z5671 u36 36),Z1885,Z1885⟩,⟨(R Z2847 u51 51),(R (R Z7595 u28 28) u116 116),(R Z2847 u51 51),(R Z2847 u51 51)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4471 u36 36),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1228,(R Z5352 u36 36),Z1228,Z1228⟩,⟨Z2050,Z5832,Z2050,Z2050⟩,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3647,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z761,Z4941,Z761,Z761⟩,⟨Z1557,(R Z5463 u27 27),Z1557,Z1557⟩,⟨Z2334,Z6889,Z2334,Z2334⟩⟩,⟨⟨Z270,Z4200,Z270,Z270⟩,⟨(R (R Z940 u20 20) u51 51),Z5041,(R (R Z940 u20 20) u51 51),(R (R Z940 u20 20) u51 51)⟩,⟨Z1740,Z5574,Z1740,Z1740⟩,⟨Z2564,Z7298,Z2564,Z2564⟩⟩,⟨⟨(R u65 Z415 65),(R Z4344 u27 27),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u94 Z1119 94),Z5286,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z1922,(R Z5702 u36 36),Z1922,Z1922⟩,⟨Z2865,(R (R Z7739 u28 28) u116 116),Z2865,Z2865⟩⟩,⟨⟨Z618,(R (R Z4506 u36 36) u124 124),Z618,Z618⟩,⟨(R u121 Z1280 121),Z5374,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2071,(R Z5860 u124 124),Z2071,Z2071⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3732,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u76 Z795 76),(R Z4960 u27 27),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1594,(R (R Z5492 u27 27) u124 124),Z1594,Z1594⟩,⟨(R Z2423 u43 43),Z6920,(R Z2423 u43 43),(R Z2423 u43 43)⟩⟩,⟨⟨(R u7 Z309 7),Z4244,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1007 84),Z5201,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1760,Z5611,Z1760,Z1760⟩,⟨(R u115 Z2658 115),(R Z7356 u28 28),(R u115 Z2658 115),(R u115 Z2658 115)⟩⟩,⟨⟨Z459,(R Z4374 u36 36),Z459,Z459⟩,⟨(R u71 Z1165 71),(R Z5312 u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z1973 u118 118),(R Z5741 u124 124),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,⟨⟨Z647,Z4565,Z647,Z647⟩,⟨Z1373,(R Z5401 u124 124),Z1373,Z1373⟩,⟨(R u57 Z2100 57),Z6728,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3420⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3825,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z843 65),Z4985,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u94 Z1633 94),Z5514,(R u94 Z1633 94),(R u94 Z1633 94)⟩,⟨Z2441,Z6973,Z2441,Z2441⟩⟩,⟨⟨(R u71 Z328 71),Z4282,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1041,(R Z5221 u27 27),Z1041,Z1041⟩,⟨(R u115 (R u107 Z1805 107) 115),(R Z5650 u124 124),(R u115 (R u107 Z1805 107) 115),(R u115 (R u107 Z1805 107) 115)⟩,⟨Z2757,Z7516,Z2757,Z2757⟩⟩,⟨⟨Z493,(R Z4421 u36 36),Z493,Z493⟩,⟨(R Z1205 u20 20),Z5330,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2010 71),(R Z5777 u124 124),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3079⟩,⟨⟨(R u94 Z681 94),(R Z4644 u124 124),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z5424 u27 27),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6795,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3551,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z733 71),(R Z4724 u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R (R Z5448 u27 27) u36 36),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R (R (R Z2264 u12 12) u36 36) u43 43),(R (R Z6846 u28 28) u116 116),(R (R (R Z2264 u12 12) u36 36) u43 43),(R (R (R Z2264 u12 12) u36 36) u43 43)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4096,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z894 84),Z5015,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1704 65),Z5545,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2507,(R Z7159 u108 108),Z2507,Z2507⟩⟩,⟨⟨(R u71 Z364 71),(R Z4320 u27 27),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1082,Z5262,Z1082,Z1082⟩,⟨Z1897,(R Z5684 u36 36),Z1897,Z1897⟩,⟨(R u115 Z2852 115),(R Z7639 u108 108),(R u115 Z2852 115),(R u115 Z2852 115)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4476 u36 36),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u57 Z1244 57),(R Z5357 u36 36),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2054,(R Z5837 u124 124),Z2054,Z2054⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3663,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z778,Z4946,Z778,Z778⟩,⟨(R Z1579 u27 27),(R Z5469 u27 27),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6893,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩⟩,⟨⟨Z288,(R Z4208 u36 36),Z288,Z288⟩,⟨(R u115 (R u84 Z947 84) 115),Z5046,(R u115 (R u84 Z947 84) 115),(R u115 (R u84 Z947 84) 115)⟩,⟨Z1746,(R Z5586 u124 124),Z1746,Z1746⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z7314,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4354 u27 27),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1135 7),Z5291,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1928,(R Z5706 u36 36),Z1928,Z1928⟩,⟨Z2875,(R Z7754 u28 28),Z2875,Z2875⟩⟩,⟨⟨Z625,Z4516,Z625,Z625⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5379,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2075,(R Z5871 u124 124),Z2075,Z2075⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3754,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z799,(R Z4965 u27 27),Z799,Z799⟩,⟨Z1600,(R (R Z5497 u27 27) u124 124),Z1600,Z1600⟩,⟨(R u107 Z2428 107),(R Z6928 u108 108),(R u107 Z2428 107),(R u107 Z2428 107)⟩⟩,⟨⟨(R u7 Z315 7),Z4252,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1017 84),(R Z5206 u124 124),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1764,Z5616,Z1764,Z1764⟩,⟨(R (R (R u115 Z2664 115) u116 116) u123 123),Z7377,(R (R (R u115 Z2664 115) u116 116) u123 123),(R (R (R u115 Z2664 115) u116 116) u123 123)⟩⟩,⟨⟨(R u76 Z467 76),Z4391,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u71 Z1172 71),(R Z5316 u27 27),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1977,Z5761,Z1977,Z1977⟩,(R u57 Z2939 57)⟩,⟨⟨Z652,Z4580,Z652,Z652⟩,⟨Z1384,(R Z5406 u124 124),Z1384,Z1384⟩,⟨(R u121 Z2117 121),Z6756,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3427⟩⟩,⟨⟨⟨Z141,Z3906,Z141,Z141⟩,⟨(R u65 Z851 65),Z4990,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1638,(R Z5519 u124 124),Z1638,Z1638⟩,⟨Z2451,Z6986,Z2451,Z2451⟩⟩,⟨⟨(R u71 Z332 71),Z4288,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1049,(R Z5235 u36 36),Z1049,Z1049⟩,⟨Z1851,(R Z5656 u36 36),Z1851,Z1851⟩,⟨(R (R Z2766 u118 118) u125 125),(R (R Z7529 u28 28) u116 116),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R (R (R Z518 u12 12) u27 27) u43 43),Z4432,(R (R (R Z518 u12 12) u27 27) u43 43),(R (R (R Z518 u12 12) u27 27) u43 43)⟩,⟨(R u84 Z1213 84),(R Z5338 u124 124),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u71 Z2018 71),(R Z5786 u124 124),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z689,Z4652,Z689,Z689⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R Z5429 u27 27) u124 124),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z6805,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3632,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z742 71),(R Z4925 u36 36),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 (R u94 Z1542 94) 126),(R (R Z5453 u27 27) u36 36),(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,⟨Z2295,Z6863,Z2295,Z2295⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4114 u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z902 84),Z5030,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1729,Z5560,Z1729,Z1729⟩,⟨(R u121 Z2541 121),Z7182,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4328 u27 27),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5267,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1902,(R Z5689 u36 36),Z1902,Z1902⟩,⟨(R u115 Z2856 115),(R (R Z7650 u28 28) u116 116),(R u115 Z2856 115),(R u115 Z2856 115)⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),(R Z4488 u36 36),(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨(R u121 Z1265 121),(R Z5362 u36 36),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2059,Z5842,Z2059,Z2059⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3691,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z782,Z4951,Z782,Z782⟩,⟨Z1584,(R Z5481 u27 27),Z1584,Z1584⟩,⟨Z2401,(R Z6897 u108 108),Z2401,Z2401⟩⟩,⟨⟨Z297,Z4216,Z297,Z297⟩,⟨(R u115 Z958 115),(R Z5054 u124 124),(R u115 Z958 115),(R u115 Z958 115)⟩,⟨Z1752,(R Z5591 u36 36),Z1752,Z1752⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z7333 u28 28),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4360 u27 27),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1143 7),Z5297,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z5715 u124 124),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,Z2888⟩,⟨⟨Z631,Z4540,Z631,Z631⟩,⟨(R u94 Z1319 94),Z5391,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2079,Z6715,Z2079,Z2079⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3794,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u76 Z803 76),Z4976,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1604,(R Z5505 u27 27),Z1604,Z1604⟩,⟨(R u107 Z2432 107),Z6937,(R u107 Z2432 107),(R u107 Z2432 107)⟩⟩,⟨⟨(R u71 Z319 71),Z4258,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5211 u27 27),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R (R Z1789 u36 36) u43 43) u51 51),Z5631,(R (R (R Z1789 u36 36) u43 43) u51 51),(R (R (R Z1789 u36 36) u43 43) u51 51)⟩,⟨(R (R (R Z2691 u20 20) u36 36) u51 51),(R (R Z7451 u28 28) u116 116),(R (R (R Z2691 u20 20) u36 36) u51 51),(R (R (R Z2691 u20 20) u36 36) u51 51)⟩⟩,⟨⟨(R u76 Z477 76),Z4408,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1182,(R Z5321 u27 27),Z1182,Z1182⟩,⟨(R u7 Z1987 7),Z5767,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z2946 57)⟩,⟨⟨Z663,Z4624,Z663,Z663⟩,⟨(R Z1392 u123 123),Z5414,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6766,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3443⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z4058,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z859,(R Z4995 u36 36),Z859,Z859⟩,⟨(R Z1657 u128 128),(R Z5524 u36 36),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2463,(R Z6995 u28 28),Z2463,Z2463⟩⟩,⟨⟨(R u7 Z336 7),Z4300,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1058,(R Z5247 u36 36),Z1058,Z1058⟩,⟨(R Z1867 u116 116),(R (R Z5661 u36 36) u124 124),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R Z2771 u125 125),Z7587,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u107 (R u76 Z526 76) 107),Z4447,(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨(R u84 Z1220 84),Z5342,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u71 Z2023 71),Z5819,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,⟨⟨(R Z700 u110 110),Z4680,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u94 Z1474 94),(R Z5433 u27 27),(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z6818,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3521,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z714 7),Z4691,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1484,(R Z5440 u27 27),Z1484,Z1484⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),Z6826,(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z4068,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z881,Z5002,Z881,Z881⟩,⟨(R Z1680 u161 161),(R (R Z5530 u36 36) u124 124),(R Z1680 u161 161),(R Z1680 u161 161)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z7025 u116 116),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4308 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1072,(R Z5254 u36 36),Z1072,Z1072⟩,⟨Z1876,(R Z5668 u36 36),Z1876,Z1876⟩,⟨Z2834,(R Z7592 u28 28),Z2834,Z2834⟩⟩,⟨⟨(R u76 Z573 76),Z4467,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u84 Z1225 84),Z5349,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2044,Z5825,Z2044,Z2044⟩,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3642,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z751 71),(R Z4937 u27 27),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1553,(R Z5460 u27 27),Z1553,Z1553⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6886,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩⟩,⟨⟨Z267,Z4192,Z267,Z267⟩,⟨Z910,Z5038,Z910,Z910⟩,⟨(R Z1736 u36 36),Z5569,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u121 Z2550 121),(R Z7251 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4340 u27 27),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1108,(R Z5275 u124 124),Z1108,Z1108⟩,⟨Z1919,(R Z5695 u36 36),Z1919,Z1919⟩,⟨(R u115 Z2862 115),(R (R Z7695 u28 28) u116 116),(R u115 Z2862 115),(R u115 Z2862 115)⟩⟩,⟨⟨Z603,(R Z4500 u36 36),Z603,Z603⟩,⟨(R u121 Z1276 121),Z5370,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2068,Z5857,Z2068,Z2068⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3726,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u76 Z790 76),(R Z4956 u27 27),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1590,(R Z5488 u27 27),Z1590,Z1590⟩,⟨Z2411,(R Z6907 u28 28),Z2411,Z2411⟩⟩,⟨⟨(R u7 Z305 7),Z4237,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1001 84),(R Z5196 u36 36),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1757,(R Z5606 u124 124),Z1757,Z1757⟩,⟨(R u115 Z2651 115),(R Z7341 u116 116),(R u115 Z2651 115),(R u115 Z2651 115)⟩⟩,⟨⟨Z450,Z4370,Z450,Z450⟩,⟨(R u71 Z1158 71),(R Z5308 u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1957,Z5737,Z1957,Z1957⟩,(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,⟨⟨Z641,(R Z4548 u124 124),Z641,Z641⟩,⟨(R u94 Z1331 94),Z5397,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u57 Z2089 57),(R Z6721 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3415⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3822,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u1 Z817 1),Z4981,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5510,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u107 Z2438 107),(R Z6961 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4268 u36 36),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1030,(R Z5218 u27 27),Z1030,Z1030⟩,⟨(R u107 Z1796 107),(R Z5641 u124 124),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7506,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u76 Z482 76),(R Z4416 u124 124),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1197,Z5327,Z1197,Z1197⟩,⟨(R u7 Z1996 7),Z5773,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2963 121)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z4638,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u76 Z1426 76),(R (R Z5419 u27 27) u36 36),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2145,(R Z6775 u108 108),Z2145,Z2145⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3547,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u7 Z722 7),(R Z4716 u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1499 u125 125),(R (R Z5444 u27 27) u36 36),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z6841 u28 28),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩⟩,⟨⟨Z194,Z4080,Z194,Z194⟩,⟨(R Z887 u20 20),Z5011,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1695 65),(R Z5540 u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2504 u110 110) u128 128),Z7073,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4315 u27 27),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1076,Z5258,Z1076,Z1076⟩,⟨Z1888,(R Z5680 u36 36),Z1888,Z1888⟩,⟨(R Z2848 u51 51),(R Z7596 u28 28),(R Z2848 u51 51),(R Z2848 u51 51)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4472 u36 36),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1232,(R Z5353 u36 36),Z1232,Z1232⟩,⟨(R Z2051 u36 36),(R Z5833 u124 124),(R Z2051 u36 36),(R Z2051 u36 36)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3649,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z768,Z4942,Z768,Z768⟩,⟨Z1562,(R Z5465 u27 27),Z1562,Z1562⟩,⟨Z2336,Z6890,Z2336,Z2336⟩⟩,⟨⟨Z271,Z4203,Z271,Z271⟩,⟨(R (R (R Z941 u20 20) u27 27) u51 51),Z5043,(R (R (R Z941 u20 20) u27 27) u51 51),(R (R (R Z941 u20 20) u27 27) u51 51)⟩,⟨Z1741,(R Z5575 u124 124),Z1741,Z1741⟩,⟨Z2570,Z7301,Z2570,Z2570⟩⟩,⟨⟨(R u65 Z418 65),(R Z4345 u27 27),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1125 u118 118),Z5288,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1923,(R (R Z5703 u36 36) u124 124),Z1923,Z1923⟩,⟨Z2866,(R Z7742 u28 28),Z2866,Z2866⟩⟩,⟨⟨Z620,(R (R Z4508 u36 36) u124 124),Z620,Z620⟩,⟨Z1282,Z5375,Z1282,Z1282⟩,⟨Z2072,Z5861,Z2072,Z2072⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3750,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u76 Z796 76),(R Z4962 u27 27),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1595,(R Z5493 u27 27),Z1595,Z1595⟩,⟨(R Z2424 u43 43),(R Z6922 u28 28),(R Z2424 u43 43),(R Z2424 u43 43)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4247 u124 124),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u84 Z1008 84),Z5202,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1761,Z5613,Z1761,Z1761⟩,⟨(R (R (R u115 Z2660 115) u116 116) u123 123),(R (R Z7358 u28 28) u108 108),(R (R (R u115 Z2660 115) u116 116) u123 123),(R (R (R u115 Z2660 115) u116 116) u123 123)⟩⟩,⟨⟨Z460,(R Z4376 u36 36),Z460,Z460⟩,⟨(R u71 Z1167 71),(R Z5313 u27 27),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5742,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R (R Z2927 u116 116) u118 118)⟩,⟨⟨Z649,Z4567,Z649,Z649⟩,⟨Z1375,Z5402,Z1375,Z1375⟩,⟨(R u57 Z2102 57),Z6730,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3422⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3854,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z845 65),Z4987,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u94 Z1634 94),Z5515,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2443,Z6976,Z2443,Z2443⟩⟩,⟨⟨(R u71 Z329 71),Z4283,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1044,(R Z5223 u36 36),Z1044,Z1044⟩,⟨(R u115 (R u107 Z1808 107) 115),(R Z5652 u124 124),(R u115 (R u107 Z1808 107) 115),(R u115 (R u107 Z1808 107) 115)⟩,⟨Z2758,(R Z7518 u108 108),Z2758,Z2758⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R Z4422 u36 36),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R Z1207 u20 20),Z5332,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u71 Z2012 71),Z5778,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨Z683,Z4646,Z683,Z683⟩,⟨Z1447,(R Z5425 u27 27),Z1447,Z1447⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6799,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3473⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3606,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z736 71),Z4728,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u126 (R u94 Z1536 94) 126),(R (R Z5450 u27 27) u36 36),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R (R (R Z2266 u12 12) u36 36) u43 43),(R Z6847 u28 28),(R (R (R Z2266 u12 12) u36 36) u43 43),(R (R (R Z2266 u12 12) u36 36) u43 43)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4100,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z897,Z5017,Z897,Z897⟩,⟨Z1712,(R Z5549 u124 124),Z1712,Z1712⟩,⟨(R u57 Z2512 57),Z7176,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4321 u27 27) u36 36),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1088,Z5264,Z1088,Z1088⟩,⟨Z1898,(R (R Z5685 u36 36) u124 124),Z1898,Z1898⟩,⟨Z2853,(R Z7641 u116 116),Z2853,Z2853⟩⟩,⟨⟨(R u76 Z589 76),(R Z4484 u36 36),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u57 Z1245 57),(R Z5359 u36 36),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2055 u36 36),Z5839,(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3665,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z779 u12 12),Z4948,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1580,(R Z5470 u27 27),Z1580,Z1580⟩,⟨(R (R Z2345 u110 110) u125 125),Z6894,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩⟩,⟨⟨Z294,Z4210,Z294,Z294⟩,⟨(R u84 Z948 84),Z5051,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1749,(R Z5587 u36 36),Z1749,Z1749⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7320,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4356 u27 27),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1137 7),Z5292,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1931,(R (R Z5707 u36 36) u124 124),Z1931,Z1931⟩,⟨Z2878,(R (R Z7757 u28 28) u116 116),Z2878,Z2878⟩⟩,⟨⟨Z626,Z4524,Z626,Z626⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5380 u124 124),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2076,(R Z5872 u124 124),Z2076,Z2076⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3756,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z800,(R Z4967 u36 36),Z800,Z800⟩,⟨Z1601,(R Z5498 u27 27),Z1601,Z1601⟩,⟨Z2429,Z6932,Z2429,Z2429⟩⟩,⟨⟨(R u7 Z316 7),(R Z4253 u27 27),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5207,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1765,Z5625,Z1765,Z1765⟩,⟨(R (R u115 Z2665 115) u123 123),(R Z7413 u28 28),(R (R u115 Z2665 115) u123 123),(R (R u115 Z2665 115) u123 123)⟩⟩,⟨⟨(R u76 Z469 76),Z4392,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u71 Z1174 71),(R Z5317 u27 27),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1981 7),Z5762,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z2940 57)⟩,⟨⟨Z653,(R Z4583 u124 124),Z653,Z653⟩,⟨(R Z1389 u123 123),Z5407,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u121 Z2119 121),Z6758,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3428⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z3914 u27 27),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u65 Z853 65),(R Z4991 u36 36),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1640,Z5520,Z1640,Z1640⟩,⟨Z2454,(R Z6988 u108 108),Z2454,Z2454⟩⟩,⟨⟨(R u71 Z333 71),Z4291,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1051,Z5237,Z1051,Z1051⟩,⟨Z1857,(R Z5657 u36 36),Z1857,Z1857⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7530 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u76 Z522 76),Z4440,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u84 Z1215 84),Z5339,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u71 Z2019 71),Z5787,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3211⟩,⟨⟨(R u94 Z690 94),Z4660,(R u94 Z690 94),(R u94 Z690 94)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5430 u27 27),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),(R Z6808 u28 28),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3633,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z745 71),Z4929,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z5454 u27 27),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2310,Z6866,Z2310,Z2310⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4115 u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z903 84),Z5032,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1731,Z5563,Z1731,Z1731⟩,⟨(R u121 Z2542 121),(R Z7184 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4329 u27 27),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5269,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1903,(R Z5690 u36 36),Z1903,Z1903⟩,⟨(R u115 Z2857 115),(R Z7651 u28 28),(R u115 Z2857 115),(R u115 Z2857 115)⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R Z4489 u36 36),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨(R u121 Z1268 121),Z5363,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2061,(R Z5848 u124 124),Z2061,Z2061⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3692,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z783 u12 12),(R Z4952 u27 27),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1585,(R Z5482 u27 27),Z1585,Z1585⟩,⟨Z2403,Z6898,Z2403,Z2403⟩⟩,⟨⟨Z298,Z4224,Z298,Z298⟩,⟨(R u115 Z961 115),Z5055,(R u115 Z961 115),(R u115 Z961 115)⟩,⟨Z1753,(R Z5592 u36 36),Z1753,Z1753⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z7335,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩⟩,⟨⟨Z436,(R (R Z4364 u27 27) u124 124),Z436,Z436⟩,⟨(R u7 Z1145 7),Z5299,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z5716,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,Z2897⟩,⟨⟨Z632,Z4542,Z632,Z632⟩,⟨(R u94 Z1320 94),Z5393,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2080,Z6717,Z2080,Z2080⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3795,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z804,(R Z4977 u124 124),Z804,Z804⟩,⟨Z1605,(R (R Z5506 u27 27) u124 124),Z1605,Z1605⟩,⟨(R u107 Z2433 107),(R Z6949 u28 28),(R u107 Z2433 107),(R u107 Z2433 107)⟩⟩,⟨⟨(R u71 Z320 71),Z4260,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5212 u27 27),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R (R Z1790 u36 36) u43 43) u51 51),Z5632,(R (R (R Z1790 u36 36) u43 43) u51 51),(R (R (R Z1790 u36 36) u43 43) u51 51)⟩,⟨(R (R Z2692 u20 20) u36 36),(R Z7491 u28 28),(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩⟩,⟨⟨(R u76 Z478 76),Z4412,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1184,(R Z5323 u27 27),Z1184,Z1184⟩,⟨(R u7 Z1990 7),Z5768,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2947 57)⟩,⟨⟨(R (R Z673 u30 30) u142 142),Z4625,(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,⟨(R Z1393 u123 123),(R Z5415 u124 124),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u121 Z2126 121),Z6767,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3445⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z4060,(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨Z864,(R Z4996 u36 36),Z864,Z864⟩,⟨Z1659,(R Z5525 u36 36),Z1659,Z1659⟩,⟨Z2472,(R Z6996 u28 28),Z2472,Z2472⟩⟩,⟨⟨(R u7 Z337 7),Z4304,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1060,(R Z5248 u36 36),Z1060,Z1060⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5662 u36 36),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2825,(R Z7588 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),Z4448,(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨(R u84 Z1221 84),Z5344,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2030,Z5820,Z2030,Z2030⟩,(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,⟨⟨Z705,Z4684,Z705,Z705⟩,⟨(R u94 Z1475 94),(R Z5435 u27 27),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R u107 Z2226 107),(R Z6819 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3524,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z716 7),Z4692,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1485,(R (R Z5441 u27 27) u124 124),Z1485,Z1485⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),Z6832,(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩⟩,⟨⟨(R u76 Z185 76),Z4072,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z882,Z5006,Z882,Z882⟩,⟨(R u65 Z1689 65),(R Z5531 u36 36),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2489,(R Z7049 u108 108),Z2489,Z2489⟩⟩,⟨⟨(R u7 Z342 7),Z4311,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1073,(R Z5255 u36 36),Z1073,Z1073⟩,⟨Z1877,(R Z5669 u36 36),Z1877,Z1877⟩,⟨Z2839,(R (R Z7593 u28 28) u108 108),Z2839,Z2839⟩⟩,⟨⟨(R u76 Z574 76),Z4468,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u84 Z1226 84),(R Z5350 u124 124),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2045,(R Z5826 u124 124),Z2045,Z2045⟩,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3644,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z754,Z4938,Z754,Z754⟩,⟨Z1555,(R Z5461 u27 27),Z1555,Z1555⟩,⟨(R (R Z2321 u61 61) u173 173),Z6887,(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩⟩,⟨⟨Z268,(R Z4195 u27 27),Z268,Z268⟩,⟨Z915,Z5039,Z915,Z915⟩,⟨(R Z1738 u36 36),(R Z5570 u124 124),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u121 Z2551 121),(R Z7254 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4341 u27 27),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1114,Z5276,Z1114,Z1114⟩,⟨Z1920,(R (R Z5696 u36 36) u124 124),Z1920,Z1920⟩,⟨(R u115 Z2863 115),(R Z7696 u28 28),(R u115 Z2863 115),(R u115 Z2863 115)⟩⟩,⟨⟨Z609,(R Z4504 u36 36),Z609,Z609⟩,⟨(R u121 Z1277 121),(R Z5371 u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2069,(R Z5858 u124 124),Z2069,Z2069⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3727,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u76 Z791 76),(R Z4958 u27 27),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1591,(R Z5490 u27 27),Z1591,Z1591⟩,⟨Z2415,Z6917,Z2415,Z2415⟩⟩,⟨⟨(R u7 Z306 7),Z4239,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1002 84),Z5197,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1758,Z5609,Z1758,Z1758⟩,⟨(R u115 Z2652 115),(R Z7353 u28 28),(R u115 Z2652 115),(R u115 Z2652 115)⟩⟩,⟨⟨Z457,Z4371,Z457,Z457⟩,⟨(R u71 Z1161 71),Z5309,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1963,Z5739,Z1963,Z1963⟩,Z2914⟩,⟨⟨Z644,Z4552,Z644,Z644⟩,⟨(R Z1338 u122 122),Z5399,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u57 Z2091 57),Z6725,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3417⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3823,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u1 Z823 1),Z4983,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5511,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u107 Z2439 107),Z6971,(R u107 Z2439 107),(R u107 Z2439 107)⟩⟩,⟨⟨(R u71 Z326 71),Z4272,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1032,(R Z5219 u27 27),Z1032,Z1032⟩,⟨(R u115 Z1797 115),Z5642,(R u115 Z1797 115),(R u115 Z1797 115)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z7508 u108 108),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z484,Z4419,Z484,Z484⟩,⟨Z1202,(R Z5328 u36 36),Z1202,Z1202⟩,⟨(R u7 Z1997 7),Z5775,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z679,Z4640,Z679,Z679⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z5421 u27 27),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2151,(R Z6789 u108 108),Z2151,Z2151⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3548,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z723 7),Z4719,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 (R u94 Z1530 94) 126),(R (R Z5446 u27 27) u36 36),(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨Z2254,(R Z6842 u28 28),Z2254,Z2254⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4084,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z891 84),Z5013,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1698 65),Z5543,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2505 u108 108) u128 128),(R Z7097 u28 28),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4316 u27 27),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1077,Z5260,Z1077,Z1077⟩,⟨Z1893,(R Z5681 u36 36),Z1893,Z1893⟩,⟨Z2849,(R Z7633 u28 28),Z2849,Z2849⟩⟩,⟨⟨(R u76 Z580 76),(R Z4473 u36 36),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1235,(R Z5355 u36 36),Z1235,Z1235⟩,⟨(R Z2052 u36 36),(R Z5835 u124 124),(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3651,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z773,Z4944,Z773,Z773⟩,⟨Z1563,(R Z5466 u27 27),Z1563,Z1563⟩,⟨Z2339,(R Z6891 u28 28),Z2339,Z2339⟩⟩,⟨⟨Z272,Z4204,Z272,Z272⟩,⟨(R (R (R Z942 u20 20) u27 27) u51 51),Z5044,(R (R (R Z942 u20 20) u27 27) u51 51),(R (R (R Z942 u20 20) u27 27) u51 51)⟩,⟨Z1743,(R Z5582 u124 124),Z1743,Z1743⟩,⟨Z2576,(R Z7303 u108 108),Z2576,Z2576⟩⟩,⟨⟨(R u65 Z421 65),(R Z4347 u27 27),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1129,Z5289,Z1129,Z1129⟩,⟨Z1924,(R Z5704 u36 36),Z1924,Z1924⟩,⟨(R u115 Z2868 115),(R Z7743 u28 28),(R u115 Z2868 115),(R u115 Z2868 115)⟩⟩,⟨⟨Z621,(R Z4510 u36 36),Z621,Z621⟩,⟨Z1288,Z5376,Z1288,Z1288⟩,⟨Z2073,(R Z5862 u124 124),Z2073,Z2073⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3752,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u76 Z797 76),(R Z4963 u27 27),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1597,(R Z5495 u27 27),Z1597,Z1597⟩,⟨Z2425,Z6923,Z2425,Z2425⟩⟩,⟨⟨(R u7 Z312 7),(R Z4248 u124 124),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u84 Z1010 84),Z5204,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1762,Z5614,Z1762,Z1762⟩,⟨(R (R (R u115 Z2661 115) u116 116) u123 123),(R Z7359 u28 28),(R (R (R u115 Z2661 115) u116 116) u123 123),(R (R (R u115 Z2661 115) u116 116) u123 123)⟩⟩,⟨⟨(R Z461 u12 12),Z4380,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u71 Z1169 71),(R Z5314 u27 27),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5748 u124 124),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R (R Z2928 u118 118) u128 128)⟩,⟨⟨Z650,Z4568,Z650,Z650⟩,⟨Z1378,Z5404,Z1378,Z1378⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6748,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3424⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3866,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z847 65),Z4988,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u94 Z1635 94),Z5517,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R u107 Z2444 107),(R Z6978 u108 108),(R u107 Z2444 107),(R u107 Z2444 107)⟩⟩,⟨⟨(R u71 Z330 71),Z4284,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1046,Z5227,Z1046,Z1046⟩,⟨Z1845,(R Z5653 u36 36),Z1845,Z1845⟩,⟨Z2761,(R Z7520 u116 116),Z2761,Z2761⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z4424 u36 36),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R u84 Z1209 84),Z5333,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2013 71),(R Z5784 u124 124),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u94 Z684 94),Z4648,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1461,(R Z5427 u27 27),Z1461,Z1461⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6800,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3609,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z739 71),(R Z4732 u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u126 (R u94 Z1539 94) 126),(R (R Z5451 u27 27) u36 36),(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,⟨(R (R (R Z2267 u12 12) u36 36) u43 43),Z6849,(R (R (R Z2267 u12 12) u36 36) u43 43),(R (R (R Z2267 u12 12) u36 36) u43 43)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4112,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z899,(R Z5019 u124 124),Z899,Z899⟩,⟨Z1718,Z5550,Z1718,Z1718⟩,⟨(R u121 (R u115 Z2535 115) 121),(R Z7178 u28 28),(R u121 (R u115 Z2535 115) 121),(R u121 (R u115 Z2535 115) 121)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4323 u27 27) u36 36),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5265,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1899,(R Z5686 u36 36),Z1899,Z1899⟩,⟨Z2854,(R Z7646 u28 28),Z2854,Z2854⟩⟩,⟨⟨(R u76 Z593 76),(R Z4485 u36 36),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u57 Z1253 57),(R Z5360 u36 36),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2057,Z5840,Z2057,Z2057⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3689,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z780 u12 12),Z4949,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1581,(R (R Z5471 u27 27) u124 124),Z1581,Z1581⟩,⟨(R (R Z2346 u110 110) u125 125),Z6895,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩⟩,⟨⟨Z295,Z4212,Z295,Z295⟩,⟨(R u115 (R u84 Z950 84) 115),(R Z5052 u124 124),(R u115 (R u84 Z950 84) 115),(R u115 (R u84 Z950 84) 115)⟩,⟨Z1750,(R Z5588 u36 36),Z1750,Z1750⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z7322 u28 28),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4358 u27 27),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1139 7),Z5294,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1937,Z5711,Z1937,Z1937⟩,⟨Z2884,(R (R Z7768 u28 28) u116 116),Z2884,Z2884⟩⟩,⟨⟨Z628,Z4528,Z628,Z628⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5381,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2077,Z6713,Z2077,Z2077⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3757,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u76 Z801 76),Z4971,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1602,(R Z5503 u27 27),Z1602,Z1602⟩,⟨Z2430,Z6934,Z2430,Z2430⟩⟩,⟨⟨(R u7 Z317 7),(R Z4255 u27 27),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5209 u27 27),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R Z1787 u36 36) u43 43),Z5626,(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨Z2677,Z7418,Z2677,Z2677⟩⟩,⟨⟨(R u76 Z470 76),Z4396,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u71 Z1175 71),(R Z5319 u27 27),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1984 7),Z5765,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z2941 57)⟩,⟨⟨Z654,(R Z4584 u124 124),Z654,Z654⟩,⟨(R Z1390 u123 123),Z5412,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6761,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3430⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3950,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u65 Z854 65),(R Z4992 u36 36),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u94 Z1644 94),(R Z5521 u36 36),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2459,(R Z6990 u116 116),Z2459,Z2459⟩⟩,⟨⟨Z334,Z4292,Z334,Z334⟩,⟨Z1053,Z5239,Z1053,Z1053⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z5659 u36 36),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7568 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),Z4441,(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨Z1217,(R Z5340 u36 36),Z1217,Z1217⟩,⟨(R u71 Z2021 71),(R Z5788 u124 124),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3231⟩,⟨⟨(R u94 Z692 94),Z4664,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R Z5431 u27 27) u36 36),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2186 u108 108) u122 122),Z6809,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3635,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z746 71),Z4930,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u126 (R u94 Z1545 94) 126),(R Z5456 u27 27),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6868,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩⟩,⟨⟨Z247,(R Z4116 u124 124),Z247,Z247⟩,⟨(R u84 Z904 84),Z5033,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1732,(R Z5564 u124 124),Z1732,Z1732⟩,⟨(R u121 (R u115 Z2544 115) 121),(R Z7217 u28 28),(R u121 (R u115 Z2544 115) 121),(R u121 (R u115 Z2544 115) 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4331 u27 27),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1103,Z5270,Z1103,Z1103⟩,⟨Z1905,(R (R Z5691 u36 36) u124 124),Z1905,Z1905⟩,⟨(R u115 Z2858 115),(R Z7676 u116 116),(R u115 Z2858 115),(R u115 Z2858 115)⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R Z4491 u36 36),(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨(R u121 Z1270 121),Z5366,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2062,(R Z5850 u124 124),Z2062,Z2062⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3694,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z784 u12 12),(R Z4953 u27 27),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1586,(R Z5485 u27 27),Z1586,Z1586⟩,⟨Z2404,(R Z6899 u116 116),Z2404,Z2404⟩⟩,⟨⟨(R u7 Z302 7),Z4227,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z997 84),(R Z5056 u124 124),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1754,(R Z5594 u36 36),Z1754,Z1754⟩,⟨(R (R Z2610 u116 116) u122 122),Z7336,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨Z440,(R Z4365 u27 27),Z440,Z440⟩,⟨(R u7 Z1146 7),Z5300,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z5730 u124 124),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,⟨⟨Z635,Z4544,Z635,Z635⟩,⟨Z1322,Z5394,Z1322,Z1322⟩,⟨Z2081,Z6718,Z2081,Z2081⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3799,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z808,Z4978,Z808,Z808⟩,⟨Z1606,(R Z5507 u27 27),Z1606,Z1606⟩,⟨(R u107 Z2434 107),Z6953,(R u107 Z2434 107),(R u107 Z2434 107)⟩⟩,⟨⟨(R u71 Z321 71),Z4262,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1023,(R Z5214 u27 27),Z1023,Z1023⟩,⟨(R (R Z1791 u43 43) u51 51),(R Z5636 u124 124),(R (R Z1791 u43 43) u51 51),(R (R Z1791 u43 43) u51 51)⟩,⟨Z2719,Z7501,Z2719,Z2719⟩⟩,⟨⟨(R u76 Z479 76),(R Z4413 u124 124),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1186,(R Z5324 u27 27),Z1186,Z1186⟩,⟨(R u7 Z1992 7),Z5770,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z4626,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u84 Z1422 84),Z5416,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u121 Z2128 121),Z6768,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3446⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R Z4063 u27 27),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z869,(R Z4999 u36 36),Z869,Z869⟩,⟨(R u1 Z1663 1),(R Z5526 u36 36),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R Z6997 u28 28) u108 108),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4305 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1064,(R Z5250 u36 36),Z1064,Z1064⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z5664 u36 36),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨Z2827,(R Z7589 u28 28),Z2827,Z2827⟩⟩,⟨⟨(R u107 Z532 107),Z4456,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1222,Z5345,Z1222,Z1222⟩,⟨Z2032,(R Z5821 u124 124),Z2032,Z2032⟩,(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,⟨⟨(R u7 Z707 7),(R Z4685 u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u94 Z1476 94),(R Z5436 u27 27),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u107 Z2228 107),Z6820,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3545,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z719 7),Z4710,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1487,(R Z5442 u27 27),Z1487,Z1487⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),Z6836,(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩⟩,⟨⟨(R u84 Z186 84),(R Z4074 u36 36),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z884,Z5008,Z884,Z884⟩,⟨(R u65 Z1692 65),Z5536,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),Z7059,(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩⟩,⟨⟨(R u7 Z343 7),Z4312,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1074,(R (R Z5256 u36 36) u124 124),Z1074,Z1074⟩,⟨Z1879,(R (R Z5670 u36 36) u124 124),Z1879,Z1879⟩,⟨Z2840,(R Z7594 u28 28),Z2840,Z2840⟩⟩,⟨⟨(R u76 Z575 76),(R Z4469 u36 36),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u84 Z1227 84),Z5351,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2046,Z5827,Z2046,Z2046⟩,(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3645,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z758,(R Z4940 u36 36),Z758,Z758⟩,⟨Z1556,(R (R Z5462 u27 27) u124 124),Z1556,Z1556⟩,⟨Z2332,Z6888,Z2332,Z2332⟩⟩,⟨⟨Z269,(R Z4196 u27 27),Z269,Z269⟩,⟨(R (R Z938 u20 20) u27 27),(R Z5040 u124 124),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1739,Z5571,Z1739,Z1739⟩,⟨Z2560,(R Z7297 u28 28),Z2560,Z2560⟩⟩,⟨⟨(R u1 Z398 1),(R Z4343 u27 27),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u94 Z1116 94),Z5285,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z1921,(R Z5697 u36 36),Z1921,Z1921⟩,⟨(R u115 Z2864 115),(R (R Z7737 u28 28) u108 108),(R u115 Z2864 115),(R u115 Z2864 115)⟩⟩,⟨⟨Z615,(R (R Z4505 u36 36) u124 124),Z615,Z615⟩,⟨(R u121 Z1279 121),Z5372,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2070,Z5859,Z2070,Z2070⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3729,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z794,(R Z4959 u27 27),Z794,Z794⟩,⟨Z1592,(R Z5491 u27 27),Z1592,Z1592⟩,⟨Z2417,Z6919,Z2417,Z2417⟩⟩,⟨⟨(R u7 Z308 7),Z4240,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z1004 84),Z5198,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1759,Z5610,Z1759,Z1759⟩,⟨(R u115 Z2655 115),(R Z7355 u28 28),(R u115 Z2655 115),(R u115 Z2655 115)⟩⟩,⟨⟨Z458,Z4372,Z458,Z458⟩,⟨(R u71 Z1163 71),(R Z5310 u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z1971 u110 110) u118 118),Z5740,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R (R (R Z2925 u116 116) u118 118) u128 128)⟩,⟨⟨Z646,Z4560,Z646,Z646⟩,⟨Z1372,Z5400,Z1372,Z1372⟩,⟨(R u57 Z2093 57),(R Z6727 u108 108),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3418⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3824,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z840 65),Z4984,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5513,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u107 Z2440 107),(R Z6972 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩⟩,⟨⟨(R u71 Z327 71),Z4276,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1038,(R (R Z5220 u27 27) u124 124),Z1038,Z1038⟩,⟨(R u115 (R u107 Z1799 107) 115),(R Z5648 u124 124),(R u115 (R u107 Z1799 107) 115),(R u115 (R u107 Z1799 107) 115)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7510 u116 116),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z491,Z4420,Z491,Z491⟩,⟨(R Z1203 u20 20),Z5329,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2007 71),Z5776,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z3019 57)⟩,⟨⟨Z680,(R Z4643 u124 124),Z680,Z680⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z5423 u27 27),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6794,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3550,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z725 7),Z4720,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R (R Z5447 u27 27) u36 36),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R (R Z2263 u36 36) u43 43),(R Z6845 u28 28),(R (R Z2263 u36 36) u43 43),(R (R Z2263 u36 36) u43 43)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4092,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z892 84),Z5014,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1703 65),Z5544,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R Z7133 u28 28) u108 108),(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4319 u27 27),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1079,Z5261,Z1079,Z1079⟩,⟨Z1894,(R Z5683 u36 36),Z1894,Z1894⟩,⟨(R Z2850 u51 51),Z7637,(R Z2850 u51 51),(R Z2850 u51 51)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4474 u36 36),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u57 Z1242 57),(R Z5356 u36 36),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2053 u36 36),Z5836,(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3661,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z774,Z4945,Z774,Z774⟩,⟨Z1577,(R Z5467 u27 27),Z1577,Z1577⟩,⟨(R (R Z2342 u110 110) u125 125),Z6892,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩⟩,⟨⟨Z286,(R Z4207 u36 36),Z286,Z286⟩,⟨(R u84 Z945 84),(R Z5045 u124 124),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1744,(R Z5584 u124 124),Z1744,Z1744⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z7310 u28 28),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4348 u27 27),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1132 7),(R Z5290 u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1925,(R (R Z5705 u36 36) u124 124),Z1925,Z1925⟩,⟨(R u115 Z2869 115),(R (R Z7746 u28 28) u116 116),(R u115 Z2869 115),(R u115 Z2869 115)⟩⟩,⟨⟨Z624,(R Z4512 u36 36),Z624,Z624⟩,⟨Z1296,Z5378,Z1296,Z1296⟩,⟨Z2074,(R Z5869 u124 124),Z2074,Z2074⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3753,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z798,(R (R Z4964 u27 27) u124 124),Z798,Z798⟩,⟨Z1598,(R Z5496 u27 27),Z1598,Z1598⟩,⟨(R Z2426 u43 43),Z6926,(R Z2426 u43 43),(R Z2426 u43 43)⟩⟩,⟨⟨(R u7 Z314 7),Z4251,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1013 84),Z5205,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1763,(R Z5615 u124 124),Z1763,Z1763⟩,⟨(R (R (R u115 Z2663 115) u116 116) u123 123),(R (R Z7360 u28 28) u116 116),(R (R (R u115 Z2663 115) u116 116) u123 123),(R (R (R u115 Z2663 115) u116 116) u123 123)⟩⟩,⟨⟨(R Z462 u12 12),Z4384,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u71 Z1171 71),(R (R Z5315 u27 27) u36 36),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5752 u124 124),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R (R (R Z2930 u116 116) u118 118) u128 128)⟩,⟨⟨Z651,Z4576,Z651,Z651⟩,⟨Z1379,Z5405,Z1379,Z1379⟩,⟨(R u121 Z2115 121),Z6752,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3425⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3868,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z849 65),(R Z4989 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1637,Z5518,Z1637,Z1637⟩,⟨(R u107 Z2446 107),(R Z6980 u116 116),(R u107 Z2446 107),(R u107 Z2446 107)⟩⟩,⟨⟨(R u71 Z331 71),Z4286,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1047,(R Z5233 u124 124),Z1047,Z1047⟩,⟨Z1848,(R Z5655 u36 36),Z1848,Z1848⟩,⟨Z2764,(R Z7525 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R (R (R Z517 u12 12) u27 27) u43 43),Z4428,(R (R (R Z517 u12 12) u27 27) u43 43),(R (R (R Z517 u12 12) u27 27) u43 43)⟩,⟨Z1212,Z5336,Z1212,Z1212⟩,⟨(R u71 Z2016 71),Z5785,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u94 Z686 94),Z4651,(R u94 Z686 94),(R u94 Z686 94)⟩,⟨Z1464,(R Z5428 u27 27),Z1464,Z1464⟩,⟨Z2171,Z6803,Z2171,Z2171⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3613,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z740 71),(R Z4922 u27 27),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u126 (R u94 Z1541 94) 126),(R (R (R Z5452 u27 27) u36 36) u124 124),(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,⟨(R (R Z2268 u12 12) u36 36),Z6850,(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4113 u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z901 84),Z5020,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1720,Z5559,Z1720,Z1720⟩,⟨(R u121 Z2538 121),Z7179,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4324 u27 27) u36 36),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5266 u124 124),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1900,(R Z5687 u36 36),Z1900,Z1900⟩,⟨Z2855,(R (R Z7648 u28 28) u108 108),Z2855,Z2855⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R Z4486 u36 36),(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨(R u57 Z1254 57),(R (R Z5361 u36 36) u124 124),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2058,(R Z5841 u124 124),Z2058,Z2058⟩,Z3325⟩⟩,⟨⟨⟨Z35,Z3690,Z35,Z35⟩,⟨(R Z781 u12 12),(R Z4950 u124 124),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1583,(R Z5472 u27 27),Z1583,Z1583⟩,⟨(R Z2347 u125 125),Z6896,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨Z296,Z4215,Z296,Z296⟩,⟨(R u115 (R u84 Z952 84) 115),Z5053,(R u115 (R u84 Z952 84) 115),(R u115 (R u84 Z952 84) 115)⟩,⟨Z1751,(R Z5590 u36 36),Z1751,Z1751⟩,⟨Z2596,Z7326,Z2596,Z2596⟩⟩,⟨⟨(R u65 Z430 65),(R Z4359 u27 27),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1141 7),(R Z5296 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z5714,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨Z2885,(R Z7835 u116 116),Z2885,Z2885⟩⟩,⟨⟨Z629,Z4532,Z629,Z629⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5390,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2078,Z6714,Z2078,Z2078⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3793,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u76 Z802 76),Z4972,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1603,(R (R Z5504 u27 27) u124 124),Z1603,Z1603⟩,⟨Z2431,(R Z6936 u28 28),Z2431,Z2431⟩⟩,⟨⟨(R u71 Z318 71),(R Z4256 u27 27),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5210 u27 27) u36 36),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R Z1788 u36 36) u51 51),(R Z5630 u124 124),(R (R Z1788 u36 36) u51 51),(R (R Z1788 u36 36) u51 51)⟩,⟨(R (R (R Z2689 u20 20) u36 36) u51 51),Z7428,(R (R (R Z2689 u20 20) u36 36) u51 51),(R (R (R Z2689 u20 20) u36 36) u51 51)⟩⟩,⟨⟨Z473,Z4400,Z473,Z473⟩,⟨Z1177,(R Z5320 u27 27),Z1177,Z1177⟩,⟨(R u7 Z1986 7),(R Z5766 u124 124),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z2945 57)⟩,⟨⟨Z657,Z4588,Z657,Z657⟩,⟨(R Z1391 u123 123),(R Z5413 u124 124),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6765,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3441⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4056,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u65 Z856 65),(R Z4994 u36 36),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u94 Z1646 94),(R Z5522 u36 36),(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2461,(R Z6993 u28 28),Z2461,Z2461⟩⟩,⟨⟨(R u7 Z335 7),Z4298,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1056,(R Z5245 u124 124),Z1056,Z1056⟩,⟨(R Z1866 u108 108),(R Z5660 u36 36),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7578 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u76 Z525 76),Z4444,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u84 Z1219 84),Z5341,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u71 Z2022 71),Z5817,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨⟨(R u94 Z695 94),(R Z4668 u124 124),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5432 u27 27),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6815,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3637,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z748 71),(R Z4935 u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z5457 u27 27),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6884,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩⟩,⟨⟨Z261,Z4120,Z261,Z261⟩,⟨(R u84 Z905 84),(R Z5034 u124 124),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1734 u36 36),Z5566,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u121 (R u115 Z2547 115) 121),(R Z7228 u28 28),(R u121 (R u115 Z2547 115) 121),(R u121 (R u115 Z2547 115) 121)⟩⟩,⟨⟨Z386,(R Z4332 u27 27),Z386,Z386⟩,⟨Z1105,Z5271,Z1105,Z1105⟩,⟨Z1911,(R Z5692 u36 36),Z1911,Z1911⟩,⟨Z2859,(R Z7691 u28 28),Z2859,Z2859⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),(R Z4492 u36 36),(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨(R u121 Z1271 121),Z5367,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2064,Z5851,Z2064,Z2064⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3696,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u76 Z785 76),(R (R Z4954 u27 27) u36 36),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1588,(R (R Z5486 u27 27) u124 124),Z1588,Z1588⟩,⟨Z2405,Z6900,Z2405,Z2405⟩⟩,⟨⟨(R u7 Z303 7),Z4228,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u84 Z998 84),(R Z5193 u27 27),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1755,(R Z5595 u36 36),Z1755,Z1755⟩,⟨(R (R Z2611 u118 118) u122 122),Z7337,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨Z446,(R Z4367 u27 27),Z446,Z446⟩,⟨(R u7 Z1148 7),(R Z5301 u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1951,Z5735,Z1951,Z1951⟩,(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨⟨Z637,(R Z4545 u124 124),Z637,Z637⟩,⟨(R u94 Z1325 94),(R Z5395 u124 124),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨Z2082,Z6719,Z2082,Z2082⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3800,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z811,(R Z4979 u36 36),Z811,Z811⟩,⟨Z1614,(R (R Z5508 u27 27) u124 124),Z1614,Z1614⟩,⟨Z2435,(R Z6955 u108 108),Z2435,Z2435⟩⟩,⟨⟨(R u71 Z322 71),Z4263,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1024,(R Z5215 u27 27),Z1024,Z1024⟩,⟨(R u107 Z1793 107),Z5637,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2735,(R Z7502 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u76 Z480 76),(R Z4414 u124 124),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1191,(R (R Z5325 u27 27) u124 124),Z1191,Z1191⟩,⟨(R u7 Z1993 7),Z5771,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2961 121)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z4628,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u76 Z1423 76),(R Z5417 u124 124),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2136,(R Z6769 u28 28),Z2136,Z2136⟩,Z3447⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4064 u27 27),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z871,(R (R Z5000 u36 36) u124 124),Z871,Z871⟩,⟨(R u1 Z1666 1),(R Z5528 u36 36),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R Z6999 u28 28) u116 116),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4306 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1067,(R Z5251 u36 36),Z1067,Z1067⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z5665 u36 36),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨Z2828,(R Z7590 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R u107 Z535 107),Z4460,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1223,Z5346,Z1223,Z1223⟩,⟨Z2033,Z5822,Z2033,Z2033⟩,Z3257⟩,⟨⟨(R u7 Z710 7),(R Z4687 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u94 Z1479 94),(R Z5437 u27 27),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u107 Z2230 107),Z6822,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3517⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39380 ok39380)
