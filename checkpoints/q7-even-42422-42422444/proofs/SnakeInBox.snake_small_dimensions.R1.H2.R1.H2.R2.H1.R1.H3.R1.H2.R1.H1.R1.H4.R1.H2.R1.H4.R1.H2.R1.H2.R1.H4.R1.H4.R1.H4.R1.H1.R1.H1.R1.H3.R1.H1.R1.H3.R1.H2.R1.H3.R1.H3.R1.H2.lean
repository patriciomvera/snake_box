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
private def s25962 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954868683447631936) (lf 57349) (lf 57349)) (node (lf 15100813469) (lf 123157517107296) (lf 15100813469) (lf 15100813469)) (node (lf 5033730115) (lf 765688909446594572) (lf 5033730115) (lf 5033730115)) (lf 60480320979018)) (node (node (lf 352267) (lf 918834390011314204) (lf 352267) (lf 352267)) (node (lf 90068884478223274941366282) (lf 1008918474770874444) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129206509478091) (lf 891795196571336726) (lf 129206509478091) (lf 129206509478091)) (lf 2089087)) (node (node (lf 1204243) (lf 1144014372453990444) (lf 1204243) (lf 1204243)) (node (lf 12953460911) (lf 7453115184498247565320) (lf 12953460911) (lf 12953460911)) (node (lf 1080987069898653840) (lf 891800694129475616) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3260715)) (node (node (lf 85231410240267290920763402) (lf 8265096207105371308084) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12819325099) (lf 101164197281800) (lf 12819325099) (lf 12819325099)) (node (lf 15101321435) (lf 855780692129726512) (lf 15101321435) (lf 15101321435)) (lf 837768495797583924))) (node (node (node (lf 1204359) (lf 981901276059746388) (lf 1204359) (lf 1204359)) (node (lf 12013887651) (lf 864793391090106426) (lf 12013887651) (lf 12013887651)) (node (lf 55531042086981) (lf 1071933684510818316) (lf 55531042086981) (lf 55531042086981)) (lf 140203907735787)) (node (node (lf 112710479126669) (lf 8043645193033766928412) (lf 112710479126669) (lf 112710479126669)) (node (lf 24741897609229) (lf 1008922872817385556) (lf 24741897609229) (lf 24741897609229)) (node (lf 43985633099788) (lf 7453232287984164061210) (lf 43985633099788) (lf 43985633099788)) (lf 3252619)) (node (node (lf 46731190509573) (lf 8634058105779951190060) (lf 46731190509573) (lf 46731190509573)) (node (lf 12282405043) (lf 675614716802023432) (lf 12282405043) (lf 12282405043)) (node (lf 46734814781461) (lf 999889283538681892) (lf 46734814781461) (lf 46734814781461)) (lf 3244363)) (node (node (lf 18143888187405) (lf 9371954894725486215220) (lf 18143888187405) (lf 18143888187405)) (node (lf 1482909) (lf 8191246156226359771144) (lf 1482909) (lf 1482909)) (node (lf 53332287299617) (lf 114361558040656) (lf 53332287299617) (lf 53332287299617)) (lf 98964099989515))) (node (node (node (lf 4630618117) (lf 1144034161448697946) (lf 4630618117) (lf 4630618117)) (node (lf 15369281669) (lf 9371954898024021098554) (lf 15369281669) (lf 15369281669)) (node (lf 1695943) (lf 909808494495481876) (lf 1695943) (lf 1695943)) (lf 1974385)) (node (node (lf 1187975) (lf 8265123215508996046876) (lf 1187975) (lf 1187975)) (node (lf 1433647) (lf 8855464095949909688410) (lf 1433647) (lf 1433647)) (node (lf 6375989319) (lf 855768597501820954) (lf 6375989319) (lf 6375989319)) (lf 3244303)) (node (node (lf 7822230220957683957892) (lf 954863188640956468) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12148170917) (lf 828752500516749320) (lf 12148170917) (lf 12148170917)) (node (lf 14899888326) (lf 7453376409769309945894) (lf 14899888326) (lf 14899888326)) (lf 837755296490422279)) (node (node (lf 6375612447) (lf 1080966177365033018) (lf 6375612447) (lf 6375612447)) (node (lf 140200686117039) (lf 6272559594774731063308) (lf 140200686117039) (lf 140200686117039)) (node (lf 15369789635) (lf 936853183077679166) (lf 15369789635) (lf 15369789635)) (lf 125356540198923))) (node (node (node (lf 73735) (lf 131950724448368) (lf 73735) (lf 73735)) (node (lf 12416589989) (lf 981890279936835648) (lf 12416589989) (lf 12416589989)) (node (lf 7046995977) (lf 747680007421476886) (lf 7046995977) (lf 7046995977)) (lf 974931)) (node (node (lf 3288473613) (lf 9371999917527620468764) (lf 3288473613) (lf 3288473613)) (node (lf 16040452267) (lf 8855491123045232099428) (lf 16040452267) (lf 16040452267)) (node (lf 6510223437) (lf 7305658338692754096160) (lf 6510223437) (lf 6510223437)) (lf 3293467)) (node (node (lf 12416458903) (lf 9371783757939645825076) (lf 12416458903) (lf 12416458903)) (node (lf 855785096552431766) (lf 7305676339897124077576) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 122610245066955) (lf 855777393594843178) (lf 122610245066955) (lf 122610245066955)) (lf 100067101990956)) (node (node (lf 1318945) (lf 1144026467752984652) (lf 1318945) (lf 1318945)) (node (lf 4362584112) (lf 7305604284502109274124) (lf 4362584112) (lf 4362584112)) (node (lf 15369535652) (lf 936857580050448454) (lf 15369535652) (lf 15369535652)) (lf 981886982677020730)))) (node (node (node (node (lf 155659) (lf 1053947875249963072) (lf 155659) (lf 155659)) (node (lf 15101075617) (lf 1144039661892517988) (lf 15101075617) (lf 15101075617)) (node (lf 14161584323) (lf 101164465717260) (lf 14161584323) (lf 14161584323)) (lf 131407411765419)) (node (node (lf 1400971) (lf 1026920781068402716) (lf 1400971) (lf 1400971)) (node (lf 102816082649251) (lf 1026932873280389196) (lf 102816082649251) (lf 102816082649251)) (node (lf 129207314800843) (lf 82470352125974) (lf 129207314800843) (lf 129207314800843)) (lf 69826908110910)) (node (node (lf 10134659219) (lf 8043645201829859950636) (lf 10134659219) (lf 10134659219)) (node (lf 16174686381) (lf 7305577260705321746440) (lf 16174686381) (lf 16174686381)) (node (lf 5704933395) (lf 7305658340891777351716) (lf 5704933395) (lf 5704933395)) (lf 3244337)) (node (node (lf 120409073885339) (lf 954862085102796852) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015911276715) (lf 7231979435594699227144) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101321375) (lf 909823887658270768) (lf 15101321375) (lf 15101321375)) (lf 864790093830291508))) (node (node (node (lf 1335435) (lf 1080980468130512980) (lf 1335435) (lf 1335435)) (node (lf 55528357404707) (lf 8265096210403906191418) (lf 55528357404707) (lf 55528357404707)) (node (lf 125908377247941) (lf 7010483405318030360596) (lf 125908377247941) (lf 125908377247941)) (lf 16175194319)) (node (node (lf 7526974222789667537028) (lf 864776898415689756) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 24741830492172) (lf 1026937271326900308) (lf 24741830492172) (lf 24741830492172)) (node (lf 114912724082829) (lf 7010528444612839030810) (lf 114912724082829) (lf 114912724082829)) (lf 3178761)) (node (node (lf 10182981046450943836164) (lf 8634085127377715462188) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12550856883) (lf 6272586614173472079880) (lf 12550856883) (lf 12550856883)) (node (lf 46734747664404) (lf 765703202024013862) (lf 46734747664404) (lf 46734747664404)) (lf 3318163)) (node (node (lf 17594132365324) (lf 9371972909123995729972) (lf 17594132365324) (lf 17594132365324)) (node (lf 35738356244527) (lf 909801897425715208) (lf 35738356244527) (lf 35738356244527)) (node (lf 436900846807679008) (lf 130854232637544) (lf 436900846807679008) (lf 436900846807679008)) (lf 102266795671559))) (node (node (node (lf 9463472261) (lf 123154362990688) (lf 9463472261) (lf 9463472261)) (node (lf 12282290339) (lf 1144016568390189114) (lf 12282290339) (lf 12282290339)) (node (lf 4765294601) (lf 6272586621870053474326) (lf 4765294601) (lf 4765294601)) (lf 62129454063665)) (node (node (lf 1302667) (lf 9371927859933582409756) (lf 1302667) (lf 1302667)) (node (lf 7449485359) (lf 1053962167626055770) (lf 7449485359) (lf 7449485359)) (node (lf 14027448519) (lf 7453376403172240179226) (lf 14027448519) (lf 14027448519)) (lf 3178773)) (node (node (lf 152834129715206) (lf 1053942380443287604) (lf 152834129715206) (lf 152834129715206)) (node (lf 12148056213) (lf 738665112659066888) (lf 12148056213) (lf 12148056213)) (node (lf 122059885166742) (lf 909818390100131878) (lf 122059885166742) (lf 122059885166742)) (lf 954848892238331932)) (node (node (lf 4228112407) (lf 981890284097585216) (lf 4228112407) (lf 4228112407)) (node (lf 140200551866543) (lf 7305577262904345001996) (lf 140200551866543) (lf 140200551866543)) (node (lf 1859747) (lf 7453376426261984362564) (lf 1859747) (lf 1859747)) (lf 131953610252400))) (node (node (node (lf 1122439) (lf 9371720694350722990108) (lf 1122439) (lf 1122439)) (node (lf 828759099600830600) (lf 8855464081656258527296) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 7047159817) (lf 792716003695263766) (lf 7047159817) (lf 7047159817)) (lf 679987)) (node (node (lf 3288604689) (lf 8264952087519248678956) (lf 3288604689) (lf 3288604689)) (node (lf 1450033) (lf 9372026978707803340900) (lf 1450033) (lf 1450033)) (node (lf 7584096337) (lf 8781415878990712094752) (lf 7584096337) (lf 7584096337)) (lf 3277089)) (node (node (lf 12416360585) (lf 8412580087702768582708) (lf 12416360585) (lf 12416360585)) (node (lf 12953526455) (lf 828759097586614280) (lf 12953526455) (lf 12953526455)) (node (lf 122060489244826) (lf 891806191687614506) (lf 122060489244826) (lf 122060489244826)) (lf 1008900880973791243)) (node (node (lf 53330676293661) (lf 1053958873251922004) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953575609) (lf 7010483400919983849484) (lf 12953575609) (lf 12953575609)) (node (lf 16040648871) (lf 1071965570348023878) (lf 16040648871) (lf 16040648871)) (lf 1080966174210916410)))) (node (node (node (node (lf 548883) (lf 1144019867797536832) (lf 548883) (lf 548883)) (node (lf 2885984291) (lf 131953610129520) (lf 2885984291) (lf 2885984291)) (node (lf 14161633475) (lf 891789697939456012) (lf 14161633475) (lf 14161633475)) (lf 129207784521898)) (node (node (lf 24740957888517) (lf 1144014371380248604) (lf 24740957888517) (lf 24740957888517)) (node (lf 6862972516324592599178) (lf 1144026463994839116) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8634058124478226456714) (lf 7305631313796454940698) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 17114710238)) (node (node (lf 10403111059) (lf 9371864818334892130348) (lf 10403111059) (lf 10403111059)) (node (lf 16174817457) (lf 666607518621007880) (lf 16174817457) (lf 16174817457)) (node (lf 14295916691) (lf 7453250307880231714852) (lf 14295916691) (lf 14295916691)) (lf 3244351)) (node (node (lf 8043492070650799079562) (lf 8634058110177997701172) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1581243) (lf 855758701897170952) (lf 1581243) (lf 1581243)) (node (lf 17114587355) (lf 882809992917844030) (lf 17114587355) (lf 17114587355)) (lf 1008905281906409524))) (node (node (node (lf 1597603) (lf 1144030862913814612) (lf 1597603) (lf 1597603)) (node (lf 55528894275589) (lf 9371900854828492554298) (lf 55528894275589) (lf 55528894275589)) (node (lf 1026937276964839618) (lf 7231889370199221420052) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 17114718443)) (node (node (lf 139275) (lf 8633995046589074866204) (lf 139275) (lf 139275)) (node (lf 11611234469) (lf 1080980466855444564) (lf 11611234469) (lf 11611234469)) (node (lf 114362968260748) (lf 8781415875692177211418) (lf 114362968260748) (lf 114362968260748)) (lf 3293449)) (node (node (lf 117108525670547) (lf 1026915281094344748) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550824083) (lf 693629115311538184) (lf 12550824083) (lf 12550824083)) (node (lf 14295908500) (lf 882806693175001126) (lf 14295908500) (lf 14295908500)) (lf 3252619)) (node (node (lf 10805813397) (lf 1080962874669400116) (lf 10805813397) (lf 10805813397)) (node (lf 69823350956063) (lf 999873890375893000) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101313184) (lf 882809986475393086) (lf 15101313184) (lf 15101313184)) (lf 105565331218496))) (node (node (node (lf 10000375941) (lf 125352379449351) (lf 10000375941) (lf 10000375941)) (node (lf 1499303) (lf 8265096213702441074752) (lf 1499303) (lf 1499303)) (node (lf 7047159879) (lf 7453178242589612261398) (lf 7047159879) (lf 7047159879)) (lf 62129386946608)) (node (node (lf 1433735) (lf 1008892086491807772) (lf 1433735) (lf 1433735)) (node (lf 4228243495) (lf 1144034160576233562) (lf 4228243495) (lf 4228243495)) (node (lf 14966972619) (lf 909811793030365210) (lf 14966972619) (lf 14966972619)) (lf 3211543)) (node (node (lf 1302679) (lf 7084387492795500675124) (lf 1302679) (lf 1302679)) (node (lf 105015777091751) (lf 7010510420318724866056) (lf 105015777091751) (lf 105015777091751)) (node (lf 8120967257) (lf 1071947978161979430) (lf 8120967257) (lf 8120967257)) (lf 1080949681804935196)) (node (node (lf 12819112095) (lf 1080969475899916352) (lf 12819112095) (lf 12819112095)) (node (lf 7084410014100092207262) (lf 8781316788803793485836) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 57181383442500) (lf 909834882774548548) (lf 57181383442500) (lf 57181383442500)) (lf 139650191573003))) (node (node (node (lf 1122313) (lf 8264952078723155656732) (lf 1122313) (lf 1122313)) (node (lf 101166882275464) (lf 1144019866925072448) (lf 101166882275464) (lf 101166882275464)) (node (lf 58829979623499) (lf 7305766419586253045782) (lf 58829979623499) (lf 58829979623499)) (lf 1728691)) (node (node (lf 10805715085) (lf 9371756731943835041836) (lf 10805715085) (lf 10805715085)) (node (lf 35737416605713) (lf 1144046255204139120) (lf 35737416605713) (lf 35737416605713)) (node (lf 132506252353741) (lf 101165807894560) (lf 132506252353741) (lf 132506252353741)) (lf 3162407)) (node (node (lf 101165808402580) (lf 9371810779537410097204) (lf 101165808402580) (lf 101165808402580)) (node (lf 1581241) (lf 792708307113869320) (lf 1581241) (lf 1581241)) (node (lf 1826911) (lf 8781559999676346351658) (lf 1826911) (lf 1826911)) (lf 1080958477897957420)) (node (node (lf 10625756967207516225564) (lf 1008926175513018458) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115691323553) (lf 738667310608580620) (lf 106115691323553) (lf 106115691323553)) (node (lf 15973531814) (lf 936859780147445834) (lf 15973531814) (lf 15973531814)) (lf 102263642062906)))) (node (node (node (node (lf 1138821) (lf 1080976070084001868) (lf 1138821) (lf 1138821)) (node (lf 15235063971) (lf 8043645209526441345082) (lf 15235063971) (lf 15235063971)) (node (lf 5167947843) (lf 909804097522712588) (lf 5167947843) (lf 5167947843)) (lf 62129856929871)) (node (node (lf 81000834017446539126980612) (lf 8855274910680699322396) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8633913991695749628042) (lf 9371927890719907987540) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 44535388921925) (lf 7453223280784909303834) (lf 44535388921925) (lf 44535388921925)) (lf 140203706269886)) (node (node (lf 7748434236364146507923) (lf 954857687056285740) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466419) (lf 828744803935240200) (lf 1466419) (lf 1466419)) (node (lf 14698569923) (lf 855774095059959844) (lf 14698569923) (lf 14698569923)) (lf 3227975)) (node (node (lf 1286173) (lf 8412724202890844700724) (lf 1286173) (lf 1286173)) (node (lf 1581237) (lf 882780300735184904) (lf 1581237) (lf 1581237)) (node (lf 17114587295) (lf 108863999901766) (lf 17114587295) (lf 17114587295)) (lf 1080962874132037643))) (node (node (node (lf 1409359877) (lf 1080983766665396314) (lf 1409359877) (lf 1409359877)) (node (lf 125905692565667) (lf 8412724206189379584058) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412670172895966150788) (lf 855765298966937620) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 140203773485231)) (node (node (lf 385035) (lf 8412670146501176623132) (lf 385035) (lf 385035)) (node (lf 97318390243469) (lf 8855446081551400173658) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449747535) (lf 855785094605422618) (lf 7449747535) (lf 7449747535)) (lf 3260685)) (node (node (lf 12147925125) (lf 1144008871808794668) (lf 12147925125) (lf 12147925125)) (node (lf 3557179428) (lf 7305631303900850290696) (lf 3557179428) (lf 3557179428)) (node (lf 14967005383) (lf 101166210547750) (lf 14967005383) (lf 14967005383)) (lf 125353654517767)) (node (node (lf 1302559) (lf 954865387798429754) (lf 1302559) (lf 1302559)) (node (lf 140200686117051) (lf 5534689831825006821388) (lf 140200686117051) (lf 140200686117051)) (node (lf 1859683) (lf 891817186803892286) (lf 1859683) (lf 1859683)) (lf 119858982379610))) (node (node (node (lf 13221666949) (lf 1080992562489983082) (lf 13221666949) (lf 13221666949)) (node (lf 11208532105) (lf 954868682172563520) (lf 11208532105) (lf 11208532105)) (node (lf 7047094341) (lf 720658409657204758) (lf 7047094341) (lf 7047094341)) (lf 132507124760752)) (node (node (lf 1695919) (lf 1026906485001322524) (lf 1695919) (lf 1695919)) (node (lf 12819243183) (lf 9371972933313251541088) (lf 12819243183) (lf 12819243183)) (node (lf 16040845519) (lf 1071941381092212762) (lf 16040845519) (lf 16040845519)) (lf 3326231)) (node (node (lf 10805764245) (lf 8412553066105004310580) (lf 10805764245) (lf 10805764245)) (node (lf 105015642742935) (lf 747672311913824264) (lf 105015642742935) (lf 105015642742935)) (node (lf 51683154083866) (lf 101166479114282) (lf 51683154083866) (lf 51683154083866)) (lf 85771236081692)) (node (node (lf 14966579355) (lf 1008918478931624012) (lf 14966579355) (lf 14966579355)) (node (lf 9371810785588483047582) (lf 675616915825278988) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15369781444) (lf 107759119564868) (lf 15369781444) (lf 15369781444)) (lf 864793392365174842))) (node (node (node (lf 1187977) (lf 810733702887145500) (lf 1187977) (lf 1187977)) (node (lf 32438613270563) (lf 9371900864724097204300) (lf 32438613270563) (lf 32438613270563)) (node (lf 99740291179273090748661770) (lf 882787996242837526) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 66528373178456)) (node (node (lf 11879587985) (lf 1008906383632629804) (lf 11879587985) (lf 11879587985)) (node (lf 11216124826914795126800) (lf 6272523563778688778248) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1080987069898670284) (lf 7305793446681575456800) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 3309863)) (node (node (lf 1269787) (lf 8633995059783214399540) (lf 1269787) (lf 1269787)) (node (lf 34088820293658) (lf 882806691161735176) (lf 34088820293658) (lf 34088820293658)) (node (lf 69825498701903) (lf 1071950177185234986) (lf 69825498701903) (lf 69825498701903)) (lf 1144008871808172043)) (node (node (lf 123705863954589) (lf 1144034164334379098) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115288670369) (lf 747674509863337996) (lf 106115288670369) (lf 106115288670369)) (node (lf 8121032805) (lf 122052770775128) (lf 8121032805) (lf 8121032805)) (lf 1144016569262653498))))) (node (node (node (node (node (lf 90117) (lf 981890281211904064) (lf 90117) (lf 90117)) (node (lf 123705863938193) (lf 1053967669344944228) (lf 123705863938193) (lf 123705863938193)) (node (lf 5033746499) (lf 8781415867995595816972) (lf 5033746499) (lf 5033746499)) (lf 60480320978986)) (node (node (lf 614411) (lf 954863187030343708) (lf 614411) (lf 614411)) (node (lf 90068884532267570048622602) (lf 9371954907919625748556) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 120410282221763) (lf 909809594007109654) (lf 120410282221763) (lf 120410282221763)) (lf 69826975227967)) (node (node (lf 1543675923) (lf 8264979109117012951084) (lf 1543675923) (lf 1543675923)) (node (lf 16174686383) (lf 630578720528236552) (lf 16174686383) (lf 16174686383)) (node (lf 1728595) (lf 7674755349754201849888) (lf 1728595) (lf 1728595)) (lf 3309867)) (node (node (lf 85232590831888008332066826) (lf 8412670159695316156468) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819325083) (lf 999900281473581064) (lf 12819325083) (lf 12819325083)) (node (lf 140202833862875) (lf 882802289893998640) (lf 140202833862875) (lf 140202833862875)) (lf 837768496066019380))) (node (node (node (lf 1335431) (lf 981901276328181844) (lf 1335431) (lf 1335431)) (node (lf 15235113123) (lf 9371810782835944980538) (lf 15235113123) (lf 15235113123)) (node (lf 117111747289283) (lf 675621313871790100) (lf 117111747289283) (lf 117111747289283)) (lf 132507192090831)) (node (node (lf 112711552868493) (lf 8265006121918684200988) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055082509) (lf 9371954912317672259668) (lf 26941055082509) (lf 26941055082509)) (node (lf 42336164282380) (lf 747682206444732442) (lf 42336164282380) (lf 42336164282380)) (lf 3260675)) (node (node (lf 46732801187861) (lf 8855419034664868462636) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550840499) (lf 8191029983444245594120) (lf 12550840499) (lf 12550840499)) (node (lf 48933972254741) (lf 90166933520420) (lf 48933972254741) (lf 48933972254741)) (lf 3211615)) (node (node (lf 17594132414484) (lf 8634103146174271488052) (lf 17594132414484) (lf 17594132414484)) (node (lf 1417373) (lf 891787499989942280) (lf 1417373) (lf 1417373)) (node (lf 53332622901328) (lf 114361558171728) (lf 53332622901328) (lf 53332622901328)) (lf 98965375615028))) (node (node (node (lf 2483200005) (lf 1026943869403299936) (lf 2483200005) (lf 2483200005)) (node (lf 8412526040113556504708) (lf 1026922977675739194) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436399685) (lf 936830092259754004) (lf 5436399685) (lf 5436399685)) (lf 62129856913489)) (node (node (lf 1302673) (lf 8634058096983858167836) (lf 1302673) (lf 1302673)) (node (lf 3288719403) (lf 1026940569861783642) (lf 3288719403) (lf 3288719403)) (node (lf 7449731143) (lf 8191210137324945391642) (lf 7449731143) (lf 7449731143)) (lf 3260687)) (node (node (lf 1237015) (lf 981884786405228596) (lf 1237015) (lf 1237015)) (node (lf 12148170901) (lf 7305649318299359805448) (lf 12148170901) (lf 12148170901)) (node (lf 14899888278) (lf 891803991590617126) (lf 14899888278) (lf 14899888278)) (lf 837755301926486044)) (node (node (lf 2080595991) (lf 102266796179514) (lf 2080595991) (lf 2080595991)) (node (lf 140200686117023) (lf 6493920523659648335884) (lf 140200686117023) (lf 140200686117023)) (node (lf 15369789603) (lf 999903577189843006) (lf 15369789603) (lf 15369789603)) (lf 125356540518500))) (node (node (node (lf 188423) (lf 139647305891960) (lf 188423) (lf 188423)) (node (lf 11879620745) (lf 9371927879724791709760) (lf 11879620745) (lf 11879620745)) (node (lf 7047159889) (lf 828755799991205910) (lf 7047159889) (lf 7047159889)) (lf 974899)) (node (node (lf 5435957261) (lf 1080949680529866780) (lf 5435957261) (lf 5435957261)) (node (lf 12819226791) (lf 1053967665184194660) (lf 12819226791) (lf 12819226791)) (node (lf 7583965261) (lf 747685504979615776) (lf 7583965261) (lf 7583965261)) (lf 3178785)) (node (node (lf 12416376969) (lf 7822284277342989189172) (lf 12416376969) (lf 12416376969)) (node (lf 855784546461073558) (lf 7453250292487068925960) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 122610245066907) (lf 8781505956480817807402) (lf 122610245066907) (lf 122610245066907)) (lf 864785690750451723)) (node (node (lf 53328528793629) (lf 981901279213862996) (lf 53328528793629) (lf 53328528793629)) (node (lf 4362584096) (lf 7453178237092054122508) (lf 4362584096) (lf 4362584096)) (node (lf 16040878279) (lf 936857581124190278) (lf 16040878279) (lf 16040878279)) (lf 1008908580441292858)))) (node (node (node (node (lf 286731) (lf 105562176946240) (lf 286731) (lf 286731)) (node (lf 123708011454609) (lf 1080992565644099690) (lf 123708011454609) (lf 123708011454609)) (node (lf 15235326147) (lf 101164465848332) (lf 15235326147) (lf 15235326147)) (lf 130857656139978)) (node (node (lf 1663115) (lf 1053942378832674844) (lf 1663115) (lf 1663115)) (node (lf 129204361715875) (lf 9371972922318135263308) (lf 129204361715875) (lf 129204361715875)) (node (lf 129207314768067) (lf 1071939182068957206) (lf 129207314768067) (lf 129207314768067)) (lf 69826907979838)) (node (node (lf 10403094675) (lf 864785694508711980) (lf 10403094675) (lf 10403094675)) (node (lf 132504104607917) (lf 7674512142180183867400) (lf 132504104607917) (lf 132504104607917)) (node (lf 1745107) (lf 6494019616045590200356) (lf 1745107) (lf 1745107)) (lf 3260721)) (node (node (lf 120409073901723) (lf 9371900851529957670964) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015911211163) (lf 7305766411889671651336) (lf 105015911211163) (lf 105015911211163)) (node (lf 140202833862863) (lf 999895880608448560) (lf 140202833862863) (lf 140202833862863)) (lf 981883680853491723))) (node (node (node (lf 1597579) (lf 116557293224020) (lf 1597579) (lf 1597579)) (node (lf 55528894275619) (lf 8412670162993851039802) (lf 55528894275619) (lf 55528894275619)) (node (lf 117111747289221) (lf 720657310145576980) (lf 117111747289221) (lf 117111747289221)) (lf 16175194287)) (node (node (lf 7527046280383705464964) (lf 9371810766343270563868) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26391299260428) (lf 9371972926716181774420) (lf 26391299260428) (lf 26391299260428)) (node (lf 112713566560397) (lf 7305676349792728727578) (lf 112713566560397) (lf 112713566560397)) (lf 3211529)) (node (node (lf 10537312403) (lf 1008900882584829996) (lf 10537312403) (lf 10537312403)) (node (lf 12282388643) (lf 6493947543058389352456) (lf 12282388643) (lf 12282388643)) (node (lf 48384216432660) (lf 828759099599880230) (lf 48384216432660) (lf 48384216432660)) (lf 3342687)) (node (node (lf 88521223397517) (lf 8855491096656953032756) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356244511) (lf 909801898499457032) (lf 35738356244511) (lf 35738356244511)) (node (lf 53332220182560) (lf 7305793463174249873470) (lf 53332220182560) (lf 53332220182560)) (lf 102266795671563))) (node (node (node (lf 10000343173) (lf 123154631426144) (lf 10000343173) (lf 10000343173)) (node (lf 1368227) (lf 7822338327135587500096) (lf 1368227) (lf 1368227)) (node (lf 5973352519) (lf 828747003898052630) (lf 5973352519) (lf 5973352519)) (lf 62129789796432)) (node (node (lf 1433739) (lf 8412724189696705167388) (lf 1433739) (lf 1433739)) (node (lf 3154468903) (lf 9371999951612480929882) (lf 3154468903) (lf 3154468903)) (node (lf 14966989007) (lf 891797394520850458) (lf 14966989007) (lf 14966989007)) (lf 3195157)) (node (node (lf 12282159251) (lf 1080963978207559732) (lf 12282159251) (lf 12282159251)) (node (lf 828761849185206420) (lf 8781388844198808289288) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 6510288981) (lf 936839987864404006) (lf 6510288981) (lf 6510288981)) (lf 981870490002604060)) (node (node (lf 6375596055) (lf 1008911881861857344) (lf 6375596055) (lf 6375596055)) (node (lf 140200551866527) (lf 7674512144379207122956) (lf 140200551866527) (lf 140200551866527)) (node (lf 15772442819) (lf 891820484265033796) (lf 15772442819) (lf 15772442819)) (lf 131953610063883))) (node (node (node (lf 1237127) (lf 819754098697338908) (lf 1237127) (lf 1237127)) (node (lf 101166882275492) (lf 1026926276210622528) (lf 101166882275492) (lf 101166882275492)) (node (lf 1663051) (lf 891813891356016662) (lf 1663051) (lf 1663051)) (lf 64877763379250)) (node (node (lf 5436088337) (lf 8633886968994110799916) (lf 5436088337) (lf 5436088337)) (node (lf 35737416622125) (lf 1144039658134372452) (lf 35737416622125) (lf 35737416622125)) (node (lf 123709085573325) (lf 7305703374689027883040) (lf 123709085573325) (lf 123709085573325)) (lf 3293473)) (node (node (lf 12416458889) (lf 8633941016587685855284) (lf 12416458889) (lf 12416458889)) (node (lf 12953526455) (lf 7010555456314998652936) (lf 12953526455) (lf 12953526455)) (node (lf 122060489179290) (lf 8781541985277836836906) (lf 122060489179290) (lf 122060489179290)) (lf 1008900883859898412)) (node (node (lf 53330676293649) (lf 1080980471016194132) (lf 53330676293649) (lf 53330676293649)) (node (lf 12953575601) (lf 7305631306099873546252) (lf 12953575601) (lf 12953575601)) (node (lf 15973761222) (lf 999907975907491910) (lf 15973761222) (lf 15973761222)) (lf 1080966172666970123)))) (node (node (node (node (lf 548899) (lf 954875280517398604) (lf 548899) (lf 548899)) (node (lf 2886000675) (lf 1144046258962284656) (lf 2886000675) (lf 2886000675)) (node (lf 15235375299) (lf 891789699013197836) (lf 15235375299) (lf 15235375299)) (lf 1071985919098699946)) (node (node (lf 42334217805837) (lf 7084387479601361141788) (lf 42334217805837) (lf 42334217805837)) (node (lf 8633859947400709554314) (lf 8265123246295321624660) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8634058123378647646346) (lf 720660608680460314) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 17114710206)) (node (node (lf 14161207443) (lf 8265096202707324796972) (lf 14161207443) (lf 14161207443)) (node (lf 16174686353) (lf 5682272789415183171592) (lf 16174686353) (lf 16174686353)) (node (lf 1794259) (lf 7453277329477995986980) (lf 1794259) (lf 1794259)) (lf 3277119)) (node (node (lf 8043618172539944263818) (lf 8855419039062914973748) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1532085) (lf 855758702970912776) (lf 1532085) (lf 1532085)) (node (lf 14967070879) (lf 104465953390654) (lf 14967070879) (lf 14967070879)) (lf 1026919680415924276))) (node (node (node (lf 7158066364012550996100) (lf 1008926172627337306) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10773348923200854310916) (lf 8265123232001670463546) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 954875284410613892) (lf 765693306419363860) (lf 954875284410613892) (lf 954875284410613892)) (lf 16040943823)) (node (node (lf 253969) (lf 918820093944234012) (lf 253969) (lf 253969)) (node (lf 95119232770189) (lf 1144030862041350228) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713499443340) (lf 828759098794573850) (lf 112713499443340) (lf 112713499443340)) (lf 3178765)) (node (node (lf 117110136283283) (lf 1053936878858616876) (lf 117110136283283) (lf 117110136283283)) (node (lf 6863008549520194945170) (lf 693629116385280008) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 117112082825364) (lf 891813892429758502) (lf 117112082825364) (lf 117112082825364)) (lf 3187075)) (node (node (lf 10805813389) (lf 9372026952319524274228) (lf 10805813389) (lf 10805813389)) (node (lf 11732696719620923834398) (lf 74773770731528) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 123709957996704) (lf 882809987549134910) (lf 123709957996704) (lf 123709957996704)) (lf 112162400985164))) (node (node (node (lf 11074117765) (lf 125352379449355) (lf 11074117765) (lf 11074117765)) (node (lf 12282355879) (lf 8412670166292385923136) (lf 12282355879) (lf 12282355879)) (node (lf 5973270537) (lf 693636811892932630) (lf 5973270537) (lf 5973270537)) (lf 132507191877809)) (node (node (lf 1695879) (lf 9371954881531346681884) (lf 1695879) (lf 1695879)) (node (lf 7449468967) (lf 8634103170363527299168) (lf 7449468967) (lf 7449468967)) (node (lf 16040714443) (lf 936833390794637338) (lf 16040714443) (lf 16040714443)) (lf 3227927)) (node (node (lf 1499287) (lf 7822257255745224917044) (lf 1499287) (lf 1499287)) (node (lf 105015777091735) (lf 7305658325498614562824) (lf 105015777091735) (lf 105015777091735)) (node (lf 1794139) (lf 792726998811541546) (lf 1794139) (lf 1794139)) (lf 85769960259591)) (node (node (lf 14966595743) (lf 105565331062848) (lf 14966595743) (lf 14966595743)) (node (lf 9371810785588751548590) (lf 5682272791614206427148) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 57181383442468) (lf 936856480538820676) (lf 57181383442468) (lf 57181383442468)) (lf 139650191679614))) (node (node (node (lf 1188959098322862084) (lf 8412526031313100505116) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 101166882259080) (lf 8265096220299510841420) (lf 101166882259080) (lf 101166882259080)) (node (lf 58829979639883) (lf 855766398478565398) (lf 58829979639883) (lf 58829979639883)) (lf 15168323762)) (node (node (lf 11879456909) (lf 864791195556511788) (lf 11879456909) (lf 11879456909)) (node (lf 62126769446957) (lf 5460866824533992112136) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709085556881) (lf 101165808025632) (lf 123709085556881) (lf 123709085556881)) (lf 3211559)) (node (node (lf 101165137297544) (lf 7822338320538517733428) (lf 101165137297544) (lf 101165137297544)) (node (lf 1531963) (lf 792708308187611144) (lf 1531963) (lf 1531963)) (node (lf 53332690034767) (lf 936842186887659562) (lf 53332690034767) (lf 53332690034767)) (lf 94566053412871)) (node (node (lf 10625756967207516225552) (lf 1026940574022533210) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12953526449) (lf 738667311682322444) (lf 12953526449) (lf 12953526449)) (node (lf 130857051930790) (lf 111057654448202) (lf 130857051930790) (lf 130857051930790)) (lf 102262634921995)))) (node (node (node (node (lf 1204357) (lf 112158239719431) (lf 1204357) (lf 1204357)) (node (lf 11476983971) (lf 8265006138411358617658) (lf 11476983971) (lf 11476983971)) (node (lf 5704884293) (lf 936825694213242892) (lf 5704884293) (lf 5704884293)) (lf 62129856929839)) (node (node (lf 81000834017453136398098442) (lf 837755300651417628) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1417261) (lf 8412724220483030745172) (lf 1417261) (lf 1417261)) (node (lf 44535388921869) (lf 738675007189975066) (lf 44535388921869) (lf 44535388921869)) (lf 3162371)) (node (node (lf 1220629) (lf 9371900847131911159852) (lf 1220629) (lf 1220629)) (node (lf 3959857203) (lf 7231799291609604079624) (lf 3959857203) (lf 3959857203)) (node (lf 14698569875) (lf 891802892078989348) (lf 14698569875) (lf 14698569875)) (lf 3260743)) (node (node (lf 18143888236565) (lf 8634085131775761973300) (lf 18143888236565) (lf 18143888236565)) (node (lf 1581229) (lf 7453376393276635529224) (lf 1581229) (lf 1581229)) (node (lf 9371954918371161129118) (lf 108864000032838) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 1080962875944468532))) (node (node (node (lf 2483101701) (lf 119854821228555) (lf 2483101701) (lf 2483101701)) (node (lf 15369347237) (lf 8634085135074296856634) (lf 15369347237) (lf 15369347237)) (node (lf 1026937276964839556) (lf 882786896731209748) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 17114718415)) (node (node (lf 647179) (lf 8855392004271011168284) (lf 647179) (lf 647179)) (node (lf 11879686285) (lf 1008926171352268890) (lf 11879686285) (lf 11879686285)) (node (lf 5302214727) (lf 891813891624452122) (lf 5302214727) (lf 5302214727)) (lf 3293453)) (node (node (lf 14295408773) (lf 837769598329110580) (lf 14295408773) (lf 14295408773)) (node (lf 3557179412) (lf 720650713075810312) (lf 3557179412) (lf 3557179412)) (node (lf 14967005335) (lf 999900283486847014) (lf 14967005335) (lf 14967005335)) (lf 128652189450247)) (node (node (lf 2214846491) (lf 981886985562701882) (lf 2214846491) (lf 2214846491)) (node (lf 106115691372719) (lf 5903624713299868942348) (lf 106115691372719) (lf 106115691372719)) (node (lf 7181475939) (lf 909831584239665214) (lf 7181475939) (lf 7181475939)) (lf 123157517230176))) (node (node (node (lf 13221798021) (lf 1080992562758418538) (lf 13221798021) (lf 13221798021)) (node (lf 12416589991) (lf 9371900858127027437632) (lf 12416589991) (lf 12416589991)) (node (lf 5436383241) (lf 738672808166719510) (lf 5436383241) (lf 5436383241)) (lf 132507124760752)) (node (node (lf 7600842271574581133446) (lf 9371972895929856196636) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040468655) (lf 1053965466160939104) (lf 16040468655) (lf 16040468655)) (node (lf 1712209) (lf 7305649331493499338784) (lf 1712209) (lf 1712209)) (lf 3195163)) (node (node (lf 10134659209) (lf 8633913994989921583156) (lf 10134659209) (lf 10134659209)) (node (lf 855785096552530086) (lf 6494019600652427411464) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 51683154018330) (lf 7231979454286396899370) (lf 51683154018330) (lf 51683154018330)) (lf 1144000076588236828)) (node (node (lf 12819095703) (lf 1026932877441138764) (lf 12819095703) (lf 12819095703)) (node (lf 9371806279240076607646) (lf 6272586616372495335436) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15369781412) (lf 1071964470836396100) (lf 15369781412) (lf 15369781412)) (lf 954865384644313146))) (node (node (node (lf 1138699) (lf 9371756723147742019612) (lf 1138699) (lf 1138699)) (node (lf 58827831877675) (lf 8265123241897275113548) (lf 58827831877675) (lf 58827831877675)) (node (lf 99740291233317385788735498) (lf 7674737329858134196246) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 8121139304)) (node (node (lf 14027071633) (lf 1026920782142144556) (lf 14027071633) (lf 14027071633)) (node (lf 11216124835161333678096) (lf 6493884492663606050824) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1008921229322190992) (lf 882793493800976416) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3162411)) (node (node (lf 50029859676187) (lf 8855355988668131672116) (lf 50029859676187) (lf 50029859676187)) (node (lf 34088820228122) (lf 891813890416492552) (lf 34088820228122) (lf 34088820228122)) (node (lf 69825364451407) (lf 101166881636400) (lf 69825364451407) (lf 69825364451407)) (lf 1144008872681259052)) (node (node (lf 12953329823) (lf 1026943872557416544) (lf 12953329823) (lf 12953329823)) (node (lf 869299194036617376) (lf 7305676342096147333132) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 8121098345) (lf 1071978764487606360) (lf 8121098345) (lf 8121098345)) (lf 918839886428602432))))) (node (node (node (node (node (lf 155653) (lf 1026926274868150283) (lf 155653) (lf 155653)) (node (lf 12953329809) (lf 1080989267109216356) (lf 12953329809) (lf 12953329809)) (node (lf 13356277955) (lf 792710506137124876) (lf 13356277955) (lf 13356277955)) (lf 60480320782378)) (node (node (lf 1155211) (lf 981884784794615836) (lf 1155211) (lf 1155211)) (node (lf 129204361732267) (lf 8634103159368411021388) (lf 129204361732267) (lf 129204361732267)) (node (lf 129206375243971) (lf 936831191771381782) (lf 129206375243971) (lf 129206375243971)) (lf 69826438225983)) (node (node (lf 1812111379) (lf 837764096744439852) (lf 1812111379) (lf 1812111379)) (node (lf 132504104607919) (lf 630578721601978376) (lf 132504104607919) (lf 132504104607919)) (node (lf 6107603027) (lf 909815091565248544) (lf 6107603027) (lf 6107603027)) (lf 3178801)) (node (node (lf 87421711769747) (lf 8634031088580233429044) (lf 87421711769747) (lf 87421711769747)) (node (lf 12550824091) (lf 101164197412872) (lf 12550824091) (lf 12550824091)) (node (lf 15101321423) (lf 891809489148756016) (lf 15101321423) (lf 15101321423)) (lf 864790093561856052))) (node (node (node (lf 1597575) (lf 1008922873824018516) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 8855355991966666555450) (lf 1351717) (lf 1351717)) (node (lf 125907840311491) (lf 7010456383720266088468) (lf 125907840311491) (lf 125907840311491)) (lf 132507192090799)) (node (node (lf 112710479093893) (lf 8412580074508629049372) (lf 112710479093893) (lf 112710479093893)) (node (lf 26391299309604) (lf 8634103163766457532500) (lf 26391299309604) (lf 26391299309604)) (node (lf 43985633050636) (lf 6494019610548032061466) (lf 43985633050636) (lf 43985633050636)) (lf 3293443)) (node (node (lf 46732801122309) (lf 981879284820557868) (lf 46732801122309) (lf 46732801122309)) (node (lf 12148170915) (lf 675614717875765256) (lf 12148170915) (lf 12148170915)) (node (lf 48384216547396) (lf 828755801064947750) (lf 48384216547396) (lf 48384216547396)) (lf 3244383)) (node (node (lf 17594132414476) (lf 8855464075059188760628) (lf 17594132414476) (lf 17594132414476)) (node (lf 864793395117523100) (lf 8781541966586139164680) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 53332622901280) (lf 122058139484248) (lf 53332622901280) (lf 53332622901280)) (lf 1144013269854748683))) (node (node (node (lf 4630683653) (lf 1026943867054456843) (lf 4630683653) (lf 4630683653)) (node (lf 1324083581831888902) (lf 1053944575440011322) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 5973270597) (lf 999880487445659668) (lf 5973270597) (lf 5973270597)) (lf 62129856913457)) (node (node (lf 1433745) (lf 8855419025868775440412) (lf 1433745) (lf 1433745)) (node (lf 3288719399) (lf 9371972930014716657754) (lf 3288719399) (lf 3288719399)) (node (lf 7449862223) (lf 8781505947684724785178) (lf 7449862223) (lf 7449862223)) (lf 3293455)) (node (node (lf 1252017190627065862) (lf 1008906384169500724) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12416622757) (lf 7453223270889304653832) (lf 12416622757) (lf 12416622757)) (node (lf 14094483606) (lf 891803992664358950) (lf 14094483606) (lf 14094483606)) (lf 864776899690758172)) (node (node (lf 4228112411) (lf 1144016572148334650) (lf 4228112411) (lf 4228112411)) (node (lf 105015911309471) (lf 828743704692031500) (lf 105015911309471) (lf 105015911309471)) (node (lf 1925347) (lf 104460584681534) (lf 1925347) (lf 1925347)) (lf 128655075369066))) (node (node (node (lf 319495) (lf 819749700650762268) (lf 319495) (lf 319495)) (node (lf 12416491657) (lf 1008911877701107776) (lf 12416491657) (lf 12416491657)) (node (lf 5973352457) (lf 765694405930991638) (lf 5973352457) (lf 5973352457)) (lf 811091)) (node (node (lf 2214731785) (lf 1144000075715772444) (lf 2214731785) (lf 2214731785)) (node (lf 16040452263) (lf 9371999957110039068772) (lf 16040452263) (lf 16040452263)) (node (lf 62128917192781) (lf 7305676353091263610912) (lf 62128917192781) (lf 62128917192781)) (lf 3211553)) (node (node (lf 10805747849) (lf 8043645206227906461748) (lf 10805747849) (lf 10805747849)) (node (lf 12416639157) (lf 765686709349597192) (lf 12416639157) (lf 12416639157)) (node (lf 122610245001371) (lf 882798991359115306) (lf 122610245001371) (lf 122610245001371)) (lf 864785695783780396)) (node (node (lf 53330676293663) (lf 1008922876978135124) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738289045536) (lf 693631314334793740) (lf 35738289045536) (lf 35738289045536)) (node (lf 16040878247) (lf 999907975236354118) (lf 16040878247) (lf 16040878247)) (lf 1026922978950807610)))) (node (node (node (node (lf 548875) (lf 105562445381696) (lf 548875) (lf 548875)) (node (lf 8265006124671624773776) (lf 128655075246186) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 13624729795) (lf 7231979437793722482700) (lf 13624729795) (lf 13624729795)) (lf 130857656139946)) (node (node (lf 1155085) (lf 1080963976596946972) (lf 1155085) (lf 1155085)) (node (lf 129205167055019) (lf 1053954471044661324) (lf 129205167055019) (lf 129205167055019)) (node (lf 8043708269824413548682) (lf 828750302701420570) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 69826371108926)) (node (node (lf 12013707411) (lf 8633995055385167888428) (lf 12013707411) (lf 12013707411)) (node (lf 132503030833297) (lf 666607517547266056) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698586323) (lf 828755800930730020) (lf 14698586323) (lf 14698586323)) (lf 3309873)) (node (node (lf 120409073868947) (lf 8265123228703135580212) (lf 120409073868947) (lf 120409073868947)) (node (lf 102816351084699) (lf 7453340364479616499720) (lf 102816351084699) (lf 102816351084699)) (node (lf 140202833862815) (lf 96764003287088) (lf 140202833862815) (lf 140202833862815)) (lf 981883684142137396))) (node (node (node (lf 1335443) (lf 116556286296075) (lf 1335443) (lf 1335443)) (node (lf 29140078338053) (lf 8855392020763685584954) (lf 29140078338053) (lf 29140078338053)) (node (lf 125907840311429) (lf 738671708655091732) (lf 125907840311429) (lf 125907840311429)) (lf 140203907735759)) (node (node (lf 7527046286980976582794) (lf 7822338307344378200092) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 97318390292645) (lf 1053958869091172436) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724033677) (lf 765696604954247194) (lf 114912724033677) (lf 114912724033677)) (lf 3227913)) (node (node (lf 12147925139) (lf 9371954890327439704108) (lf 12147925139) (lf 12147925139)) (node (lf 12282388627) (lf 828747002958528520) (lf 12282388627) (lf 12282388627)) (node (lf 117112149942421) (lf 792724799788285990) (lf 117112149942421) (lf 117112149942421)) (lf 3285391)) (node (node (lf 10805813403) (lf 1053941276905127988) (lf 10805813403) (lf 10805813403)) (node (lf 69823350956091) (lf 936823495189987336) (lf 69823350956091) (lf 69823350956091)) (node (lf 123710025113761) (lf 7453367415764194721854) (lf 123710025113761) (lf 123710025113761)) (lf 102266796335162))) (node (node (node (lf 11074084997) (lf 1053967666459263076) (lf 11074084997) (lf 11074084997)) (node (lf 12282355879) (lf 918839885153534016) (lf 12282355879) (lf 12282355879)) (node (lf 7047094343) (lf 7010456384819777716246) (lf 7047094343) (lf 7047094343)) (lf 62129789796400)) (node (node (lf 1695883) (lf 8634085118581622439964) (lf 1695883) (lf 1695883)) (node (lf 4228243499) (lf 1080983765390327898) (lf 4228243499) (lf 4228243499)) (node (lf 16040730831) (lf 891797395594592282) (lf 16040730831) (lf 16040730831)) (lf 3227925)) (node (node (lf 1237139) (lf 100067638706228) (lf 1237139) (lf 1237139)) (node (lf 105015777091763) (lf 6494001586253917896712) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526963769429) (lf 999890383050309670) (lf 66526963769429) (lf 66526963769429)) (lf 1026906486276390940)) (node (node (lf 6375858207) (lf 1026926280371372096) (lf 6375858207) (lf 6375858207)) (node (lf 140200551833775) (lf 666609716570521612) (lf 140200551833775) (lf 140200551833775)) (node (lf 15772442787) (lf 891820485338775620) (lf 15772442787) (lf 15772442787)) (lf 131953610285168))) (node (node (node (lf 1368199) (lf 7527082315773431414812) (lf 1368199) (lf 1368199)) (node (lf 96768164659336) (lf 1053947873974894656) (lf 96768164659336) (lf 96768164659336)) (node (lf 50033081294923) (lf 909828289865531414) (lf 50033081294923) (lf 50033081294923)) (lf 1859795)) (node (node (lf 5436219409) (lf 8855247897879028072492) (lf 5436219409) (lf 5436219409)) (node (lf 62125695688749) (lf 1080992561483350122) (lf 62125695688749) (lf 62125695688749)) (node (lf 132505178595533) (lf 792721501253402656) (lf 132505178595533) (lf 132505178595533)) (lf 3195173)) (node (node (lf 828750302433935496) (lf 8855301945472603127860) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1515703) (lf 7305703361494888349704) (lf 1515703) (lf 1515703)) (node (lf 120410617757850) (lf 909820589123387434) (lf 120410617757850) (lf 120410617757850)) (lf 1026915282369413164)) (node (node (lf 10625612834976808796176) (lf 116560447340628) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12953575585) (lf 720652912099065868) (lf 12953575585) (lf 12953575585)) (node (lf 15973761190) (lf 1071965570348154950) (lf 15973761190) (lf 15973761190)) (lf 1080966174479351866)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981896878281670732) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 139650191573112) (lf 11476967587) (lf 11476967587)) (node (lf 8338874188302428700867) (lf 7674755338759085572108) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1957999)) (node (node (lf 80999653353768227677749252) (lf 8043618171436002656284) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8633913991695816810634) (lf 8855419056655101018196) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8634058124478159274122) (lf 828752501724708890) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 17114579134)) (node (node (lf 12013756563) (lf 8412670155297269645356) (lf 12013756563) (lf 12013756563)) (node (lf 132504104607889) (lf 6272568599774962565128) (lf 132504104607889) (lf 132504104607889)) (node (lf 1728707) (lf 792723700276658212) (lf 1728707) (lf 1728707)) (lf 3350935)) (node (node (lf 8043618171440365453450) (lf 981883682867068980) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1532077) (lf 7305793433487435923464) (lf 1532077) (lf 1532077)) (node (lf 140202699612319) (lf 936856486981271620) (lf 140202699612319) (lf 140202699612319)) (lf 1053941277911760948))) (node (node (node (lf 1089541) (lf 1026940571136852058) (lf 1089541) (lf 1089541)) (node (lf 12148056227) (lf 8855419042361449857082) (lf 12148056227) (lf 12148056227)) (node (lf 1026932878448541828) (lf 792714904183635988) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 16040943791)) (node (node (lf 385041) (lf 9371864809538799108124) (lf 385041) (lf 385041)) (node (lf 11611234445) (lf 8412724223781565628506) (lf 11611234445) (lf 11611234445)) (node (lf 114362968211596) (lf 792718202718519322) (lf 114362968211596) (lf 114362968211596)) (lf 3195149)) (node (node (lf 10537312389) (lf 9371999926323713490988) (lf 10537312389) (lf 10537312389)) (node (lf 1482805) (lf 6493974564656153624584) (lf 1482805) (lf 1482805)) (node (lf 117112082825364) (lf 909828290939273254) (lf 117112082825364) (lf 117112082825364)) (lf 3219847)) (node (node (lf 10537312397) (lf 1144013269855305780) (lf 10537312397) (lf 10537312397)) (node (lf 11732696719070832476190) (lf 1071931485487562760) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 123709957996704) (lf 7674737351848366751806) (lf 123709957996704) (lf 123709957996704)) (lf 116560447496276))) (node (node (node (lf 13221601413) (lf 125353654681700) (lf 13221601413) (lf 13221601413)) (node (lf 11879637157) (lf 8634031095177303195712) (lf 11879637157) (lf 11879637157)) (node (lf 7047012361) (lf 8191048005539336503318) (lf 7047012361) (lf 7047012361)) (lf 16175186128)) (node (node (lf 1433759) (lf 8634103132980131954716) (lf 1433759) (lf 1433759)) (node (lf 11879702699) (lf 8855464099248444571744) (lf 11879702699) (lf 11879702699)) (node (lf 14966972615) (lf 999883785980543002) (lf 14966972615) (lf 14966972615)) (lf 3277079)) (node (node (lf 12282159251) (lf 8043618184630142189620) (lf 12282159251) (lf 12282159251)) (node (lf 101717107859607) (lf 747672310840082440) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232909840411) (lf 909828291207708714) (lf 52232909840411) (lf 52232909840411)) (lf 85770967646236)) (node (node (lf 10671579287) (lf 1144019870683217984) (lf 10671579287) (lf 10671579287)) (node (lf 9371810785588751548574) (lf 828744804203675660) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 55531914428452) (lf 936856481612562500) (lf 55531914428452) (lf 55531914428452)) (lf 864793392096739386))) (node (node (node (lf 9731907717) (lf 8633886960198017777692) (lf 9731907717) (lf 9731907717)) (node (lf 1400875) (lf 8412670172889455689804) (lf 1400875) (lf 1400875)) (node (lf 58829979607107) (lf 8191210135125922136086) (lf 58829979607107) (lf 58829979607107)) (lf 8523817079)) (node (node (lf 14026940557) (lf 954863188104085548) (lf 14026940557) (lf 14026940557)) (node (lf 62126769446929) (lf 5534653800828964536328) (lf 62126769446929) (lf 62126769446929)) (node (lf 132505178579089) (lf 7305766425083811184672) (lf 132505178579089) (lf 132505178579089)) (lf 3227943)) (node (node (lf 101165808402568) (lf 8265060178308352278580) (lf 101165808402568) (lf 101165808402568)) (node (lf 34638576050203) (lf 8781442887394336833544) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825498701915) (lf 999892582073565226) (lf 69825498701915) (lf 69825498701915)) (lf 94566053412875)) (node (node (lf 10625756967207516209168) (lf 1080983769551077466) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 12953526433) (lf 828753600296828940) (lf 12953526433) (lf 12953526433)) (node (lf 66528037642341) (lf 114356189331536) (lf 66528037642341) (lf 66528037642341)) (lf 102263910498362)))) (node (node (node (node (lf 1335429) (lf 112158239719435) (lf 1335429) (lf 1335429)) (node (lf 12013854883) (lf 8412580091001303466042) (lf 12013854883) (lf 12013854883)) (node (lf 6778626117) (lf 999876089399148556) (lf 6778626117) (lf 6778626117)) (lf 13503584177088541343790)) (node (node (lf 81000834017453136196747268) (lf 9371783744745506291740) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 26941055131685) (lf 8634085149367948017748) (lf 26941055131685) (lf 26941055131685)) (node (lf 42336231399437) (lf 828753601236353050) (lf 42336231399437) (lf 42336231399437)) (lf 3195139)) (node (node (lf 46731190509587) (lf 8265123224305089069100) (lf 46731190509587) (lf 46731190509587)) (node (lf 3959840803) (lf 7305586267904576503816) (lf 3959840803) (lf 3959840803)) (node (lf 1744981) (lf 909817290588504100) (lf 1744981) (lf 1744981)) (lf 3293511)) (node (node (lf 18143888236557) (lf 8855446060660679245876) (lf 18143888236557) (lf 18143888236557)) (node (lf 1581213) (lf 7674737322161552801800) (lf 1581213) (lf 1581213)) (node (lf 1843297) (lf 111063023157322) (lf 1843297) (lf 1843297)) (lf 98964099989511))) (node (node (node (lf 1409392645) (lf 119856096542810) (lf 1409392645) (lf 1409392645)) (node (lf 12148056197) (lf 8855446063959214129210) (lf 12148056197) (lf 12148056197)) (node (lf 1468216364241534982) (lf 891794095985967124) (lf 1468216364241534982) (lf 1468216364241534982)) (lf 17114718383)) (node (node (lf 81605370723245044590002182) (lf 954848890963263516) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11611185293) (lf 9371954915616207143002) (lf 11611185293) (lf 11611185293)) (node (lf 6375989323) (lf 101165405241370) (lf 6375989323) (lf 6375989323)) (lf 3162383)) (node (node (lf 14295670933) (lf 864791196093382708) (lf 14295670933) (lf 14295670933)) (node (lf 29140413874196) (lf 720650714149552136) (lf 29140413874196) (lf 29140413874196)) (node (lf 14161600663) (lf 101166210678822) (lf 14161600663) (lf 14161600663)) (lf 100066027339787)) (node (node (lf 2214846487) (lf 1008908583326974010) (lf 2214846487) (lf 2214846487)) (node (lf 106115691372703) (lf 6051198665889813790732) (lf 106115691372703) (lf 106115691372703)) (node (lf 1876195) (lf 8781560010671462629438) (lf 1876195) (lf 1876195)) (lf 123157516910603))) (node (node (node (lf 7231862348606289805445) (lf 128652189565034) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11879637129) (lf 8265123235300205346880) (lf 11879637129) (lf 11879637129)) (node (lf 7047159877) (lf 828753600967917590) (lf 7047159877) (lf 7047159877)) (lf 16174940336)) (node (node (lf 1140957193) (lf 8855491083462813499420) (lf 1140957193) (lf 1140957193)) (node (lf 11745452199) (lf 1080987063925211232) (lf 11745452199) (lf 11745452199)) (node (lf 53331750412365) (lf 738678305724858400) (lf 53331750412365) (lf 53331750412365)) (lf 3244315)) (node (node (lf 12416376981) (lf 8855274923874838855732) (lf 12416376981) (lf 12416376981)) (node (lf 855785096552530070) (lf 828755799051681800) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 50033282596890) (lf 7453340383171314171946) (lf 50033282596890) (lf 50033282596890)) (lf 100067101958188)) (node (node (lf 14966579351) (lf 1080976072969683020) (lf 14966579351) (lf 14966579351)) (node (lf 1581121) (lf 828747003226963980) (lf 1581121) (lf 1581121)) (node (lf 125909249589412) (lf 909835982286176326) (lf 125909249589412) (lf 125909249589412)) (lf 954865384912748602))) (node (node (node (lf 106507) (lf 837769596718497820) (lf 106507) (lf 106507)) (node (lf 58827831894059) (lf 981896877006602316) (lf 58827831894059) (lf 58827831894059)) (node (lf 113813212455107) (lf 891795195497594902) (lf 113813212455107) (lf 113813212455107)) (lf 8121139288)) (node (node (lf 14027202705) (lf 1080963977670688812) (lf 14027202705) (lf 14027202705)) (node (lf 11879702701) (lf 828739306377019400) (lf 11879702701) (lf 11879702701)) (node (lf 1080978823360118928) (lf 7674737335355692335136) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3195179)) (node (node (lf 50031738724379) (lf 918833288083767348) (lf 50031738724379) (lf 50031738724379)) (node (lf 32438948806682) (lf 909828288926007304) (lf 32438948806682) (lf 32438948806682)) (node (lf 69825364451359) (lf 101166881767472) (lf 69825364451359) (lf 69825364451359)) (lf 100067638149131)) (node (node (lf 15100813471) (lf 1053965470321688672) (lf 15100813471) (lf 15100813471)) (node (lf 1597507) (lf 7453250294686092181516) (lf 1597507) (lf 1597507)) (node (lf 1925227) (lf 130849266532440) (lf 1925227) (lf 1925227)) (lf 954868679756480519))))) (node (node (node (node (node (lf 286725) (lf 1026926277485690944) (lf 286725) (lf 286725)) (node (lf 15100813457) (lf 125356540362852) (lf 15100813457) (lf 15100813457)) (node (lf 13624713411) (lf 8781442889593360089100) (lf 13624713411) (lf 13624713411)) (lf 58830449360938)) (node (node (lf 1269899) (lf 1008906382558887964) (lf 1269899) (lf 1269899)) (node (lf 129205167038635) (lf 8855464088253328293964) (lf 129205167038635) (lf 129205167038635)) (node (lf 129207314784459) (lf 999881586957287446) (lf 129207314784459) (lf 129207314784459)) (lf 69826908110942)) (node (node (lf 1812127763) (lf 7822284272944942678060) (lf 1812127763) (lf 1812127763)) (node (lf 11879686289) (lf 8781280757807751200776) (lf 11879686289) (lf 11879686289)) (node (lf 5704933443) (lf 87967910264864) (lf 5704933443) (lf 5704933443)) (lf 3211569)) (node (node (lf 120407060603027) (lf 8855392017465150701620) (lf 120407060603027) (lf 120407060603027)) (node (lf 12550758555) (lf 1071957875511640072) (lf 12550758555) (lf 12550758555)) (node (lf 17114603743) (lf 891809490222497840) (lf 17114603743) (lf 17114603743)) (lf 864790088797028363))) (node (node (node (lf 1204363) (lf 1008922874092453972) (lf 1204363) (lf 1204363)) (node (lf 29140078338083) (lf 918836586618650682) (lf 29140078338083) (lf 29140078338083)) (node (lf 125908377182403) (lf 693635712381304852) (lf 125908377182403) (lf 125908377182403)) (lf 17114734831)) (node (node (lf 6346382602072256233604) (lf 8855301932278463594524) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26391299309580) (lf 8855464092651374805076) (lf 26391299309580) (lf 26391299309580)) (node (lf 114912724082885) (lf 828755800259641370) (lf 114912724082885) (lf 114912724082885)) (lf 3318163)) (node (node (lf 10182836931262867980292) (lf 9371927868729675431980) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12148170899) (lf 6125012661583527231496) (lf 12148170899) (lf 12148170899)) (node (lf 48384216547348) (lf 7305676356389798494246) (lf 48384216547348) (lf 48384216547348)) (lf 3277151)) (node (node (lf 15944663597068) (lf 1026919679140855860) (lf 15944663597068) (lf 15944663597068)) (node (lf 1564735) (lf 7674755336560062316552) (lf 1564735) (lf 1564735)) (node (lf 53332622835744) (lf 12348883032) (lf 53332622835744) (lf 53332622835744)) (lf 1144013270727770164))) (node (node (node (lf 4630814725) (lf 1026943869671735392) (lf 4630814725) (lf 4630814725)) (node (lf 1324083581831888902) (lf 1080966173204283450) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 7047012421) (lf 81370840498196) (lf 7047012421) (lf 7047012421)) (lf 62129856716849)) (node (node (lf 1695889) (lf 981870488727535644) (lf 1695889) (lf 1695889)) (node (lf 4228259887) (lf 8855491117547673960538) (lf 4228259887) (lf 4228259887)) (node (lf 14027448523) (lf 7305793443383040573466) (lf 14027448523) (lf 14027448523)) (lf 3326223)) (node (node (lf 1252017190627065862) (lf 1026920782679015476) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12416622741) (lf 738665111585325064) (lf 12416622741) (lf 12416622741)) (node (lf 14899789974) (lf 8781541983078813581350) (lf 14899789974) (lf 14899789974)) (lf 954848891969896476)) (node (node (lf 6375596059) (lf 954868686333313088) (lf 6375596059) (lf 6375596059)) (node (lf 140200551866551) (lf 7010429357724455305228) (lf 140200551866551) (lf 140200551866551)) (node (lf 1859779) (lf 1071961172301512766) (lf 1859779) (lf 1859779)) (lf 128655075401834))) (node (node (node (lf 581639) (lf 774704905868115996) (lf 581639) (lf 581639)) (node (lf 12416589961) (lf 9371954901322555981888) (lf 12416589961) (lf 12416589961)) (node (lf 7047094281) (lf 828759098526138390) (lf 7047094281) (lf 7047094281)) (lf 811059)) (node (node (lf 3288473609) (lf 819754099771080748) (lf 3288473609) (lf 3288473609)) (node (lf 16040583343) (lf 1080989262948466788) (lf 16040583343) (lf 16040583343)) (node (lf 62127843418129) (lf 765699903489130528) (lf 62127843418129) (lf 62127843418129)) (lf 3244321)) (node (node (lf 12416458901) (lf 8265006135112823734324) (lf 12416458901) (lf 12416458901)) (node (lf 12416639157) (lf 8191120055436793167880) (lf 12416639157) (lf 12416639157)) (node (lf 122060489244874) (lf 891806190613872682) (lf 122060489244874) (lf 122060489244874)) (lf 981879286095626284)) (node (node (lf 53328528777233) (lf 1026937275487649876) (lf 53328528777233) (lf 53328528777233)) (node (lf 4362469408) (lf 828750301761896460) (lf 4362469408) (lf 4362469408)) (node (lf 15235342503) (lf 108858631192646) (lf 15235342503) (lf 15235342503)) (lf 1053944576715079738)))) (node (node (node (node (lf 286739) (lf 1144019866924613643) (lf 286739) (lf 286739)) (node (lf 2617548835) (lf 1144042960427401322) (lf 2617548835) (lf 2617548835)) (node (lf 15235342531) (lf 855760900920426508) (lf 15235342531) (lf 15235342531)) (lf 130857655943338)) (node (node (lf 24740957921293) (lf 100066028093468) (lf 24740957921293) (lf 24740957921293)) (node (lf 129205167022243) (lf 1080976068808933452) (lf 129205167022243) (lf 129205167022243)) (node (lf 8634004080183119200394) (lf 7010483408616565243930) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 140203773386943)) (node (node (lf 14161191059) (lf 918828890037256236) (lf 14161191059) (lf 14161191059)) (node (lf 12953460881) (lf 8191020976244990836744) (lf 12953460881) (lf 12953460881)) (node (lf 14295916739) (lf 7010528450110397169700) (lf 14295916739) (lf 14295916739)) (lf 3162431)) (node (node (lf 6862900449933387776138) (lf 8412697181293080428596) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 855786745484361882) (lf 7674701293364533772296) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14967070927) (lf 1071953475720118320) (lf 14967070927) (lf 14967070927)) (lf 1008905281637974068))) (node (node (node (lf 1597587) (lf 116557561659476) (lf 1597587) (lf 1597587)) (node (lf 55528894341157) (lf 954865383637680186) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377182341) (lf 828753600833699860) (lf 125908377182341) (lf 125908377182341)) (lf 140203907735727)) (node (node (lf 7527046286980775231620) (lf 8412634117704157593628) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879686315) (lf 9371999948313946046548) (lf 11879686315) (lf 11879686315)) (node (lf 114362968260804) (lf 765696606027989018) (lf 114362968260804) (lf 114362968260804)) (lf 3260681)) (node (node (lf 14295408787) (lf 8634103141776224976940) (lf 14295408787) (lf 14295408787)) (node (lf 12550824099) (lf 7305604282303086018568) (lf 12550824099) (lf 12550824099)) (node (lf 14295908548) (lf 855785095410728998) (lf 14295908548) (lf 14295908548)) (lf 3309935)) (node (node (lf 10537361557) (lf 9371999930721760002100) (lf 10537361557) (lf 10537361557)) (node (lf 69823350956079) (lf 936823496263729160) (lf 69823350956079) (lf 69823350956079)) (node (lf 15101313232) (lf 7674728344649111994430) (lf 15101313232) (lf 15101313232)) (lf 105565330604043))) (node (node (node (lf 13221568645) (lf 1080989264223535204) (lf 13221568645) (lf 13221568645)) (node (lf 1433767) (lf 8043735284817523802176) (lf 1433767) (lf 1433767)) (node (lf 5436399625) (lf 7305604289999667413014) (lf 5436399625) (lf 5436399625)) (lf 62129789599792)) (node (node (lf 1302663) (lf 8855446047466539712540) (lf 1302663) (lf 1302663)) (node (lf 7449468971) (lf 9372026973210245202010) (lf 7449468971) (lf 7449468971)) (node (lf 13893198023) (lf 7674755346455666966554) (lf 13893198023) (lf 13893198023)) (lf 3162391)) (node (node (lf 12282224791) (lf 1144014372990861364) (lf 12282224791) (lf 12282224791)) (node (lf 101717107957927) (lf 828753600028393480) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120901717) (lf 91266445148198) (lf 8120901717) (lf 8120901717)) (lf 1053928084040663068)) (node (node (lf 10805829787) (lf 1053947878135644224) (lf 10805829787) (lf 10805829787)) (node (lf 140200551833759) (lf 666609717644263436) (lf 140200551833759) (lf 140200551833759)) (node (lf 57731139018789) (lf 8781541999571487998020) (lf 57731139018789) (lf 57731139018789)) (lf 12214952056))) (node (node (node (lf 1630343) (lf 8043591149838238384156) (lf 1630343) (lf 1630343)) (node (lf 101166211170440) (lf 1080969471739166784) (lf 101166211170440) (lf 101166211170440)) (node (lf 50032947060803) (lf 101165136805910) (lf 50032947060803) (lf 50032947060803)) (lf 1859763)) (node (node (lf 9731940489) (lf 810742498980167724) (lf 9731940489) (lf 9731940489)) (node (lf 62126769446959) (lf 1144042956669255786) (lf 62126769446959) (lf 62126769446959)) (node (lf 132506252353743) (lf 891813892027105312) (lf 132506252353743) (lf 132506252353743)) (lf 3227941)) (node (node (lf 87970997764232) (lf 864790092555223092) (lf 87970997764232) (lf 87970997764232)) (node (lf 1515701) (lf 7453277314084833198088) (lf 1515701) (lf 1515701)) (node (lf 999919527894007962) (lf 909820590197129258) (lf 999919527894007962) (lf 999919527894007962)) (lf 1053936877918584843)) (node (node (lf 10625756950164884652048) (lf 1144030865799495764) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 106115691389089) (lf 7453223273088327909388) (lf 106115691389089) (lf 106115691389089)) (node (lf 15168225446) (lf 936859779073704010) (lf 15168225446) (lf 15168225446)) (lf 102262634921991)))) (node (node (node (node (lf 1106053) (lf 1080976069815566412) (lf 1106053) (lf 1106053)) (node (lf 12013838499) (lf 7822284280641524072506) (lf 12013838499) (lf 12013838499)) (node (lf 1613893) (lf 909804096448970764) (lf 1613893) (lf 1613893)) (lf 69826572574827)) (node (node (lf 81000833945388945089052676) (lf 8412553052910864777244) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8633913990596238000266) (lf 981901275053113428) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1679437) (lf 7305649328194964455450) (lf 1679437) (lf 1679437)) (lf 140203706269886)) (node (node (lf 14161240211) (lf 8634031084182186917932) (lf 14161240211) (lf 14161240211)) (node (lf 8855301943827497320592) (lf 6493929528659879837704) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1728659) (lf 7231979450987862016036) (lf 1728659) (lf 1728659)) (lf 3211591)) (node (node (lf 8043618172539877081226) (lf 9371927873127721943092) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1532061) (lf 882780299661443080) (lf 1532061) (lf 1532061)) (node (lf 17114587343) (lf 107764488273988) (lf 17114587343) (lf 17114587343)) (lf 1053941278180196404))) (node (node (node (lf 872488965) (lf 1080983766396960858) (lf 872488965) (lf 872488965)) (node (lf 15369281699) (lf 981886981401952314) (lf 15369281699) (lf 15369281699)) (node (lf 1026937276495052932) (lf 101165002588180) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 140203773485263)) (node (node (lf 253963) (lf 8265096193911231774748) (lf 253963) (lf 253963)) (node (lf 11879686309) (lf 8634085152666482901082) (lf 11879686309) (lf 11879686309)) (node (lf 5436465227) (lf 8781442897289941483546) (lf 5436465227) (lf 5436465227)) (lf 3244301)) (node (node (lf 14295474325) (lf 1080958476622889004) (lf 14295474325) (lf 14295474325)) (node (lf 29140480991253) (lf 828750301493461000) (lf 29140480991253) (lf 29140480991253)) (node (lf 14295793812) (lf 936849888703545382) (lf 14295793812) (lf 14295793812)) (lf 12214951943)) (node (node (lf 720662262378037388) (lf 864793395250855994) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115691405495) (lf 1071931485487693832) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101198496) (lf 891817185730150462) (lf 15101198496) (lf 15101198496)) (lf 119858981978123))) (node (node (node (lf 11074183301) (lf 1144039658134208523) (lf 11074183301) (lf 11074183301)) (node (lf 12416508069) (lf 8855392024062220468288) (lf 12416508069) (lf 12416508069)) (node (lf 5973352517) (lf 7305631311597431685142) (lf 5973352517) (lf 5973352517)) (lf 16175186096)) (node (node (lf 1695903) (lf 8855464061865049227292) (lf 1695903) (lf 1695903)) (node (lf 11879702695) (lf 1026943868396666976) (lf 11879702695) (lf 11879702695)) (node (lf 16040714439) (lf 84669375381530) (lf 16040714439) (lf 16040714439)) (lf 3293463)) (node (node (lf 12282224791) (lf 8264979113515059462196) (lf 12282224791) (lf 12282224791)) (node (lf 105015642841239) (lf 8191102041038283653128) (lf 105015642841239) (lf 105015642841239)) (node (lf 51683154083914) (lf 101166478983210) (lf 51683154083914) (lf 51683154083914)) (lf 85769960259595)) (node (node (lf 12819095707) (lf 954875283403079756) (lf 12819095707) (lf 12819095707)) (node (lf 9371810785588751483038) (lf 7305586270103599759372) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 57181383196708) (lf 999906875724726340) (lf 57181383196708) (lf 57181383196708)) (lf 864793387331960843))) (node (node (node (lf 1122437) (lf 8855247889082935050268) (lf 1122437) (lf 1122437)) (node (lf 25841543503907) (lf 954875279242330188) (lf 25841543503907) (lf 25841543503907)) (node (lf 99739700883462732043010058) (lf 7305793441184017317910) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 66528440295513)) (node (node (lf 14026940553) (lf 981884785868357676) (lf 14026940553) (lf 14026940553)) (node (lf 11215908654132681342992) (lf 5903588682303826657288) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 132506252353681) (lf 855771896036704288) (lf 132506252353681) (lf 132506252353681)) (lf 3260711)) (node (node (lf 101165808386184) (lf 8412634130898297126964) (lf 101165808386184) (lf 101165808386184)) (node (lf 34088820293674) (lf 855785093397463048) (lf 34088820293674) (lf 34088820293674)) (node (lf 53332690034719) (lf 93465468403754) (lf 53332690034719) (lf 53332690034719)) (lf 94567329103916)) (node (node (lf 10805829789) (lf 119858982223962) (lf 10805829789) (lf 10805829789)) (node (lf 12953460897) (lf 7305658327697637818380) (lf 12953460897) (lf 12953460897)) (node (lf 7584161893) (lf 1071971067906162768) (lf 7584161893) (lf 7584161893)) (lf 1144016568389681163)))) (node (node (node (node (lf 1597573) (lf 112159515148364) (lf 1597573) (lf 1597573)) (node (lf 15235080355) (lf 8855301948771138011194) (lf 15235080355) (lf 15235080355)) (node (lf 6778691653) (lf 76972793987084) (lf 6778691653) (lf 6778691653)) (lf 16175194347)) (node (node (lf 112709673787525) (lf 7822284264148849655836) (lf 112709673787525) (lf 112709673787525)) (node (lf 26941055131661) (lf 8855446078252865290324) (lf 26941055131661) (lf 26941055131661)) (node (lf 43985633099844) (lf 7305658335394219212826) (lf 43985633099844) (lf 43985633099844)) (lf 3227907)) (node (node (lf 46732801122323) (lf 8412697176895033917484) (lf 46732801122323) (lf 46732801122323)) (node (lf 3959840787) (lf 7453160220494521352200) (lf 3959840787) (lf 3959840787)) (node (lf 48933972369429) (lf 936838888352776228) (lf 48933972369429) (lf 48933972369429)) (lf 3195211)) (node (node (lf 15944730714125) (lf 1008905280631341108) (lf 15944730714125) (lf 15944730714125)) (node (lf 1482925) (lf 891787498916200456) (lf 1482925) (lf 1482925)) (node (lf 53332690018337) (lf 111063023288394) (lf 53332690018337) (lf 53332690018337)) (lf 98965107179572))) (node (node (node (lf 2483134469) (lf 1144034161180262490) (lf 2483134469) (lf 2483134469)) (node (lf 15369412773) (lf 1008908579166224442) (lf 15369412773) (lf 15369412773)) (node (lf 1630403) (lf 891794097059708948) (lf 1630403) (lf 1630403)) (lf 9372026984762365821102)) (node (node (lf 1187979) (lf 9371900838335818137628) (lf 1187979) (lf 1187979)) (node (lf 792728653582860428) (lf 8634103167064992415834) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449731147) (lf 101165405372442) (lf 7449731147) (lf 7449731147)) (lf 3211535)) (node (node (lf 117110136283269) (lf 918834391621926964) (lf 117110136283269) (lf 117110136283269)) (node (lf 3557064724) (lf 6272631650169745866760) (lf 3557064724) (lf 3557064724)) (node (lf 14966907031) (lf 1071957877524906022) (lf 14966907031) (lf 14966907031)) (lf 100066028249116)) (node (node (lf 4228128799) (lf 1026922981836488762) (lf 4228128799) (lf 4228128799)) (node (lf 140200686117047) (lf 6124985642184786214924) (lf 140200686117047) (lf 140200686117047)) (node (lf 15772459235) (lf 936853182003937342) (lf 15772459235) (lf 15772459235)) (lf 123157517262944))) (node (node (node (lf 1105927) (lf 1144042956669141003) (lf 1105927) (lf 1105927)) (node (lf 12416508041) (lf 8412697187890150195264) (lf 12416508041) (lf 12416508041)) (node (lf 5973254153) (lf 7305658333195195957270) (lf 5973254153) (lf 5973254153)) (lf 974947)) (node (node (lf 2214731789) (lf 1053928082765594652) (lf 2214731789) (lf 2214731789)) (node (lf 12819226795) (lf 1144037459111116896) (lf 12819226795) (lf 12819226795)) (node (lf 62127843434573) (lf 828753601639006240) (lf 62127843434573) (lf 62127843434573)) (lf 3277083)) (node (node (lf 10805764233) (lf 837768494790950964) (lf 10805764233) (lf 10805764233)) (node (lf 828762948696850582) (lf 7010528434717234380808) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 423388398255423514) (lf 7674701312056231444522) (lf 423388398255423514) (lf 423388398255423514)) (lf 100067101212683)) (node (node (lf 14966841503) (lf 112162400829516) (lf 14966841503) (lf 14966841503)) (node (lf 35738356162593) (lf 7010456379322219577356) (lf 35738356162593) (lf 35738356162593)) (node (lf 125909249589412) (lf 909835983359918150) (lf 125909249589412) (lf 125909249589412)) (lf 981886979388424203))) (node (node (node (lf 221195) (lf 864791194482769948) (lf 221195) (lf 221195)) (node (lf 90067113590792198824411146) (lf 8412724216084984234060) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 120410416455883) (lf 8191246163922941165590) (lf 120410416455883) (lf 120410416455883)) (lf 8121024600)) (node (node (lf 7674638256168252833928) (lf 100067101835308) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 132503030849709) (lf 7305541231908302716936) (lf 132503030849709) (lf 132503030849709)) (node (lf 1080987069898670224) (lf 891800693055733792) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3244331)) (node (node (lf 50031738707987) (lf 9371864822732938641460) (lf 50031738707987) (lf 50031738707987)) (node (lf 12819325107) (lf 936849886690279432) (lf 12819325107) (lf 12819325107)) (node (lf 12913153249393756454942) (lf 7305766433879904206896) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 100067638861876)) (node (node (lf 10805813393) (lf 1080987068085960800) (lf 10805813393) (lf 10805813393)) (node (lf 4765294659) (lf 765688908372852748) (lf 4765294659) (lf 4765294659)) (lf 61030076604459) (lf 954868679756480523))))))
set_option maxRecDepth 524288 in
private def p25962 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b3435b4eff8b8a17ba35dc2a10d753bf601b8ec89df71b3c73c4ef99c5e005277bc4c909f53bd618d83769de710142194ef1806210d271bc2c50c8a38dc1234eef8d7a39ba776c52302513bae1b883d89dd30f6c1c883d89cc339843644ee78c2216fc2e682429dcb085c1214ee38d1e0f5a770c3d31dbf0f4417386909dbb183c52a4edb8d1e0b9c1ec4ed99d6a1b5473c4007812a001c1404ed7812a1adc76ac6ad1d913b4e07a84ad01553b4620284369d5b3ab476446bb807e084404a86bb05013b3e36981448df7020414e82110df53b1606583d09d5f102c20486729d0b0f441e982e71d07161c3484e618d9e0512377c6ef0dfd1bde37b8e2f02891c1e02981b30e0d38d60d980a69c63019471a46fb85861bea39ac07d1d051b1603286c48e67037c7424731837a398237ac0650de909fe040827e801f0b1c007472f837a3b120a3c1bd028d09160de82448e5b01f4757472b88ca38c20c0c07f0301026603e8098813b01f404e428181020a020c1c07f0305025603e809488f3020c23c443d80ce10f20a4c06302910516031814488ef020c23b409780fa025a04dc07d01351ca6272849e88f7020c23d428381020a0a34fc7310d3d1bbe39886ee8d9b1cc436646bd8e661af234dc7330d351c5638a872a8e4f1ca439746ed8e5a1c9a374c72d0dd11a7639a869c8d471cd437640158d46005234fc69f00291a7634e80148d371a6c00a407381ca01840394eb580ca3ad273cc10700c639e2766c1bb1d9938fe0448e3e9c8302247204e3b811238ea710c0fb1c411236045848c815f021405740ab810a02aa247c08b091d124e04584928533022414c429181120a42149c08905250a5604482949c230224708429781120a5a054c0850151029e04280a6815b02140564e09810e38220c8c0870321063e043818e832b021c0ca4e9185ce3a6237dc6fb050101ce74880729d9b01fc082819b03013b2e2e580329d1b039c746470781e2021415e80a68dfb1c1c37e4ea3838a01947514ec980c201ca763c59b1cc7144c2b646f585a207141ba8e63076a1bd439887109c6b398c13d8e348df301f407082a3007e0252352c0150d4a1be2762c1030289384e0a581188d870224709424780ca091a05ec6c301793aa60328ea89d8703f4760c4cb01b53a0e74180989d7f0c0406d4ebd8606036a75dc3df03d93ae61b6835a9d6f15c42a44eb58596398a38bc7170e3f1cd438f4eb381120b5406d449181161242186c30d01b5125604584949d6313c432e4eaf806e0262756c6ad0dfd1b1e36380bc828f01840a346bd8d7a02f2362c6c5048d39ae0308e6a9d571ab43844e6b807601ca122c0e5058a0012007c3df05f5001603080050e521be4122800f000e39aa002c0610d621b5c00247138e5a1c4a754c107038602041ba81811d461b4c36e4e71802a02f4738869c9ceb022473a4e839d0602f235fc6bf017939ce1ba80bd1ce60602753c2db0ca93a4674881ec9d4b1ab435b4ea3820e051213fc37504fd3a8616c83d69d17020413f4703875a0f8235dc7030e521aea15cc08501e60ae47454e9f841216da352c7290d4938ce18d833a8df71bec71982f69d3b13c432d4e9b86360de274cc4cd01b53a060778e809d2f0c6c19c4e958e661bea749c7310de93a4637386ad8e621ab2746c0651d191a8603186a09d1f0db41e94e8d807201ca35ac7350d691c1638282f89d17014c0534e898e6a1bf2743c0651cc53a160dd819d017a025c741c6bd0e661aca740c0850092029a360c6c101791c6639887189cff1be4394871c800b01cc00281448e0f1cd43834e7d811639ee26380da8e1b1c3405e46d38e621b4a386c6d30e621b02353c6a70e191b3e39986ce9cdb018c7364e6180c600ec0728073017a398435446df8e5a1b7a71ace3505ed39e60e181449cef0b8c1af46f18e661bc236dc7350db539d610a82989ce71b6c738c7350d7d0fc61f883d69cdf1b8c0f74193810e064a736c1070d4302f436086a10da6051a36ac6d50e5a1bda735c14500e639a636787330d511b2e39a86ca9c5b022c7164e678d4e1be2732c5bb0c011b1637c80bd0d4e1b120cbc087032d398e1098244832f04440cb4705817a1c14730c7330d79397e043819687ab19d433d43d387aa03541e94e5d8c4e1a4a10fc5fb0cf1087610e821f0ce5396e27485a29cb301e40ba4e5782a60d7a72ac4170969394e0be81a29ca319d43454e4f842e00ca726c5050ab1392e2858e49826e14c2723c11b067539160f483e29c8713d432d4305862a0c1406d4e4185be0a4271fc2dd0525140621484ae89f313e406385009c7b006c01784329c77085415882909c37103470d4e398116133c2068494975b38e45d6844d173d38e67188baf08a22e7271bc2f91c6b1bc4719c7330e091c3e399870e9c63118c2258ba29c5f1cb436a4219819a034c0194217842e08643394e2d89a21252715c6550cba0b6c714c4d901b5389e33685429c4b15d42d34e2392160e545104e218b5a132c27f4e1f81aa083270ec3f701f20c5a70dc08b099e123270cc23f0bc1385e0458407094e131c2464e1588e2155a709c2e10529384610d82909c1f11c43024e0d8ce20db4128835e9c1711c42ae4e09822e0642288c50f0a2200ca703c67d1c0b198c19c4e0385e61942700c2f3054937fe27184e91501) (q (ReplayFast.packedGroup 6 0x19f23dacd5918160a7c6be47b382fa3ff239fc3a71cb91cde1d3869288df0e9c7e9431f89c6192a18ec66d0a9109e604580870ad501ce0dd8072824313a4325411d89ca168a048c41b0a49023e3e7837117be022c3b08c8f073a1cfc3df8c95011e3cdc3dc408f8f6a1cdc042807b0112021c0be85051e9e156404787b3012611bc5ed8bd3034e069413c8121023a3be4397408f897a05f439b808500f60224043900b0f9a40343e3827b08ea2f6c624837d011e02440e58667063e0c74301869d0c361afa64acffb0f7205f464a4ee78542069a64ac08b010a00640448087194e2f7413d82a10f8e32541cc8ee6a04308240b8501f8a16161c2a1500d811602247818085005600648064f0d81160224786501988421742647cc8f203140761178e96a0370c4432e5019873a1cfa647c76106e22f7c64787b51ff61ee40be8551010a02240438be5195a0a7c1508cb519360fdc1318174a02f185434450158c3e195a647c54d191e404e0918f72a02308fc2ed500f8a9a19f2806c437096511b6236846f1ce1402e045808509e212c2804c5bb0ba5401e04580870b0615aa802c54d1ee5400e23886009ff7022c0438ffaa00316ec13d8fff88e2181a7fec39d0eb13fee286856c995309ec6544bdf97be1f3a7fbc4db0c953fc613d837c9fd716f43394fe584f6180a7eec08b010e144c2c8856e9fb7022c0448f1e997302140438be997d23f72647c3990efd2f7e7f38bdf0f7130a61048fde984b30e40cf8c0e97d33f6c614819f17d12f7e0648ff11f123f943d680cb010a021c7f583d10e7e1ec40be8ff71e4a1f4c1d68c2517be0684647816119713fde06480bf041a3fda7f5cff11f123f943d68feb041216c42b88ffa9fbb3f746474ffb8e7e1ed47fcc17d1c993fae7f88f891fca02140438ff902c21cfc7f58fd69ff33fc47c48fe50f5a3fde39f8feb02fa02140438c27192606845f24ff382fa0de27f8cfe70f72046c7f287ad0e7e05f47fb87611fe20e643bf831b034e0cf4150837c9fe31eb408d8ff1027a3fca7fbc39f1fe53fd627f84b09fe738cc3bf4ff19fce1ee40ac811b1fca1eb439f87b50f6205f428281a30ab207a42b885b10f7d3fbe2ba85589fcf022c0438e629fcb1eb47f287cf1fce0324065839d07a13fb6411854d10653f9e1ce8fe69fd71ed42a687be9fcf3f9c72587b10f6a15343df82011e4a16c43e985711fd30eb47284fe78112021c65e8d5706ea364a7f2c085010e05840ae81b69fc7022c04284b09fc314142934fdf8b0e16c27eecc2503422f7a7edc19b033a2f1a7ecc19f17d93f5e61b8cbd033e30227eac05501553f4e13d83769fa3088411186729f433e8434dc3a301510196032820f0d353f3e25f840308791af604184bd0d792bde07080e915ed3f360eb838b031d3f2e07c8fc983a2036a7e3c0f903a6036a7e2c2d5055a3c5e10a82909aff33fc6db8d851afe074478b4d7f87f20fbc6bf4fbf80d63efa7e1c5bb0ba93f0617983e09f7f01bc2a34fbd8386041c0c04f1785b20f42776c0dd006e3c4c2d684fb03323c5a022c0451dd93eee04482df01b53ee63068e389f6f039c7644fb588021a743554fb3853e3ec61098e8a9f5f040c0cf8fad83863b3c36e81809f57016c0194fa98b8e19ca37ec2c305ee1bf4745470d837a1c340a44fa78cbe1a1a6b1c27b0c2e358a7d2c10b031d3e8e30b86888877143429744318862007c21d4fa181ea02aa7cfc05509563e7620384329f3714342984f99890e3cda7cbc50d0a693e5603e80811ec53e4e21485349f230c4432b4f8f8a1614ca7c6c66d0bb6176402d840908653e2e11b80329f13142c2984f878852177a7c2c15306b93e0e2df860a9f03121c2b34f7f882e14ba7bec1530a853dee2e180329ef315d42ad4f778cea19f27bac2df07ad3dce29386610cf93dc632f85d09edf170c2e080329edb14342b3418983123dae289856885ff0bfc1864f698c5e036a7b3c20303f2036a7b2c1e10b653d8e17982a69ec3048c0d34f5f874e0f8a143c2870c193d762df85da9eb7188432a4f5986360df27abc08301023d427aac4e509413d4e0f481a49ea316ec3034f4f8a0a15727a6c0650e3a1c6473386c10016091a661c083097e1af263ac08501e2036a62ac055015131362488495080e12d20e6c1cd038631d20e6c1cd189a072c66141cd839207140e68c549e2703ec7894c75838e071463a4ec183a603ec7604f4b834202527a4c5c50c153d1e02480a89e8b163c7a1c5130acd3d060ea8111031d3cfe2e2863e9e0f025478381ee9e7b0454191818e9e7719cc10b80330b82090a79cc1c902893cde28985810acd3cd60c78193022e159a003c6b51d12001a799c397014d3bfe77f863e9d9717347654f318bc619ca35dc19d0d753cbe2c385ae9ce702041668e729e5b040c37b8eb49e57142c2974f298c5a1a42793c06b03b6036a792c5870d293c8e31b86909cdf1b3c7374f218b7e176278fc6210c1d3c761cb83d69e370b2c10980810d893c6637f86d31d453c5e24b80969e2b037477e4f138b5a0832788c375038a0602714c2d903be3b0a377c1df1c510a0610882810dde08ca787c63f1e1b17143084f0b8c46036a748c1db00d63a42784c1ef012e3c1e35a86e49e0b3abc21b4073806e0674039435786ae19ca714c2e71c513c0e2df86109e03) (ReplayFast.packedGroup 6 0x21646f4475d855e3ad46b34733802201bc6cd801108d2117c38b870d0b5a01bc0358d011902373407281bd06da1d746dc8eeb0e66160c70b8dde8ebb01ac0378c81037a039403690431a891cce036806f1a8a034406783e907a23b6c1c08ded1ad212fc78d470d80de37942348dea800b0724002401180de01a40088bad174601bc0348347975a2ecc0378069175a112c5d740118e2e3efc03580690b5a05d438b88431f7e413c06980c100de01b40348025002e0d1c27e8b2b0022114422e8b950e1a10d457f87330eb92bee5978395031d1d76034806f0b5a2ce406780210cae2bec38d837104762c1459781af031e0e1c5b0836d053e1d72582c0df00d201bc0358b1d037a01b45a980d1019e06740f786e70dca1b4c36d8ea31f7a2e2c1b98ee28e3701b48244011802201a43868b04802301b40348b59165601bc034871b1746030406984fd004a005c219807d0b5a01ac034805f164a2cf40de80df162e194c5db82d30986004258bc0690b5a2cf406f80cf00422dcc09b85810322385c58b4b358b02385a382c2a30e091c6e0378069174611145cc40118d421c6c008843c965701bc0348b9f1416378257bc7190879282e0128017141610d2399c6530be11c3606080171f410d1e0378069068e1c346f08b9e8e1b0d1c03780690e1a2e5422e8ba28e1b01a4222845117310d1e38b88431f7e16b40678021002e008c25384ad068e0dc4386826115f62bdc0a0842904860ac41ca87c90e652bde0688023074606bc1cb82910e6701a457b80d1019e01b4035836d07a22d3458b8b2116aa2cec5818b3116ca2d245c8470d90861c5c7df8497094e12b41b884f10b5a034406780c116561c343e48afb062e0abc06880cf00da01a402f836d07a22d3459a8b5516762ea45818b4716621ccc5c84b4d80de01b40358069163a2d4c59c8aff165e2d845c58b49833a3aa259ac06d00d2017c2288b59167a2eac5828b4916662e4c399c2d10e652bee037806915f51c3606880c1072a0c5c3864b2b80da01a47f94733810612ec3994b1780da01ac0348451164a2d6459e8bab16660b140de8083097639b257dcb7316da11445b8470d80de01b4035806900be2db45a68b35162e2dbc57d81bd010612ec06f870d16d60e0c1c08b2b16b60b2c7364b7985422d6a585cb85088e2de238bd0391616413c4248069104a153c61f87171bc32e5c2238bb28e2f413c42488250a9e01a461f8bb1161601bc012801708661c5c5d6867e8e2f125c03480d3018213fc2538717175130fe8278849104a153c5858c3d88aa19fa588c4611bcd2c2e8278b112072136c424806f00d220942a78b0a9623413c4249039104a153c7804b0f8cc60cea585cb9f16132c2423284671bcd2c266f084691bc5210e421806900de2c2461f84691879210e421845508a6311a421c069161e413c5858849162217e45058842961701ac034816f0b5a2c342258b0aa09f168482785a28e371c6c38c8e2f0d8200240a2504f8aa2152c81c882aa09b16f42ed4733807e1cca825c66d0a894126034826ca08f01fc399504385a20012780c0d3018201bc6f28de109fe28948014717880612ec06980cf144a166c2a987170879366e780846908a6366a780cd9908aa369a2d0c06f00d2410c2d08b7b08ce366a648c1a11e012f865f08c91033e2faa5f0c1a103362f827c9c50b1f25411633a86868b431684233846520864112386c2d10e1941160378de68b43410c0378069208a15442a585a110562ce40b38f88a08b410c034806f173d410e226844f00d2112c5d947178e2e11da820c1c31cd92b1e0678021158e064281fc5050a493bae06880cf1dd540f611785d69e03025c7808128a07701bc0348b7b089a2e12801c0d3019e01bc03590030b3540e6037806b206b142c2a24f3f8bde3cfc2f850038a26151237bc6f7048d3fce174826c958f0e5c72f4a2580de01b431385f0941701bc03688dd8b7a17ba42cc20f05a6091a309c5c50c25205e203848c8fdb04140cf81828ac7158c72f47e98a2a104c33947c9835e3e921abcf251d06161c1738357203e1f243f687e9138228b431d83cf01b6153c40b88591449205e33080908f933c947418587078e0b9c3e683cb0f9218ec06d881713ba216627982070b65205e7418a0b0c2a197c801903486af3c94741835720720e9c3318631158e205c7f988dc902f3c9474182e70c7618c442c885b0b0e3d9c2d84357a0720dcc7928e8305ce18542c383570f9a1f244fa863b2006277440b81d10b61205e1e880db0417082c27985b286af3a0c2c38357099a16ba1abd01f1e4a17f481c8e830c2a161c3308357102e021441c88292006206425984170a9e149240bcf250b0e3a0c1739039079e40ec2d78f251d060b9c30a881701b6161c41bc0fb0b61205e40b9003106d40ee2d784f31f7e036a1abc4951c72171c28a83570a9140e679283a70b0e198c7b5817906f1282e3188a0aa03f3e247ef8159203d40de7b385b2a007197c80150359d0618544fa86311e6e282c2358600a067189c34850318a1619ca817c41f205b16ec2e8502b8cc2149a814c3bf0d29409e20e85f90ba140962e9865f0cf5408e0e88fba9ffb19d433c45218cca14842ea4f9d8b7a176264ac5db0bb2016c7ce4c8f81261292624c5750aad1efe02a80ae811f023c3d647b98aa2))) (q (q (ReplayFast.packedGroup 6 0xfbc35486ab0d6a3bb40e58de4804b009400b871b894e385c7cd84328d7b304c2348c108397072c35e45a180de01ac63e84691901091604e806f0489106617983e687f316b47df43e981ce01bc036806b18fa350c6db8005858a0012169c06f0236009400b82d3048a10cc21a85310cda09842ed42d387f20b2c17481e100de034406780c100da01ac0108b0907d2083478984f11c3a0abc1ca836d031e0f4416981cd08d235146408f2d1ad10fa61d1819900de0fe416582e903c20344067806d00d6008c0d6839706da0a441e882d308d235146408d69199a3aa46dc42d380de01b40358c7d182235fc6a180dd0d610b2e03782cb161212b412242cb8182005c05483a30155051e04e801100de051c67783e919d60b2c15d806f0182005c05585a11a010b2e037806b18ae040c0368ce10072017c012801717d601f406e82cb05a61adc04b849704c2336c735820f0d561a743658419025233e428e843285a701bc5f580dd05a50b2e0378beb01ba01ac62b806d19c200e40cc8be1059633d4358c1c920850b2e01080cf031e0dcc0378fcd19ca0b2c150826119b50b2e036806f19c2084c16580dd1d5a3a2a1f4c01100de01ac0a38c57020601b4670809d019e008474682c50d523a543678f3919ea0fa40cc86b117d62f847e6818f19ca0dcc7d946b1802202740a3806f07d206640358c57020601b46708e8d0d521b3c79c86b10d4e0b1407380c1002e029c14d83e305ed1686233846119fa12b467c43e980de01ac62b810300da338474686ab0d961ad40738039025214741f48cfd0b4233e42308d008b4301bc01280170866125c256809717d50fa603784671a01051e0a385b7028e0fa404e801101ca00e4037806b00be3b2435486cf0b421cbc63d45a18b420db43dd43e98022046c035806902d9051e06980d1019e0304037806b028e06f40dd81bf038231ac6278c7118fe2b1c1f4838307ae160c51284fe85a700e476a414785a6034c060873309f6125c04e801101ca00e4037806b1d921aa435586cf0d6a02cc0a38bd685a7034c060873309fe13ec04e801101ca00e403780d100d6005c01184ad09523b2435486ab0d9e0b4c15e8f3305221c6c63b81478206051a38dc03900de01b4035805f08c235146408ddf1ad2040c39542d381ca01bc06880c100be005c011871b0612194c79982910e620b4c3e48cc31b9211846ef47c99b9e11846f642d385a60b2c6b5473180de01b40358c5f1a82349c6848d4701060b3c25f87308e67027400880e500721ccc76a86e68e67167404e801101ca033c037806d00d600840f7819903421ccc5fb8be117ae063c1c38f2d17f51cce0cc80c1002e02a425684a90182066400b80a70336039401c80cf00de01b4035805f00420ad415e8395031e332464b8cab198e327c62784011cd6040c0d586aa813b01a40378011013a2dea395c401035502ce0d080b283570204109869c8167037c04b409d80de01a45cf806900de02cc28e8523172a06ac04e838b80d201ac08d816e813b01a4037806b163a040c0368b53019e00841fa8b49028a1b5c733809d165e063c59e838717162d841688e86813b01a4037806b163a040c0a286d10d961ad401280170866125c0368b53018201fc04e8aff1f3e12b40538b9b173a0ad415d84b716da1ccc0768e6c813b040c01e8faf033e0274093837305360cd41d241ab81661474012801700de01a42918b950866125c2a5806b163a040c0688023033206ac57f803d071606b459781c3072e0e8c0a282910da22d8435a8097013a03843e4438b80d201bc57f8b3901be2bea0d5c025002e10cc0378069095a1cac5ce40b380d201bc035811b019e008441580b315fe0e2c5978191035605ba1c5c06900de046c41580b315fe030400b838b014e210c7c4882102fa0e543ed48439f121d1a1c5c06900de01ac0598aff023606cc0b740b380d201bc0358b1d020602cc59781c31cc22d62059c03d00d201bc0358b1d0206033c01081911cbe066409486c90d9a1b3c35b8f39028a2e2c059838b012a210c5b0482b80de01ac7cd85470b022096412855110552d6601e819f02512d3636686dc967b033c0108b3c969301a4037806b163a033c01081c903862e2c5978b3d835a0e0c0c74afb80d201bc0358b1d037a017c57d81ef0dce1b4c3974afb80de01a40d08aff019e030403780690042005c0cc819b15f6029a595c1a11e112c5e01e80df19212c462ec8b058cda14d2421c29f0f930a845b6826116851cce16282cb16b51c5e2bf87150db11b1e36387150afd1c36037806b06391bc61cb8190802300441f9c5711f7d0d1e03780690e660d1a122c2451b9611a46e6424588be2c42008d04f10861c5c008870d089e115422982451bea114c22a806f160a366c06880cf018201b403583f304c2348c6838d4f191200ec07281bd1d921aa435786f10dd207bc3e483170ca621646fe47c9872a0aec3e48c1f033a335a122c0110e1a114c22788430e2e09146d081670b6d0916421871700221c342298b0508aa01b40358d071a9e32241228d8c960b16b40b38da48ebb08bc19f473388a611542278df48e1b00440378b090e2e0044386806f00da01ac2d687331b3231f46a18cff01ca1d741228d848ebb01bc1f982611a3600ec037806d1a8603440608ec90d521bc43ae83170ca6) (ReplayFast.packedGroup 6 0xca42de85d90ce6105c0e54deb885a3e2a6c3c5bd1b0d379e2898fea9acf359c6f38deb0312237a6f5cd671bce0e546f5839710f2219c1178b589bd7062446c4d679bd6379c68d8c911acd39561f382e90cb9359e1cb8d670a9a144c7be88869bd7379c72a8dea9bc716ec6f186549cab0e5c67c887a9bd70e5c4394de79a360e546f38deb1caa2b8c4998e73845e2dba72ace111922353c4fe4c4f989e0cf26f5c3951a36379c091846b1bd6395473286150eba048c7394e559caa281a730c4f10b653956091846b1cc20e4472a875d1215395673286150652048c72a8e73883e14ac2a5865509e224aa730ce611cdb0e445354e61865211ac4988e5582460cfc19d86670c0e09d4150829d1ec20f840bc83a7071d37ae68d8de71c2237ac6488e3a9c7f0cfc19d86690cc614a42e7867a9c77048c7b98e358a9a27ea708c5131ef9379e6f389af134626b467cc54f19f137d6338838e9bdb0c4c75e4de79bce37b46f5839112dd37b61c889689bcf11ac6f38deb1cca185432a84db09e2267c0f4854b0b5537ae2fc902e9bcf32446f34de984a23ae26f3c9a9134e33d44cc4d9b9b360f826f2c6911bc718543004de180a602ba6e5cdcb1cc92e8e30a8ba29a3733ac68d4ddf882617aa542c2090b6124be3ae8a84921b048c486892f084214a428185409bbb08948264dcf9a9e2b626e6c6891b9718547c84ba385d22e8a595c4d301b50a4e59582929b93024c1544da991d6268c4bc8da18842367e04984a29b370ba432b4d8d8c2a1a426c3c2510bdd35fe0918b189ad73ddc4d74d6985d20f926b3c67d0cc219d433f8e070a4a173c46d4d4f824640126a3c4c709a619526a2c3a707c1350e11283389a8330fc2474bad898e2eb2693c51b031a15a2691c4c7091d346e28985409a13136c32e4d01878e1a5258ccb190a5133f60f484e10b5533e62fc8ffc99eb15347bb4cef86523ea2675c40d099e123a672c6151cc933860468f5299b7031c24a4ccd892a131c25a4cc78bee175a655c11b1c65327e2a6867e992f14540194c9189e216ba640c5410cda17aa63fc1530a8d31f60fb80da98f7104c24a4c77824638ca638c4d305c231c22aec55d0c0d30fe2098c3e96570b545954c71853200c424a4c6b8cda150262fc1d50222064262bc4171f39313e3348526987f101c2ec4c3d8bea19fa612cb0f0cf5304e3f484949823048c5fdc1e903512fde282852897d707a42d34be18a0a31225ebc03306622ede28b8672976b17e41ea4bb383d216925d7c4f118992eb6269865a97570eb45214ba389b6196a5cfc5ab09b639542924b9d8246149a5ccc66706752e4e0e780da96ff10b425a4b77844a0cfa5b9c12306752dbe091833e96d70dac1b04b69847617825acc41f1f852d56274865096a708ec2ed4b49824614aa5a0c5f7205d2cf60f48b3989d216aa59bc1e903452cae17086568437086c16e8298964b07a45374b1d9c66388a58cc66906752c2e33a894e961307a42d54aff81be3c1a57ec1c51ce506ae06f81aa95f703940f74ac7820a2d62505c2d91f9521660838fac909300f47a5427f859a09fa007c0e9001d03060ec80c0816700f4059484381ea3e82415c1d31e251cb606e872c8ac707642b1402385be008a412c2dd1c21208621a852e8abb19942ae47db80fe02047ac47c9845e0aa23ddc32906b51cce1df86928e6303c471a472f8cde17ba395c67106bd1bce07a80ac8dab144c2c885408d9f16447b546bd80ae050235bcd9f1b5217fc6ac46ab88423f0a354ce0710f51a8e6128cc080bf017c7ec8c928d3b16f42f54381806e0e022b1c1170ac516a636a814885a3083c16882468b4303bc7a344798a1a15a21fcc1d91f490fce3398eaf07df172401943e98a9a19e21c5c21b1c7d0e0606e8ed6868f1a441eb42d38b96121430542cb80723eda156c6a30de5009602a80a6802301ac0128011055a114c22a8c88855b01ac0348b2108a22c92122c11b1f1d072e2818524835700f459540d382363e22060c5650321008e1c08e3a802300941a38011023601ac034802302dd017e0d0819b17c9008e1fc83f3004a017c424802308a60044227811b00d601a40b781e10b51017e012802308a630f2011c025068e0044011811b07160fe47c488250a96153c42440238022046c035806902de00941a3802307ea034c0608011004a0fe427d849709fe01b40348b550206008c067820d0332017c581803d03561b4436b86b51cce025c0708b710ca62ed41308859168d06ae0348f39028a2e440e18b3d1661017e03482451bc1008e03481cb004640ec5bf402380d2072c0128b0b002201a403581cb1632040c012824515fa00f45058497094e2df425d840305962cdc01186d11e720b4c5bb81c3167a2cb2011c07d00da01a45a780d100be008c38f86b50d3a06ac23c820f16ba17f45a0829305360ab404c80e116d10b4e0e58069002201ac04e8b18859700f408181bd01663b3c35b42458182005c2568fa0839701bc6cd4147837a02760818144804b02740378d9b028e0274008806f05a600946c284691b0d009612281470022027416585a10206039c08d80d3019e0304037806d00be2c2435e802507d211a46a28ddf058a3a3435486ab0d9e1ad479c8db907de3bb40e58dea87d3039c06980cf018201bc036805f1a860fa46ee82c51d1a)) (q (ReplayFast.packedGroup 6 0x434087867298fb07fc63e505b83a20f5a4dec31b137941662df8b529ba713846e940cf80d6033c1eb83609ba7106c2a58dd2a0af1464247505589b63cca626c4b1189a11f471650538b76409a828c6751425413e1e38e5ca0930f1c792503b8b0e40ca802c2011fbd33966728e829feb24dc11789b089e718bc34944eb89e613ac06d4ff39eee2822723ce470a613f6621f85ea9f9b19cc1f7c5c707dd3f2e21185349b1b15c46c64fbd846a08f40194fb78c4e40cc32b8e290ca93ece7e08ab09f5b38347be4fa98ae21a2a7d3cfa70c053e8633085589f1713942d54f7b874e3f02587cb0f0d153dce2dd86029e9708bc19c4f478a86151426a859a893f138c24f4f3b8c2a3cca248c4d109213ce628a86729e670bcc3274f2d85e6193278dc225082e1782789c2f105d602f2783c54d0b493c06268848e9ddb136c2b885a29bcb15c46f24eeb86da395a771c49b0c9d3b6e282854b01213b5e36f80149dab007401884328abb11c42ae4ecf88e2127a75ec5051fdd2dfe12085e0831316440c440a5814a2dfa756c55115453aa62a58a009d4f05642a14ea38aa2294274ace95133e152c4c44e958aa2153c4c04e878a9e279272ac085011602fc0668ff49c7f17bc2f5824f0c7d37ae2fd89aa9bcf17ec4ce433188e21ca2197c32f066200ca6f1c4e91c05377e1d38694999b33342594dcb87721a526d4c31906753686203848e9ad309442de85ec9a8f199c19c4d458c2e180432f868899eb0ca46a2838e99df048c59b4c818aa217ec7fe4c7f85e613a42fd865097c30bcc3aa4baf80660cbc1f94b1185460cfa570c5fb0bf22b82584c675141d280e02880a683030604501850b1c721502572c22f01a60cfa569c5f90cf1280e0c0850d140633ac2a04abf898e3502501c1810022120c693808b140610ac019832f0a1a24d252ac5510cfd280e21d8180926b1724339492f80a203cc0534929826e2c42490c329206123862e182370bb52336587867c918710a47ce47bb8b8608e42ed474781263d4a398c36d066d1c9e02c84348dc3105c08d85348827046c7cd43cb823614c20e5c50d00b6015c29a418183020f2c0e58d47092a104420989e9065219ca1e5c1cb0e8e11ac1e585bb0c0218540e58e391901124e194838e8797072c0c08e3918fe279a0c0d0330396124c0e58181079611ac3708397119a2f8446146e1872e2382249c395092519ae2a5841f0a4906061ca818103962ebc52a461d80b610da0c0c1cb0e8e060219bc2510f7506061ca83cb039638e423581810c3a19ac19b8be1072e234219bc5050cea2f8437085bb1c7e0cdc7bb46e18a8e054c4fd466b9c7211ac3358cef1cca18542f8825113ed19ae33a86e10b7638fc7bb851f066f19ac29183371f851b8667a8ab48c3b18745f0839710e118764c68cf5132906062358731124206041cb88e4830314143208373125239947a88e3f059e047c2ab8f4f098a071c0c086e10e4e1872494c39711b5248655e8ad1158a249c2a6890d845e381a398c39710f50f2e0e587470795124e6a3873109e212421e5c3cb03960e542498ad28e63351c39884908927048c49a846b092624342788921157d243649a890d0b5e24863ae892117c224a2486c5af157d124e0918e3908d6124c486892f1b422c24501493595ca1d7449a4ad388d626444d78da917c22ebc4cd4abf957e2f845694d67884214a268dc09303510f2e1e581cb1a352ebe27887318b66351c24a8731175d346e0918e3908d6351c24a84130bd618545cc860099df2b5c5f08ac296ef08bc8044b09882233ba52ac1cb14a90f2e0e58a551c7211ac3a383cb1cca185432a84c71bbe1252398c01f0e6129566a384908e8f30fc6a384948797263c4d48be1192226621c1c3cb0d29072e0e586cf07061a52342c1e11ebd072e68d8d27072a072c3428b77072e1d1c241808b122e2c2452a4b7783961a140c488bf11722ed445e4a55922e197415c84b5085a00cc28982168d0b1a1404583951a36349c0088483122e2954584c4a70bb219b433782411e75295600889170332197415c8deb0969245e2f085db085a3dea3dcc6750f711a1668d8c910d09241e26d8e548d0b11ac1ca81cb16121a145bb846b120e245c6b3839114a9359e6b3822f0bf240226b3c39114a5245e1c88a58920f245448b8dcb120d2dde235839503962c24342839112c51a163428b770a263df44f44b7796ee359c6b48aa9045e402422e8fc29ad319d433d85510bf22a6a6b3c919173f15444894b7796ee3ddc5564b7796ee3ddc5548aa1045e07a48048fc308b216aa5bbcf7712311a164c28983130226240f48e650aa218542d585a509b61a146b486589613262c557891b15562a8c11790091f860e446f18a5b09b61174584475583d20f9a0e5cd1b1922072a354cea70cb9072e68d8d67072e072c35487550a9e3dda3aacd270906022c3aa85bd0bb210b4019832f1bcd1aa646988e50a96413411286a88397346c64881ca8e1b09341b0438586520d7a0e5cd1b1ace072c0918d270906022c2898f6b070a19cc2e1870d006610b45bb85e08397072c1c8896f1a36072c6b3899f0a9607a44d6819908d616ac26d86550cba18543008665209a0ae45cf41cb83961e3e091854f1ee5072e0458d1b1a4e359c24181cb19ea1e3c82682411f15072e4d0854d129e) (ReplayFast.packedGroup 6 0x471840958c6a0a2c306401383c23e242d885b70dfa037c00083dd0b3a07d437386e50e321ab435a815d166a16dc2d8801307f60e440ee806b02a62f7c1808ec2802716c4084853f00d614b402c839907360e441f58bd518c6319c1dd82e7002600cc10b8efd012a31b45a24095807e1be45bc809498db2d2c7e78b4298cf3f7c8514c6382a6023a625cfd105212e0e2aa8b8297432e842aa8b9a97ab3f447204b339d560bda37ec19d0332037c00081e106e20e447c485b107f211540f081750a7e32ea37dc21d1945115622a845308a22cca22acb3108aa335a375c0c301ae13f2362c4c71b41026e00d809a8d4f07640c7435586b20d541fd400183c2000407b85b685f7020403f8bda85db084414e86fc82932f0c5de86fb1781026e0178434802700c401790ca800307842d88001073a0e447a083f9002500060f081490b6e0dc47c48e4b02b644945ea81e107ba167462581bb03e61bac35386e50d6a1b8c2db85b10b02385c7c4815b027a1624725814906e2136c20b819d05f6125c278842901361b1404b800118c60bb466388d885db31b42fd86510c960bb46614c6390ee235c47185f920790bee1b884cb00d20f7427e864106220fec7dd8c6718c60b0c17d4c4b9f12056c0a483711895449625685a08d8b067401f8096829306f41ee859d03e61b9c369814880270dc40b8400d801a004c3625123898a12e42d15121890e15b288fc5830ad144760a98174a237386483a8e56a233016c12151178c5217b2205c36f081538662e3843f0bdd102e11f88e11c32176c1a5840b00b204b401951158d221644889c4d10919444633885428e4715fc0c186db0e45443627f848109652eb65d686230c1507ee0fd83bd07f5233e45188d107aa44342fd88cea21f145c2a2510d91a219d418886570c2a1a241d3888706d209441b083fb02be09c2885c22d1d2d442602d909ca20f168c32186869e8716447a1429f84ea0a8414f4e7b839e021c07d8e7aa20b073c0c740478802011c00a43f183a20fc216ec08905ba036a881c1050376060a880c2950522088c30550ff8b3e070457d40c18222030287ec0f5098e12a4054801f091943ee2df860ca1f3188432b50f78c421832136c24304d943d61d483e0850f171414350f388d6182a718c37102e91a963108f8285a3083c35282d098e31824638484981be2122236c08308d909f613e8e30a08301fc82050f1809a393a588cb1107cd43be11d904ca1db18f434950eb844a09d415f47c58f8a3f7a874cfb71cb9439e2c685b28f8f03ec74c47c58b0e1a540e8869105ce1f1c3e282070c76036a7b4c2f307c918b63168f68a1cb0b6c7e350e387860f0406d50e18b0616ca808c5bd2021437e0a98172a1bb153c2a88a9ca0870314063863e99472cc46608ca32086314a077c3a1002203ba7b3c3ad0d1103be77980ef09e2197418986a90caa402c7b3858520f3134c2d981b309613d9e7b3907901b5436e042808b09654356043808b0ad941ee189826a9f3f41d45db40ef9de603bc494c429125103be00880ee830b021c04580c91d8e09e2077cf9d0b7a03ba0a5c14b06bd03be1cb839d0bb606140774c7d82a63df43e9c67106b9061611290d5044a06143e9836d0192032c1eb8b7f84a241ba3e9cf770fa5061674a8e97213504ae22086290bd503be77980ff11c2109401985db0256146c0c3856d1f3e129c23f86a901dd04ae0958185095a1c1c32e826304c241ea0c2c14d0a2e06147a340ff885a2dfa077c08b213a061406d8c7d062603fa055c0ef015543662e084270bb1435e2f085db0b8210ca86ac7a31d2e1fd2217c42f16fd434e1b082550bb64346337835c9de7392c7798f9ca19f0d7c1ae824d07ad43361b6906e9de7433482685bd04a217bc1208ef2a19b38f41cb904d048208dc21990cb86663aba864c40520e903fe03c80fe9d5303dc1384e879d0e3aa2863c1cf1cbd43161968e5e800f001c35f50c38652395a860c137040216c40db85630a6142fe13d8f58a17b1894856865aa17709ec15241ad8b0242e40d685b0a17316047b550b7853a0f8285ac4270a1e14d2859c61f0c1942c6331868a9a270a7477a4d11904a17b214fcbef1a260a7c6884d579aae35ec14f8c08a13b022c84e50af875a0de216ac2d5052942b616a82db0c1942ae2df904d0c3e3f1430650a985aa0a42853c05b0bb1429610a8296a14705d40a981db07b542860eb8e5ea13f38f42ec509d880e00ca84dc5510a9e28a284ccc3f0919425e16f8298a107420c477441188221232743c5511d0d42561d3835ca12732d41ef8c92a103420449c5091875a0f8a83bc65d20ee195a847ca2f1d2e2622846d0750ce5422e83289d2a1130c6c7e9508794b20eb4517411386be044c3395085818a030c1eb508392be09ec4d6508195de09ec524507f864a0c9c0195075865641d2067c06d01a2033a769c0551da541f6495854b123141ee0a6816ca0f316242d95077899a13ea83ac32d006541ce26584faa0e335dc6e2837519ad07de3308524830b061409581f7036d41ae28b832d0ce53ab6835854f1d5941be0a98360a0db2e041c08c089d533aa44f64ea39d4629642a58a649d47153c751506b9566152c56f5069840216d2833cd931af60f7c6785065875a270a831c1570a9141861d68376a0bf29842ba8a64a0bb)))) (q (q (ReplayFast.packedGroup 6 0x218430986ab90ba44cc2fb88548c27218443180cd0196022c04480870bfa09ec30b863f1962184c6b8435990c2033406580c9017e0214043880d1e1a217435583a706b2218c31f83d71e3a185c1ca87590eee0c5c1798c07196e06741f2453b873e14ea1acd007107a1f3c1ac87f50d560e9c1368f0d10ba218438e85f71d0621542f18b528e3b203443080cb017e02240438777062e0bcc13d8ca502fa1d647e9831b07421e8a355c7cf1e1a2034044808709261fd4792885d10c20334065808b010e218c31f8617075a36f466286138c2e021c3468555098342e441e429f9ef63c92136c26d053e01c426087ce8adf022c044861289830e4c3fa836504a20e7c2f7827104de1ddc2e282e9044a42ec42e426d853e01c406680cb0f9e130440683690ade09441368b2d0be20c441df8efe8adf13041cd880c89831e8c04280890ade1aac1ca830909821fd2355c7cf053e01c400c802904a22374121836d04dd15be1ee87cf053e01c406580bf0ade0c5c136c0190052094446e826c8adf1f3c128872f0ade0e9c75c456f872a1fd429dc7a3010a02241f08e9705d2089415f44c1a1960afa23dcf0f0c1d10e61fd815f06c10a7e3e78d87053e1f3a18ec0cb0192023c1e8429f853e10e423d8251063911ee0448301053e10e44318089010e217423d84c109261fd41d6853b06ca3e7a29dc0870112124c3fa8085003200a429d826504b2090c1b083a30eb2057c0ad8be88a770214044853b06120afa29dc0890eee07d413d8d0e89830f7442a80cd01960324045802b003200a404383d71e3a0e4c3ac83950eee07d412184c1103e402c86d8ec717ce10da260c08b010a024c5f786ab08e244ec417447b803200a44068311073611ec121883688f70e64406443988f6218421c8e5c88f710e41ac87f5010a02243d98b2d10ba099c132836506d20afc0fa880d0eee09ec1798d0a887309442f885ef0d1e31aa1acc089010e0f1c24943539fba20f21a8c08b0112184218ec0cd01963cfa14fc43906a20d4c0a1831d0bde2c1c14f80cb01920d6221cc29f160e032c064808b010e15b433685ef06b30944774435386a63f9c1a8c439053e0334064859b206a21541ac835088730a7c06680c90056006429d8fe70b3621541ac882106a1100e0ce81ee86b3402c57c4351905e21541a8802b003210e440f842108a22e5a1a9cb07053e022c044808706a62ca45b18b1516ce15541ac435388f60a7c58380cb0192100c774808b06a62df2201c29f160e0d44201835981960324774808b010e0d642f7866d0ade20f2201c4030976032c0648087087a1c747338ee906b23ad4593855516ad11ee1a88b2301162c7c2018087162613042aa808515ea1c8423d8477092e127489e8b1a8e43130457b8720960f0a7c1a8808b0112021c4318b3f0f9e124c3fa825106e220341d68b8d16be2d4425d84031cfe3ad214fc29f160e2cfe59687ce965f0e6c1c8808e965b09442f7866f06b52c1e1b687ce853f1ecc14f885d011602245ae8b7d160e17fc5c34b07853e022c5be8087165a1a3c13c8b8310790a7e3d9885510ba0a7c580c62715f317dc430429f810a02242f8825704b60afc3bb829f160217fc57c8b3f05462d6a580cb0716ea0a8c5a5429f811602140448b01053e2d8a3d9c5c51d850d465bd8087165e02245b080cb017e2e841a88b9b0d1e189c5c5886106ea1fd41c88395101a0c5c3bb82f316d90d465d0835121aa20f40438b2f01122d845a187f50f660dd45c54b43810a02245ca866f064617bc12b825b16860afc0fa4b958ce617145ca885c86a3032c064866d0ce22e6c2f78ba50d1e0d425d2c087165e02245b08b8b071e2e921a8c3511dd11ece06580c90fea1ecc1eb4ba586ea1fd25cdc08916c2022c5cd8ba50bd617fc2e2885c972b02245b0808b173617fc5d28855019a032c89c8f0f2016207c89e841d172944f60158019103e10e4238913b9ff620f289cc0cd0192022c0438ec71743021c597808b174144de289856e974315ac5d0883ca26b00c401783329f0f0944184836d04d52c162148b051f0d1a9e01785190ada1a9c2b351338112022c78142398b8608e47c351318bee0c7a897c5910d213a9612e816c8e5b3a9439647c7895203d426384fc87873c947418f2f1fbe0f041e187c69cff39fc21e41ab838206aa62ac4ad18a907260e4809ca25b07f42c485b0a25718b47414f298b2e3ca2894c8d102462a82893caa90a962b5a892c54f2249437e1b690dea24b154454d50e58c2a4112317c62f0cad432e1128e96998f331c32a50b38c561f1a851c62b0cad40f62e2860c9f9f17147ddc6310c193e8630a8f729f3f0c847c24efd8ada0fe42b347378c2a1cda778c22f20493b0e31885ea9d5700747784e4181ce39aa718c4290a5d36867cf8032998f13648724cc38b321a5265dc6310bd932be2898410991b018407382c301792cce5998e6a98db142c633c1530a8902ae02480aa98c705747c44be78a163df25bccf8900b214ba180c5c521650a2e5bc828b06012f7630f8f4896f306841804b45810201fc6574b3585c20a6241bc3690fbb094413546878aea3e843434719883a1742385c8370b5d1bf63ee81230f051ba65e68c27033a30aa180cbe703362f72145c19f191907d642a8777045e1e8a009c6e90e15000606f801303c2) (q (ReplayFast.packedGroup 6 0x5fc0348827179603dc16287d90992036c5de86f7179e1914160883910062eec10782471c6e3a4c14e87091782003c16f8bc682932f3c0bf8069104e2f2c07b82c50fb2132406d883905d2200c5dd82e505c20b9c5df8bc1178e0f7c3f08bbd029209f41764827979e118c5e645a98b7e177a21ec0fd0b5100367a6800d08791bde37b8bbe8fcf15a424a45e78bce19ca2f2c5e50ce50e2e1ca838b071d1f663ec8bc88b530b6c74c42c5858a2f0c41a87e715e50b164138bbf106a2bcc3f08bbd041e0ba413582c50372058c5dc85a9048d216e32984fe909b3f4414c41b18b8a06c241cc0e901ce2eec4018af2904f209c41acbcf105311a45e648278dee2bca40cc25d07f51bde12f8bc48013002400586f6902b3abc7d5480382d62f123fdcbc30fcf099c5e246c5894e1b123f2c5651c711f861328bc48fb32f342288bce8f670c4c32e879381ee09ca3b6cbab14d51d9e4e683ad137d1d468458a148e9b296c533854d14e11d2e2a689670a9a048c451473b94b222a4091896e8e7341d41ae471d82a205ca0abc1570a851aae7178046800f01ec16785ff097e1cec00346778da23a2413f45eb80a205022cdc05902811236208848d226a19ca23ac1fd0b610f662cd818501b50dee08a818e84db067457f41b1992a10c20bfc26d0e9640ec136874b02fe16f43139033036217aa136c17f202205fc3a5826d0e3a0dec1a9900b1f3a105c23a854f0aa2209a1bdc67706f605fc35583d90efd1aae00c802b1f3a10cc2de802700520ccc818467786f605fc06580c906da19dc2de825112420f5c837467782fe00ac00c84331f3911d681f8f7710610dee597874b1f22189c3a5817f07320e441bd831106e24134112825102a641bc70683a70a8615c413680850112355c33b868b0f4e3a5c3fc437b8e960e6c1368311165e0dc423a877b0cea0dea23ac74b0cba136c1cd9029077e15c41fd81e10412169c3b5437b87363e4430a83710ef6094483783a70d1108b61b7877082ff09b42fc874b010a02241bd879302fe0c2415f8395044a3a5c3f2417f8e960224180876d109a0064014837b04861e4c35588070e721c74045807b0112021c3e1836d04a209ac174817f19ea1f920bfc27b1aaa329c6868d2508ea05fc11682d107c11aae1bd86ab0e950dee1cc874b0e3a1d9c3e183930fca0e7c3b6836f06420e843a6817d0ea23f6c426835b04f60e9c1bd4751819603241eb8f848e971d443a5477184a20c8472b476784a21f0a1ecc0cb0192022404383d9071e0c646a1904c84e3094413847518ece1d44414871d04da153c62b903e8ecf17ec1364765824614a23a8d01106a644cc38e826d019a02fc04580851f12046c09b90ef0bf613f43cd881910b61dc43a88471012623342318c14898313043b247219a1216aa38ecfe70e3a1d9c41a471da022022c0438e630e421e3400c80270e3a050408d83970f651c861368ffb0e423fec38e811b06b21e323d9ce330fc11c767f3871c8e9709b42fc85fb109d1c76136878d0f661c74805874b1fda1f643b3c5f904d91d2e13683530e411c767c4871c8e8b15c45f3471d902a1c743c681e110461f9c3a587fb0e8a1d9a3fdc74b024638cc1ca87e08fcf1c743c68201074609b47f68767121a1f667038ddd10691ece13685fb10711d16049812303511c767f3826d0e3a1c862fc88348e3b3f9c3c68f89010a021c0db874b10461ba609183588d570064014839b0622090c41b8b2e86a30d4433690d489831d1440488030ff61f6413d808b010a0224043809317fa2f6c238817d0fcd017e02f86e886b3377419f43538852436a136c4c1103e0d4c7fd883d06b2212c136808b010a00ac00c80870d5613842858e4b1f1214bc3ac8435226621742388ccf1bde3054234819d174e059468146ab817e3bda260c35910960d4c7fd80cd019202fc7f184db098215c42cd8e4b0eb213fc72e86270cae0fac5f5880c89830d4c5f387ce86a70d6441784c10d560d4c7f18359019a02fc81984fe86a7207c4258edb06a51aae26086ab10ba1a044178359109609b406680bf0112021c38e87210bd2189c347886109fe152c2748d7319a636fc37a8d4a8e4306c4430884b019a02fc045808909fe152c2748d731bee17fc6f741b18b7a17b406480bf1cba413432b82570a7e098c1f5817502e606c4106471d89821aac42e83591096215438e8855105e022c0158019011210dc2a5841f1bb635942ff8dd08e3b2c0426046ab8c6215ba260cf0d06b213040c2c0cd0309130642e882f107a141442588630aea130229dc27b1ee5130670a881f21b6105c2a585248947095c15f4359810e13041ac853b0eee1c74355900b103e0224180885d08e2128a355d00b103e0224180885d0fea09ec355883d08e240ec3fa880d01960324045808910c60f5c1d68d5c8e3b1ddc805881f01120c0442e8085010e0e743ac809307221fd413d8bdb02fa20f4355c0872171128e1cb87590126128422c84a28a770d641cd903b10c6203429d83950fe914ee1d6853a8c270efc79243598c261ddc1cd83588c270d641c887f510c2184c1d38f250d56218c1ce875910c2033406580850112021c2fe827b0c2e18fc6588c03033a0824674461386b20e743ac80890f9e0e443fa80870c261ccc80383bf0c6220f442e817d1951184e1ac83910fea) (ReplayFast.packedGroup 6 0x28e444b8d4f14852136338884c96c317e446b4b4d822a065259fc12f027600ca201c1bb080503ee07d8b3e840b0dc410246a789061a9a59cc081191916562ca8e5c90b703f442d483f8b3a20fa512c5c5197502562e4809487e30b641f849af8336440a16ec06d05b907ee1b581fa85f701f417d49ad8a162de20cbc1d5032d26ae07a8c54934701a48784113865a044a2caca251f6d0e0e2ca8382926b0cac49a499b8e2e02723f6c7ed169a2b1a0c8c50b1c96159c0c8498580ae393a201c0df080525ae16b8fc68e0b03843824949880a10d243ac67b0cbe198c2e886e106751c8609e8f88878719e432f9026860b0c144d5872113450c1643a89ad0786266c1828c9f130921d63208deb13591e5e30a8d68860b0f0c4cd830512d6392c43a81e90f2d1b562c886d519d63db23cbc9ad0786266c3cac55116710c165b08795135e1e5c1e1899b060a396c4d547978ae240a44a447958d02268a390c7970f2a43a2182cb610786266c3ca87970e423ca45b585710b320c142d184db0c4e19625b5d0330e4326b44d7867506220dc439081e107f60e9c6e6472186220f0c390899a96cf189c3994b618786266c2a889ac934726b46b583c30aa2266a1e1c3c3135923ae0be855887870f0c5b088eb13560f0c2b883d50bea268c4a490e51ad12d8e1288b6a92b710ec3628f6c87872a144b583c30b6207841f189af074e25241d6873112b51a1626d85b287871e543cb8685078625aa342c6850d292cfe26686f68d0b1a142d849919e4a1bdc74148eb91d626443ca87970e1616c479281d1225526464d688eb1ad6153c4c289799f12142c59f48eb91d616044c848eb96c613c44bc88eb130a106c5b3903e95a7105c64748eb96ce2d8c27889ad0b02161c2c48f890a1626bc2978675082e23ac7798ad3134523ae4d68b6309e225e44c88b670b5a13bc26d85710f2a1e5c43a80a9191e23ac1ca82ff12b605f465a8c931ca20e6c1ef896a96cf2d8c278897909b626b42b8854f130a161c2858e4b135e14bc43a8417191e23ac1ca895b1ca20e6c1d6896a96c7195430a89ad0ae2161c82289ae96c3161c4d74b5f8246068a42dc4cd10b52d7652d812311552d6e04982aa96af18c47a44b518b8a172414c4b4b857e0e5459a4b43998e19722dac50d1f12160479b86c50a8605642da4b3f9d4e16c219ec31b06792cae69283751a5d2ca612a8656964f13943284b23874e1a6258fc5911c212c6e2c885131f01174e6a385d2962b16e432f90170c192c4e3f0866d22412c1e18d8e469603107c2954af99d9618422f2c2510bca08741994af7837a07ba316d0e3198618b231dc58b0c761a4248bc02d00623b5448b843695eb016478240f181e202b20fbc1f70cf92bce76f869485db03a41ef837505d92b3e03f82111dae3c423f3c4cf0a7a14fc33985c50fcd2b2e6c2853f1b15084e1098f1904fd083605f80c9041909261248e56821f043c64b481990322daa102c2051cb12af62c285b50992151a55cc36d02a6094426a8e0d06be41bc2a2866f077a10fc7a3908d041201dc0ba41218a9613a420f85f70242175c29285ab0ca2448c11582310a0e14240f581e505de39c255bc41d094902a6085819080a301440544a7b8bf219fa519d07f0ce513561288e5720de054c86186710cde150c2a2908509aa077c21f80db211a0b6403b85dd04d10b4e0188291052e0b8416945cd8b9a1f8248ec4e50c95243631086928c5f0c0c31748338c4a3c2a413c42b0a690fce2858f8918da14bc09d812f087e41d41f94155904e0554349883f104e05544f8873314ba35a455a85f9074e0f8c0f0867f107e27c412888330022153c549815306da31b40ba8e57087e01dc83a483f904e055474148278cea20fc55e89f91082054c1288e0d06da3df42a28e5706c2161421f907500ee17740ba8a0b04d118a62e38fd88bbb015c026817286cf0c841b38e5682ab19d4413883f13f221040aa85dd0c3e2b2c31485bd209a3e7402d8251046e38646d046298cea265c56285f90cea27e45bb8927201208947c345dd8cea27e41b68675159e19d44fc82511c3217ec2ee8ac5108220fc32f86290ce241d45bc8a991053107c2e845dd8cea27e41288841107e16f470c862920ea0904137804f0bb918a633a8e5713f1055633a89f906ca19d44148acf0c5218ac4fc8841107e0c84128835b06be38640aa8f271f7a41ea414c67513f20c8442088290c6a18cc486825106b60d7c1cc8393210a3c9a486c67506ca27e2414c6410cea27e4420883f20860c840a983671cae3e142f486ef0a8d209e30a8631105218f431d8627104e20e455b890d106627c400883cf077e036c52e864d05d20bcc48e90ef156a44c453d80a32012089415f82751ee5243631e86311052189c41388391066004431d8cc301b62adc30a8a3314ba192c32684db09c60ba41798a7b123a028c8778ab5121a0afc1ca8c71096128ce32f8603072228cc13d839b12392436112900891bb12d42588407092920e630a8ff71e5d20d62a7867e905317ec313882786ae2ae2172c08b00da0b945954803865243123fdc31b045e42fc13d87c9033e0cf23f0c4870c211f6625784b30e1303d405346f785ce3f220a4c0e902910b1625480ac84fb12047a4400f979e003c4148af282930b24360400f8ff61f845e7814917a2))) (q (q (ReplayFast.packedGroup 6 0x83c694421383ce099473c86d31c5e1b9c109826702d22c0c15a82bd16ca08445a34267801e0ad415e8c33042230b2109c21304ca070c083806300fe09b40b48c2b04ce0e0607481ee84db0e8c58190fd057a26ac5d48b47008e2e5a133c07f02f20e8c02f90fd057a26ac6208c2d008e30ea109c03702d2003c15d8c34806f2c0c15d8b70806b16b4003859d053600d4109819d0376100c57f86e7007a00dc3698e7904cb09940ae81691641099661181631619084e2d6859d011a05e41098e7918b2058c0ae8b3b00be0e02109c08d02f21b4410986b502d2099c132805f19da1be466e4035806a09b21a6ce770e7100d61cf83a305360534678819d03762bfc01a803d028230da003c1e707460e7c1ca839b05363e244bc8f2b07f216b44d5800718c6056c65e8cf11812067483640079e56385c4bc85ad1f120fe480f89ad0b3a001c0b48cbd1e5616744d68f8912f2407c2d68e17000e05a44d5834d18110d3e06583d6869b3e240b489790b5a1674136cc6f1cf21b4c373840319e1001e4d5850b08aa001c2a242138da638bc37386af08063c5459d4007825e142c0378405042619cc7988fcd0b8a02240bf8d071aee37cc60f8dfd033a06ec06f8006842705d4097834d04da2cfc10e8fd1042509b6014808906660d3c109c26d17b2303c5ff821317f109b636f86fb1642316401b826c8df739e436986e7080633dc673821319c511560ba89ab07f204bc2858c5319262f940de80df08aa10140378735069a1bec0148333069e328a37dc6fb167d1cd62858cd702fe3f3222ac45519951b7e0e281c318e5163e24d858e85a301fc0cd810518b233dc6828cdd19f6338c031840100860b42176cc2d18660bb461a458f896e1cd2209c50b0a850f6634a837b9e5e03ec7ef43078bf619fa0f3c39503ce0e8c5dd42cf8b022f120f3c39b072a0e8c5d38513073e079c2b48571059e0c1c5e48ba706f6268443d8971131607a4783437b86f6234c5208c7715450dee1bd8d4f14b63ab45d9437b913a22ac45f854d201e3a5c33f8661044a14948268a2c860f0e6c1ca839f0746079c73185130ad20b3c2c9858f174e3e24097813b200614bc08d909d07b23f4410b830712e238cc5114307873e0e8c1ca830710f638cc44e4307873e253c1ca8307137a0cea183c1e90352023418342cf8a26079c7318395073e0dec16783d9129a2c1c4e143d98a2614bc20383d8859f144c2b4839b07460e7c14d82cf1796388a167c39f07360e541d18ba70ae2104c16788bd210e1b7c34642cf87360e541cf83a30ae20a6c2a982cf0a96104a36fc61503d2169c1f284db05d2191c32d8b2488272a844cf8a3f18ee2342167cbd117962f341d6868d0d1619843318377059e104c550899f173a2342209c07f0b4a2ecc89181e503d61d4c45e80bd0a4e1b7c4d7437b8a26079c2b485930b1e15c41cd83a321aa0e7c33a874d12ce0dec822861508263ff42d18a1b220e136c32a8a5712da229c091852b067a105c11285cf0bc229a2209c39b0e9a3a8c1bdc74d0a26079c2b485711cc60e6c1ca90d508261f5472883a7136e3e6c2978c6d080e016429f907506f5286e1ca839b208a18543ea86751ffa441c17f8a1e8827104c50d411982320fba50dc9670aa2259c3a686750a26079c2b485930b1e15c41cd90d5073e38cc3c28ffd220e41144b6861505fd259e1cd839f0e9a259c1ca8a1b06360e8c4518a3d16e6294251eca1b1f36046c71989669477087475c474d8a26079c2b485930b1e15c41ca83a3174e435472883d5075a4114801861505fe1ee451e86170bea28ec82c8a3886f70d8c10e8ba483cf0e541d18179171a15c41fc8adf03ce0dec5e68f771f36426a1bdc39b072a0e8c5c683f915be079c33a8f9b1d4619f20f3c3a3072a2e341fc8ba7073e079c4b08a411f3625720f3c39507462e342c9818f020215941fc85711e8205e41cd8ba7073e0dec4b88f591d360b344078a6711563e6c52d874d16ba2d7c61185a3188206fc0f38baa86f72b7c1ca83a3174e2e341fc8571073e0dec4d0887b176615347cd898a945b173c5ba437b872a0e8c5d38e97044a05e474d83a71eb209d418d8b8d0b260dec1fc8f410a2615147cd8a2d0bce2f02516c3a316e628b40d283e7011a0ba415f4adf87460e545c683f902f20e6c5d3839f179e239456f89b514e207a47cd8b5f15652f3e1ca83a3171a0fe42b8817907360e7c14d8f9b179d2f4651f8e231766226a5e7cbcf147e388c44d895f19de28ba5e7cbcb179b0eb485890ae97971cec719896e979323944da8a4918ee2aca5e3cf75057d2f162898542978719bc2f64b8d8a260e8c1ca8b8c97830eb44484bbf8cde433a592cb2514de2bc48488a4685ff0bfc32b4a8383d2424245aca83116a353c53c4873933221cc0f489688bcf179c1b14bbd96ba3ddc39d4a2d954607a445f495d913a28c46a78a48913328b444c812312b92eee2c08b94977316046484bab896e1a825d3c5130b222e3436743d98a2624d45d24307857e0bf418383d8974b144c86a8ba19f122e6e81c8b3e964b2b7459288e2972b144c7b58b8d9e82150a1a6c34d07a52e1e2a58ada9707066c8484893a026224a5bed0b90b0244142d94b7b914a048c5294b759fd22db65558dcf11b51d9e3b38a0896d718848974959875a3a6a44bc9591456) (ReplayFast.packedGroup 6 0x1465e836d072a079c1d1912d0326001400382bb17ca0adc64d803f0b3a0e6c14d8e85198200d464981bf15fe037c02f815d02d2096c6514035800a0e540f383a3225a064c00382af195a330416682bb05f62f9407e839b1056059c0b0816b1f7e33546138c530a8e389c0e68b310392018c04280dd0da600d46684037828205ca003c39503ce0e8c8968193000a001c1b68cbc800f0e540f383a3225a064c0028cb50b3a0e6c7428cc1058e32f40039093040e20ac0b3816102d63efc66a85471c4e07346138c531662021404e806301ce33443698083006b12f4360400785360b1c0038c9302ce05840b58c2718a62cc41658e690391001e0df8046800b00d42d88005000e05846bd80350b62001c0b0815f02b205e415d829b1fae41b2003c03b000a00d423a8fbf0e1605e4003859d03ce0e8c1cf85471c4e0734042803705fa151c2648fbf0b3a036c00c802702fe05046fc8c47191237cc2aa84bd133500ee01a84750e160e541cd80611f5a3b8201bcd8b1b1200dc6344005806a11d47df85b10e16001c2ce81e7072a0e6c00280610a8e389c01d84c9010a320c8118e791ada1b5c733806507ae0b8c75a8d4880cb13244c8817f1be501860a98bdf1d223a0c1e9403b9f7e151c264902300c2019464381c7097a00ec3768b3900d501967df85470992408c03082c31c4e11ac30881e707460e7c14d81c31cf21b4436c8e2f1d121c5401d806501c22ce45d8816b1b49038625f84731bf60a0c07d817d0e9d019673c86d10db6070c083818300ca12fc6fd80fb0032009c411878d0282048c62240659cf21b4438f8e2f03860b0c8208b3901c22ec460e85a11356125c6eb840108ed01866ba8c65006f071c0a14005806a16c42ce81e707460a6c00290fd056a0af401b81c500c201940a6810d1aea050c632414d9a42316c0a1c555097a1c5c73c410d842209fc37f86ad0da6390473c806b964205ac63740659ada347464182110cee39e2030c16102be367416381c5170201840738da500fe155425e86c6806f370c6dd8d61038e155425e857f0e4a1bb43698b391cf22e440af8c72800b00d423a8fbf0b621c2c2ce81e7000a370c0e3803718e6151c7138e79010a1b646dd87150077155425e857e806f05846c940059e4a00d423a85b10e1605e40f383a3072a0e6c01b80e1000a31f401d806518de05646d28fd70aaa050c44a4065858e410425e8da48077001401a85b103ce01940af8d9d1c2e00ec5c08d970892366201dc0351f7e05e40f3803b0cde103c3f3403b88ea1c2c01d4065806a11d47df870b03ce151c713803b810a3672002c0e1058e071401a84751f7e16c4385859d03ce05840b585471c4e13240328005007601ac042ce7d1c720a1431a860c80d7320c5d486b11a9100166438bb1000a3532032c2e905ba128a01dc07f0aaa12f4363904100c22c8201bc2c7183a30240b3816102d6003c5ec8b031cf2039c71790410d5e12f42628e8d182e30841728bf8806b00d401b8c09000e16b401b8cf1037616142c385890ae216740f383a3073e0e541cd829b010a43f415a82bd057626ac07a803b00d2012406d82c100ca17ac0b8815307a6419c0238c35159636046a98d151b060414021819b00ce0ffc5674065858206ec0178101029a05c4086834d07a6419c0238c6900c6058a023c0e905ee004c0f9403b82ea05dc0a685ea806f00d42d685850b0e162403f80070b3a079c1d1839f006e0184023806517da30ac87e82b5057a0aec2f589ab1a0a339c66e8ced020233ec108803b1f6a3902032c59d0b12161c2c285ad006a00dc02380e500ca01ac5ec8e790dae38bc73386af02de301415b8e6b17e105be7208bf10562095c5ff8eb517f101ae2d6803700e2161c01a859d0b121614023806502de018400381e707460e7c1ca839b0536021487e82b5057a0aec2f589ab01ea008408080db0582058c0358e8f00c201fc6398dbb1ac234646d88e790802084401d8ef882c701fc6a98d151b12360c63482110d5639e2035c0e503760f7c0f98b330dce316c3698e7880cb0e541cd815302ba0f4c0078c39056a0af415d82ec808f01c40f383a3072a0e6c08d8105007205bc03581530a7e2f7c1e980650336011c37286db1d9a050c6078db7135611246d84143978221fa032c07f19fe33dc0e28bed00c20e8c87e82b5057a0aec4d580f501b60b046828ce719ba33b467d8401097608440738e70808f06ec0cd8afa806f00d42d6859d042601940238e2f1cf200da032c59d0b5a00d410981050b0e01fc0f3839507361b9c37286e30da61b6c73c8143033601940a9816307a62c0c5c882b51e222d92032c3a316422f6487e82bd1356320c62d8c790802010c032825f18c1011e2ce85ad006a084c0238037828606ec0cd81ef01d200dc0b18bd9057631a20a1cb3b02c63162023c701020a046c01a85ad0b0e162403f859d03ce0e8c1ca839b00c6050c0e1816f041e099487e82bd057626ac1b6825f07a60b4442c81f11a0a33740238cfa83e307bc0f880e917823602132c179072a0e6c14d8bed00be07bc0748c05055e2ffc13f8ea1181d083e0e1811b02f216741078bed00be07bc0748c05055e0adc5ff821117e1083e08d814302de070c2ce83a3072a0e6c87e82b5057a0aec4d5836d04be0f4c168820f19ba0e0468a420f8422)) (q (ReplayFast.packedGroup 6 0x1c38240eda08a16c40f0861507ce0f5417486450cae2702068c061073e00141ca839b0746079c008805f138601b44e285710b12161472890450c2a0e544e287ad07aa0bfc00389c080bf01b402f83ad00d615c40688fe9111e27dc0be895881a339444a6406d8b0e1a547ef81d115e5017e036811b1f12017a036ce33129d005e2c48156800b00146368f2b080a3e240979039203e26b42858395225a0e6c49a803301960f5c12890cc800b054c00285871f590016896801700c20e8c1cf8395073601b4002909103c2041a04ec17d152e048c4ca406b829a16c2002c005074601ac0b388e480d70e6c1ca912d00da01ac08d839f03ce0e8c0c98153002e03b40be836d02e205cc0f0816301a2444404e8cbe81db2a64091899680d70e6c1ca912d0286161c03683a3073e041c0ac839b072a44b40a1858700da15c41cf81e70746005c0f0810d01da01ac7198ff9132d04360a1839f0746079c00b858702b2078418c810d067621ea0b3c54f117d058e3ad8831108200d43d3415987360e5489681430b0e01b41d1839f02b2041e1b6810682bb32e43ac4107820e009c19680d082b3005c030814d83c2424204ec20707360e54896858700da16140a9817f013a036a0a1cf7d02a63832086ce331ca6265a076c75b06da0342035ce531531005e1d1839f072a005c3a187f50f0605fc1ea87f90cf6407c33186fd0675005e1b6801680d300bc00f8140806f257c5878a48804328bc4af8d7f1135005e03083a3073e0e541cd912d02a603b4035801701a20cb488881070b0a078406d824d1ebe41ba00bc017004201a401b410782a605c488e804b028103b610385b701ee4472068cf851cae0b8c1eb837b1d0501ae0a989ad203e3cac81c8bbf01cd0186068806100d60c64818406b80c23e2408d833b00d503760aa867a81a3018479585b900d60e6c1ca84171f120a6c2e285bd01a203740bf8807205a202206ed0391f1226b428580dc81a3046c0688e33143d034608d80d11c662872068c11b0ba217d458e406b873e0e6c030896f203e25c403580d112d9039e63690c9206103461cf839b00c21e243c28f2b1f1226b428580d101bb0fbc0848543209616242c285e305fd03463c48785135a142c49e908d080a31b2042d04d0b7a109c82e898480d717ec1ea4061873601ac03080850a8e054c4e34085873601ac0308fbf0b6220042d784c9225a021452b90b305fd02161cd806b00c216bc38585b11f7e29642fd8801099226441ea8a5a80d70e6c1ca839f0746079c002806100d616c40f0829b010a153c711873b1ca501be31a8f4880d722840688a1880c3161c2b881e707460e541cd80610736079c1d1839f00d601bc4508a4f01a331dc4b2406f80d60e7c2b883a3073601bc2828a5912c6227c0be855b08d63d6413a90450c2a17fc76e406f80d615c41d1839b00de23ac44f406f80de01aa042c54f115101be2b8800507460e6c2a788eb115101ae1cd8395000a0a6c711854f142d01864558a2314c63fe452d403582fa2d7a002c3a3073e0e541cd829b225a00142d785b71e5e1614103803500da0184037806b1c4625440428893142d02160658153135a3e247958c6d02ce1014042406b87360e5489680051e5e00d4036806a819f386c208854480df036c0bf880d1ffa2042036c15300da01bc068854507ae19c475c4061806a0184035c36d225a00142d785b71e5e1614103803507360e540f383a303260374035815302e6033c04ec09d0a8a1f4c171872a813b10fc0a98395073602742ee804904a60d841f88bc6819f081c06740dd82a6081c4d68f891e5640e46368167080a0274067c3d701b602240bf907080c300d40a980050b6e081c2d785851e5e44b41cf83950736018408d8167019e01ac4d68f2b18da101404e83d701b60d746d48782813b032c042d075069901ae1cd839502ce033c1d1839f00d60fc41eb8f7505c6395c19685eb0d7a0afa035c16702a60e8c1cf90d120de41ac16e81410bd61af400c896b057d018601a815303ce0e540028f2f0b6e16bc2b883a3225a064c1cf839b05363e240358061010a037430a809d190a334c6df8e791f5e0ebc3688c1b1d120ad415e8d7301ce347a06ec06101ba41144af80e1824628ba06ed045113502761d183950536027415782bb056e0bec06e84b901c204140768c7318ca2f64071819f0e822bf2076ce7910b23ebc36886a317fe2fc474483af01cf084474540e19982314c5f283b1075e040c07186a081bb322c6108faf19b102761d1839f072a0e6c32d8899013a32d46c08c691b1e216434186430c2e067c33c8a45180a0ad481e409d8c8e192466c8dc719163ff484388590246257a042c3f107ae3dd416082e305ce196c44c808519a632d43238cd8810b04140428c851ae63b646a54085810a31a43238c8a810b01fc0e18e790da23a2404284b90d4203b46968fb11aa502166bc8fb11aa101ae621806b161a05ac61b406b88ce311a01ac005072a079c1d1839f073600d2032c93b10fa048c4dc406192c222740918a3080bf253c01dc891024627ba01ad12d1d0a16dc7978193006a27147bb89c2806b00d40f0803b13f2253c448817d197a068c0b381231f1227ba01dcf77075a223c4fb817d198100d64ea8f7713a5001e1ca839b0bea43bc3b34005872a079c1d1912d0326) (ReplayFast.packedGroup 6 0x3682090c6730233146c28c8032820f19b408c40ed8b6e074c2d740e78d7a166c2ef40e59eee118c1ea40e38de20e3a068c0c301ae13fa051c0cf2226054c2e587e90c1a0e24246409d83023db201cc03901ca3b2204cc4f100bf197425880f3004b12c401284ae8083160c34a4021865a384a003c30904763d7432b83a304762da432e87bb00bd0016035800503ce0e7c1cd80d1000e267c4b7899503d200842b885730aee15d44da869520661a441d386150c620c141f2839f13620e544af817d073625bc0f487a10f3a0a6c17a82ef21de1afc4d386b51ca639942388f53007a0262010c39f00d60e5400380d103ce257c4ca817d0f461e7c4a68e4d07e62622003c00500d6079c068839b0536001c7118a61063605f40108a5906f20e9c726857120be1a5453840378a0a05f472685270b3e394a010c39b00d60a6c0038e2301a2079c530817d000a29940108a7107360a6c7118f5904ea1a1c7bc86150bfe40f45364021873601ac14d80071c4603440f38a6102fa0c6c0028a65101620341bc83a71cba1a5434990ed198629bc2b885970c2a18c406d855b14da11ac2388a4d014612cc21484e914d617dc325400780d60e5402089c303ce0e54035804101a2001451f8021000e0e7c14d809d146e07a45248575034605ec3f7850b067e0cec33483191fd6290c01b8231075e169c0d480e30b1e312204ec06b072a0104010850b126a03440028a3f03d2001c19f833b044a0c6481885c51c8a0e9c0d483e70d2602341748b4a8083001c7194021800e001403583a303ce03441ca8e33147e07a41f18041004207140d140418fea1fc44ae8ab920c900860f483950fde0e8c1cf829b07ce0f8c16383a71cba1a543498a470ae2185431882f5148a43bc01085a7148606a4020858f1cc9001e002806b0746079c068839f072a046c09180e701a6001c04e80ec81cf3e2455040d180d6079c1d188c700d600141d188d107360e7c1d1806b1152039c43c801101a21d643ab875311c60fcc45e812121de2362068c395074601ac1cd88a901ce004444d875907e622f42a5810711ca03447769032820f15d41d687030d1a2e8c2d140e78746223c035c0e7020e01ac719410781ce01ac0028395020e309419f82250bf2413451c414d8a163e246368b3f080a14ba083c0e700d6154446640e780d600140f3839f072a0e6c08380e712ae25444aa814d12a6142c7c4852f03d20f8c3c18781074e058c49d40e7873e079c002810702b2039c4c689810a0a05f42ac85711d2a19fc7bb8de720662682073c005073e05643c880110a163e24097852f027605a4073894482d31e440b3c01107dd05660f3839f02b215440b34159820e0e7c1cd806b1ca607a40ac814d12c5056603581071ca607a40ac41638276142c63680e7080a19bc51d8b3e82b3142c2978f8902760e6c1cf87890f0a05642a28405167e087449e90751dd505660a9893c829b15347f04107800a0e7c1d188710aa20e8c1cf815881a3189c8198e5d1e52196c2cc83cd061901ae0a683950746079c0838005073e034c0688e9500d6058c1b68cbd02fa059e0b3867e820f065408b810682cf17e4877898e82c703441cf800501a63a541d181599eee19fc0ac887a829b034c00281e7073e0e8c068806b128a25044a1877f10d61534282817d1fde253c8778947187a16544a54107969a064c62f81d920c6075c2f340eb8bf20f0a068c11b1f1200141cd81071d460e6c08383a301a2271c0a9806b03ce293c44f800514a205341ca85bd20d617640ca81670d0205f43fe87ff06363a6c1be83a7059a058c2d185a501d6078c0d083b30e221c4c36980bd028e137425b8bd3149612ac628416787460e7c1cd8bbc82c715c42ba869514b503461cd81e70746041c09188a10a0a00141cf874b029a058c11280d10bc1058e74b806a829b041c00281e707460e6c0a6851d02462dec45188a10a0a19aa0a6c11b1f120e6c1d1810703ce01ac4e3889f149e05f474d810d86da0e9c5bf410783ce0e8c0a6810d020e048c0b18f771192141433590ef11b5058e0838123029a19fc0acc3a30bf6055c8778b6082af05fc2ca4107829a046c7c483a30022041c3a48f77117e055c2fd90e91175055e0a6867e820f05340f3811b1f123ddc0838a990cfe208c2fd85951529041e0358107021b046c7c4806b000a079c1d1810d02ae2a4c0be88b682af00141d1814d024619fc2fc90ef1195043600283a303ce01ac4ac8e9b074e043409188c111a6141434a85710ab1043603581e7000a046c7c483a31d360e9c4ac839513ca2a8c6618193021a07841ef815306da41bc7528cb2829b154408d8f89000a153c0358e8702a604340a1c1e106da05c2086c1e7000a0e8c54988b702fa069404683e70746001445b81e7152605f41748e9721d63d62083c17d01db1d5474b8f5905d2089413a8ce1057d03861d3890c80d7046c7c4806a81a3105c292406b87460e541cf800500d619fc2fc90ef112d01ae1ca800502363e2484d40619fd215c4035405f93562d2a003c95f01c2226a002c00500c2079c1d1839f072a0e6c02f800702363e24032400780c203442d881e107c6079c1ca800507360e7c1d1806100be26ec03689c513860344076857d0af616c40f083e7072a27141d7839f1276270c1d1887d0f561ea40d4833f07aa))))) (q (q (q (ReplayFast.packedGroup 6 0x1ac03485f90bf6055c12c44f386ae41421f7c04d20a219f212cc04d140903962c4897880d701ac072425782fe13ca072c0e500d2055e7ce90d90b7a41340bf850b002214c209ac12f0d0d03960728e4b00d103960ab903b02ae17e40268a09026a01342fc8f7701ca117412b415782ae01342fc89fb0f72282212bc8fb1112323c4ed406984ae01a42fd804d13d5082e792858704160fba034c659209a08fc12c8659209a3e7402d817f0b2a03bc0268e87026a10cc71e8f8d0c52386403485e484b31964826823f02fe19642ca904d04ae089433b42578a9e1ab2034d04d1c32095c470904d1f3a016c2de817f07fe145403484050c5238642a0825504b216240bb83f10cb91ab632c8f9d082e07da32cc6ad0bf217ec32c854f0aa22a9c81d8a9a8cb317ec2fc804d140a1ab42fc804d02fe3ca43139033207615c42cc84d50cb2136c2d189fa8d63106c543410f82ce043a356c6ad009a17e450446ad9eee01342fc86ab8a9e279a351c1670bd917fe4018362869b0d341fd44f38bfe036a22ac03308023ce21c2c3cd09e504c67c985e102620e12026c6a3009910f61708f16881305fc2df8f5d1e421a0c5a988e10d0e10f422a8409065207ca351c5bd04a23864835817f0d1f4134343c8e1048200ca275c2fd09d5064e2a88192870b43640bf85d90cda0e12341c5bf20d519de7bb8e0713150d861b5814f877a053c1b0466b880a1762323cf010301191601984010c5b10942ec451989ea13b406d43cf879e14622ffc4d5094501561cb80548bd7185434945e789aa036c27a865c8bc70c4412d447988f213442e945dda202183a2e9c50d1df9168685180da83ff04fc0ff4535885614c42978423173510ae28782fd173610ac29b44eb973614c226ccb791041131675880f3189904d60bf84c4809b013409a44c589e212de64884dd0ac5128e27b865c870b13ac29a404d84a205fc0a9836d1dd6128c837804d070a2f0c03b86270c5609bc82d805702d909c61748eb0809b0da41888271106e0134128817f029612dc0fd807902ce0eec88b80da876f14341db44b786da09440bf8eb9165a0d845e184d7029e18ac06d84d500f209c209ac5f90269103e1b684b687b340a426c8732826b04d4128817f02a60db477582cf06c22f0c888868f09890b062c383d883ff04cc019414b865a052a09ac2c104a205fc1b6813520de395c0ff8bc30e5e135c20743b783963b9209ac25102fe054c251813500ee05b219bc3b706d20cda1b2c36d04a2430a160c2c10bf6235a160c251058217ec56a8a6903d20d942d085510e8a16921b2c32106ca3d7c1ad42c186d217ec56a85d3077e0b0481445d38f722ba22dac2f30e05168646b8aa71a9e26922cbca250b1f20947e7410f821e19ca2bfc515097115f62728c8e8af7171481845739f123cac08d85728aef187c7c84573834600040d3425b8412096a2b1c4f10b6d15867cc85b48ab718cc31a80da8a933f4414b438b865207740ec838b06c505be310816f12190c567d08f9083cf18840f383151c85151620b824484cf1cfc722416f82de099a293c50b10e90f661ec8690818b031470f451b8d2e07441a345198b1a1a52288d0a11986397a108c3cd21d904de0ed854880ab43047248137040214dc2db85b100aa12b42b1821083cf3ca40f343f9861e0fe20f8c0f30159004600881f082d300440b441c980220722090c0110241041e008810687b300441ec4159802205620a6c011029913ae0088984810b004404240fb802203ea26ec011168513560088dec8993004457c43f380220fca262c011157112fe0088916821f004408744bb802240da25cc0111f9912de00884d48947004488d448d802228ca23bc0111065079e00881e688eb004473e44558022205221ec01122111046008843c881f004437b440b80224232200c0111edd0ffe0088bd687f3004475f43f1802242ca1f7c01121c50fa60088e7a87cb004420543d7802241fa1e1c01109d50ece0089074876300447de432f80220cba1c4c011175d0e060088eb286f700447e343798022282a1aec01118e90d360088ec0861b004437742ff802238aa06dc01101b500ce008803285fb004428842fb8b06447c82b856a85ef3cd42b542f582f21b3a176c61516450b962108f7107d10b762c89028819300448748e5d01923b12168c025014e007c71642cb845e174a163c3bf20520dac160cb2d0a7e2d8a15fcf710cf50af613a8fce8577155c2b88690856f0944512416f85be44040b78bd484cf3c7c13390f6856b0044310865521f23f6c3488e29121905be208816f1e45046600885bf090e184414782b5023210b479042b5890e16fc30883872241027e04f84b0856302bc3df80530b510abe7c68566850f189c8974285878e1cc2141c0110b06401c1ec826c84ff18c4143426d8b061a42133c5cb222509963108f9084bf18c4348425b86e20fea129c275054d093634a8691074e18541bb86670c0508c6211852e823b04746c6891c843b154c0c14213847e3d72108c843036d083e2868e0883e7182c30882e1189507c682e852d1309079e31690e30d25078e2fb8a46839b2b8457185f715d907260438b92832b133c657419395ba153c54f417ba09a10da0b9c07d01062f8a0b7c56109a210420b5c39307ad05a6288853482c7108425241599e72) (q (ReplayFast.packedGroup 6 0x41341a1813f1caa0e7c1d0813315ea034409681390afe1bc40198ccd04963a04497826881a3413457a839902721bf404a824b02ce09a47408079096a12cc068847482cf24bc18b80fd096904ce1a1857b026504fe1cc839307a60e7c09f834b0ce2059c13385490ea24134298820d89a628420b3d04d07320e4c1d0839f09f204fc1a5867102ce14c4218820d00ee01740f88272841b0e4c1cf866f0ce207cc04583d307ae10fc22141678ea21d9c298874b041904fe2c183990726099c3a884f907a64134099843114221cfc6ff8dae8267099c1a1839f072640c409f81330b92059c2e38219019618fa2c1c75b06860e641c983d3209a15ec35885828eb7046c1c983991eba04f43a147538e7e36423a7cd5b1a2e0a84606463f8c7e02241e9885d0eee1fd443188610ea2358a3a0c41f05f72ab417d8a2e891f107c55644598ce2123a221c443088e36ac22c8db4888736e42218dc08a4314ac29085248b97172c169c2d30e811d2689291268e871d9c3a4874b1601160e21884f90b061cfe39f87431551160e2c18dae8e9b099c50347359fa61cd23a5c7510a9e1d264f789c7075a26e223ec5c71c7211f239cca0d140e2d644f643539b620d4c6b044d3886213e46ff8daf1abe0d4e269873f0e860d4a358c4f908623a1c6d88dbf041a1ac4274873885231844148860a8e87106c20f8a888e7f107420f8a76889b1d0c48c421f841a1cfc2fd821f1ffa40ac555420d8bf203ac1678ffd14f10576106815c8887110c6d94447889a111c6d74743955a3f4c51744619b622e442308dc486470c8c1eb82d30e850c0618085c50c3e3442061c0d501860c5a3a1c66f0e820f5a353c6a7030a00ca09bc67103be04da3a0c4850c211cfe5538fe1158112262448f448d631ac455347399536106c53f4735926217dc49b472f83c6290a395c27b11351bf6786871e88b70c04675444f899613f2224c44f0dfa112422d8db4889f36bc5c4844f1b551c7e2e28717976e15fc019402f805e10da246ce1902ce123224ac49512651bf65c58443171d160e6ff8a8f1562374c56e42e18dfa276a148c2e10521140602c843689a72ab420d8a8c892b24648178930891f19bc20a4353945609ec48a42fb84f6246217bc4e1151d0b3e20f826d8a4a19942e8423982a60b3a0c7c4d50cb9031e5828353085242d4666805302d208e405380c701ea12542804041879e01042c1826d05ee134c24782fb005e063a020c3c700811c4e2788c4d192119e681586788dc725645c18e3284cf1b8c13389fd0e23154436f46e384ce1f14371426784ce1c4403487130e3e1caa389c71104ce01a439787170e2619fc33d8e830506197c30a883f0c0211c42a789d68e5f099c1008fdf0e2201a4395c67f07aa153c4f7472584023f7c07747239de2219238fc39300d91c5e38b871387aa19ec33187128e2f099c0028fdf05820b440f087b10ec210643e647139122253c5b989ee8e231c84034826707aa0f2c80f894e8dc3089481242678dc2099c46180690dbe15444fd902d0dff105c795426784ce1b8674386de84cf01a47258267027a0e7c388867e84cf01a472582670cfe1bfc370811b0e233e6c7c784170e2215444ec47118aa2221c47c89f108e2367a370cc25128a24fc43586e111cd099e87782668dff15444e546e183d2346a133c4b704cd0cc671a89e684cf01a438980050e221c5c03486e10daa099c19884171f1e046c612886b128a239c5f0894a84cf0f2c435826712890f2e28583cb18490cc681689fb13b6281419889f28dc30f544a786ff0a161b84612471780d21c5672587139d0e19fa388c069139a24f45bb800511e515862b08f2a85a3158c2788bb91922081c1688c4c8e0b08042b1470189aa196a215c353047210ac71844c588523e5a17fc4c505fd1bfe1ea902d14111bee1cb8a288df316f481846ef9c5a06021c5c3c5071512fe01484be801302e4004462d89e212d22e9c5c10c5905ce03f8172838f071c39144bf803a12fa279c3691031002605b8008855b13cc83e4233855a08ca176c57105d913ce2a78b9e896f0e7c25b44798cde1be41eb40d78ba6123c06b8fa508f112de808822d072613cc37686ef0e421bec278900b096d1bee21880690df63ff46ec8a09083a278237dc54f0d5627bc37d89d68ddf1c8427986ed00d23a1c37746fd883e275a37dc06919f2107481689e88ddb397418e859489e70dbc3b886ed00d21c8437d84f30cf2153c4f546fb8e421bb403486d70cfd1bb611686ec8df310fc2f946f19fce144c25c46ed8dda01a437c8ffd00d22824378902f141d1be62a786f10def01a41ea46f18e4227ba377cffd0cf22c244f7902f14111bb611686ec83ff19c47e581fe8ddb0e4c1cc86ed1e4a0c7416046ed8e421bc41d080690dda1bbc81789e5138e2cf444146f180d23a8c86e854f0aa2244c54d902d08ae380a0ffc32503fe209c1eb46ef93fa222c59e89ce8ddb27ec4448b3d13991b8e0348b090cf511f623e8e3e8dbf01a433f46d9872e065a36bc9ff0a9a27aa363c11b1f2d1b06026894a8d5b25142a689408cfb27ec33bc9e7128e353c4444659809a27ac2fa89e68b33166434845e5933215344c14541831615b21f2caab0a9a2b620fbc54f083607da12cc23f0bb619bc1f241578a0614c2098c429026101ae2e98f9a80d3) (ReplayFast.packedGroup 6 0x17fa06bc06b1f3610ec20380d684b3109c297424f87aa3ab211ac36b0469092e1b482090b6e16c426584fd01ee08141aa826881cf4174073423f950a3a7c07e844e82db054c0b6423d8a16054c7a3423584d20dac21c422d8246309210fc62121f508661dc890c80770f5401d8c2484272c2c33d420d824619e20edc5511339075e2a88974827f15444fe41398e5a3c52090c401024104de31890fa81e303c437985b6825b2a24561847115c5047613d81079fa61cdc30140c9940a27ec08e89da818f0f0487640c5898a031a061cad711b207a453540ad83e21bcc32d405d8726017203bcaa108422a0202ec22d00b901b620f852080bb0e7c09f839900ba01b40648077015a04f45089011018902b6096813900ba1714318858f0ade17cc23c84b90a721a42036c05d073201b203bc399027e0dbc02e80ad018603247c48a1100ee031650389ed168217dc062407786de0e7c02e85c50c62163c2b785f3087e3eec0838325064e11e485483b100ee09ca083c34b176e0ec2061c39f00ba0e6481d8e831e4a3a1418e81db0186075c0838327026e10fc2f483b104d5041e1a58235047a041c38b42078c423f6c28c870083ff1db457541f382fa15720e6c1ff15c505de308860b0c723c5a0b7c91914ee024c45e416b8c8618020b4c1d10d2904fe1cf813e82cf11dc306402b805610dc86d415d8066122c264413f827e0c841b7839904a20d7c25b835b03b61714339853d0be618c431a816a827f01741cc82670c6217141c9858f0bd904ae310816f0d21043e58d8266815f18c4741405d86de017203ac093054d017602e872100ea02bc11f82590032402c86b40d188ee1c02057c399072601743908075062e0f4c1cc839f07260c0413383a105a244b439f84311b6236cc234846302fe2e246d7807909de13542d0407587320e4c087872104ce017406880ad00ea0f4c18b80af0256089439c41338c561462095c399074205741cf8393069619c43378325064e04ac0998e8100ee0f5c353848d087e18a446e824f0c2a146434681511d6d04ce139871d09a9043e1c9839f06020172068c39f07420344740839300ba1c841a48139025a0d0c0578301021e05ec015857e821f12d425984ed02cd03463908349027204b41a180af202209bc1258af521b6043a057c0d100f201dc1c983a1073e017405780ad07321c8418b83d3060241dc133826304ba05741a58e1907ad03461c9839f00ba02bc05683990e4210c41e9830104ce1d4439f8b891b6611a423040af87421c841cc805d07260e7c1a48139015e435c068807908620f4c180907704ce0b543a8873f06a61d3c15640d18692046c390839900ba0e4c1e9839f060240441378267086220943a8873f171236cc6ad84690a560bea056c23f0bb619bc1a540959bc21ecc056407584ce285202ec399012a099c02e8225047e01d420b8169141901d61cc83a1073e025402e8225047e0344099823d00ea1f62099c2670e7e07343a6407580ba0e641c9839f012a089411f80d108d6099c5068a0700ea1d047a840d180ba0d247c4407584ce1d440e68ae315ce3514575405d87320e4c04a82670ea20e7c82680d100ba105c03a834b06322834503902d0e6a1cba03ac34315e9017682680d107320e4c04a82670ea20e7c02e834b06322834503844d026640ba02ec05d209a01d40688399072602541338751073e0f4c1d0813f1d020594259873f1b5a30344ef849b1b5e03dc22785b0827f41341cf8393074204fc09c870909661d4a09fd04d095e1cfc1398b891b5e24bc16a84670e9e125202ed04d01a20e641c98095073e0e84045805d1d0204fc1a5831902ee131c07b84fd00ee0f5c241847c82ef099c3a883d3096a1cfc6758dab1b5e1d34226844708960b3a09fc05d00ea02541a1804b02ca16dc263812d02cd0176045807507320e4c04a82670ea20f4c1d0813f069619bc19381770f8e131c02e83d7081a38fa0bbc44916fa38e209fc39907260254133875107a60e7c1d08343027e131c096813902cf1bc4609413f889233ac139892f096902567868095046a08f41a0871e812b0e4c03a85c51e1a0e7c04a834b0ce207cc09f8323090201dc0bb81fd040e134a09fc393073e02541a5821301a20e6403a83d308620c5c09f85c51e1a209430686330bd2110c37584fd08221e4a09fc393073e171433881f3074244b479e90b91c3617ba04ac21301a20e641c980750b8a3c341cf83a1027e0b4c280812d027200cc04a824b02ce09a474084b5225a0f0a09fc399072601d410980d102361d0c1e984311b220e841c9821302361cfc09f8bbb13ce153c10f413f883a0b82068c0d11f1104ce2fc85f7142101be2e2806f1e2e1842068c399026501d603a823f01a20e641338225027e284450385f7039a4024247413f80ea08d409f8e550a6907362eb8169039907fe521827b126105a67e1874c827f01d41a0823d047e08d41a480d1073e0e4c14b839904ce0f4c1d08751041a05740b48435013615fa068c075068208f411a86fc80eb01d4068834b063204fc72a81ff07260e64133839f209a284450387510bee113481780c5970e0b3a03ac3a1073e04fc72a80d106960c8c03a8399018901d6740804f00ea0862062c177018a387413944d381b642b413943178ea21d9c3a58a7a8433443425a40d18732))) (q (q (ReplayFast.packedGroup 6 0x384a00bc25102a641bc8618e0d0a86005c2c3834f081d03460fc820301a10386725803a81a306cc258808b0902034202ac03b074606e401d80550372017453d810f04ce4034160854f0bf22ed407041b98bf21c5401d410f873a00ea070c2d3123501960be8ebc807701742fc82071de200ec03280e1072a08b4778852711e903860dc826704fe2192032c10f0076075c0dc820701c208341338527184a048c03289e302fa0af47ac410f837200ec0878046841b309415f8c3d0236148c20b853711050386070888d16e6149c4f5420783ae06e401d8267008e24f44a582071276083413f88e6841b21ac20c8f2d03d218547418944840f21ac58d89430cf605f433182bd06f900ee10985270075075e00280470372099c0eb83a50c42243479485990792081a0fbce950cfd06e62fc805d037207dc52a894483ef07dc0dcc527037107de10681b987220e6c0fb81b90e463bc447c8d4f11e906e60fb81b883af0f540eb8212841b407c10941f787aa023c0fb8ef1058224020fbc08f0582084a0ebcef1120106e6356867e81c30c6c4e040959d564462023c0690dc2010602e904d012a01044bb88af01c201340238c2481c30104826809513b5011e08d81231f1229d2020c05d0082011c03483ca808f01a40208095209a011c3888998808f407c1ea89a8808301040348095209a1d2433f404181c201a40238267012a41340dc83d50cf6197c0eb822d041a010455241d78cbe011c1338095209a235402088da837307dc4c140e1a09a011c04a81b9046a075c02682d5041a03846128123153607a472283a7121a0b843a48f8a81c321cc17280e107c50b5604a904d009a232c64f88b883af08d4826809505aa075c4a342e5933221cc2f28f8b13490b568268095111108d68268095052e013411a81f711710a5e44489470f1e279a11ac0af041b0f54555822d1351075e71d89e6837301748268047012a25a40eb8f89023606e20ebc05d209a011c04a88a514a625a409181b9808e413404a8c25009a2732056c0050749025602e80ad0372083404a804d0a4e01340eb867e837302b410681b9012a0134293901f12fd083602e8235015a025402682bf041a0a5c612812314aa29ca14bc973193e25d211ac095015a08d40dc8297009a0b54612811b024629e440983cf21be18ec108807901b50b56458820d20590a5e0268973205e0c1211ac0ad012a06e402682bf041a08d46128123015e29e211ac0af12fd083643688ad184a148c33f41b986420252020c6610b3a01040aa84711bca3852063c6ff057d02b604a804d0159028e13a9060812b02540dc80c70372028c02e893f13b222046a782bf184a15144eb41b98bf202b2064d0f905d21d52056c41d057d028e04a80ad0146031e2fa89dc815b0174051904d015a031c06485f5203e284a064c5f5008e274444686e313820e5457288fc818f17d44a540ad8bea252c2fa8659084235fc44640a3857e105c79580470146011c13380af0075028e02e82670cf602bc58540958bf2011c133805d012a0e5405183d51e1a165416a897e8147011c133839500ba0f5430f8f0d015a16540dc894e812b011c13380950612405204ac0470602099a023c095018e4134051820d008e013412883bf0e660f641b082350c2a0ba4187864d109e036a023c0c9209a028c023824b8aa227ea064c095209a028c023820d00d2032209fc09308e23062051c095058e1b7c04a8551008e0e4402e8ba7014604fc82989d8814718c412f8f4901461a4a11fc11b02fa069a106c31101d7189c32b4095808e413410680eb047e02542fd8ae8847f3ddc2a88047041a03ac11f904d0bf62b52075c047209a083407583d515b215448268a8b15b2092c57484e514121d142d1424b859e2822106c5f9041906e648081b9112108361cd83d5008e083412585511de224b2125c05d0aa22682106c67f009a17d47bb823f142503ae023904d047e03ac106804d0662092c7bb8b6c849701744cc89a919022692106c0eb008e413410683d507c9083612580eb209a3ff446d820d1555092e075805d209a3ff44d440eb808e08fc075804d0bea1b5c2fa83ee81d7011c0758ead008e03ac125854f0aa229ca125c047047e03ac12583dd05ca154454f841d20a61c6454e85b9052d0b962a684212032233c332876481d7092c0238ffd01d622d2125c5f900ba011c1258ffd00ba3a52125c9a113160b944bf423f808e02561b88311012a41da023c047064608fc125414b82960502191c2cf008d0c8602683d4859f0c4441b4047808e413416783210bf62812190c5f9059f011c1678e9f150a136c2b88f890236407c7958417184a0e6c02e8b0b06420c8c478897f064b323c43d43238d1619441d382e904b50c8643b897b191e23b2167d04d059e0f546148a08859f4134167839b18523bc41ea8c251236048c43442cf873601741ea82cf185226a2167cc2907aa0b3c47841b9845e024c5f9409580f20c3c139404780d20e6c188859d07ba3e4430f862b0c4e0dc4104839104b635f467980950d860f6c3da8d5903720b0c023431f8f6a1dea08cd133023108c62878230814713440514085810a3e7218ec05d1dc9079e7ed81e6862f16042d942e195aa235c6a78aa685ab3bc448842d39de2262a167c67b1de22c2a14bc31f093e18548794269832e) (ReplayFast.packedGroup 6 0x22dc00a8a9f05e62a8437b80690c9a0f84551867b0c2a0e9c02e8b1f0cc2198c20c869913022a4c19d85710336156200aca2915421bdc8278aa2800334f400080b3169d00061a98059002a337c0008085009e057c7c48ed10b7a34f42f688e102fe1c5c88881d307e2388200ac353010a0004617805118ba051c71786af002a00e45a7401580a231740008c2f028e1b4c3738049007a02d457b859d003634d407e801517ea12b476984f909f60c2426682c8807b01140288c5d000230bc081801b1a6a12f40e08083007a1a82028c3850092006c69a8045097a00046178d390b3e01440378c9c80a3013c02285710036021c0ea811100a234cc2028033032214f44d184be807b037c01e8bf4809300046178199034226ac5fa40459a7234ec0f0800102e214fc1b08d32807b3b4c1d189aa803700f400d8bf51a7212ac69884a908ae34da01ec01b17ea34e401e8d31008a02ac0314045807a34c400d8bf51a720114024806388be2d3a022c01b17ea03f434d403d8036018c5fa401b9a720004617801b19be00f41a98d3b098e011464e85651c2e34c4291806718ba040c58b8497019d019e2b286d90181011600d8cdf007a34ec0008c2f03420d4c69c8105037604240ee80670d9a01140548d310dca385c36d821c80cf1b9c033401b88d602f469c8001185e03f403881271a62148c1a9812902be317400d8c9d02022b1a00dce390b8a022c0e783e90036075c14690c68037022c016801b022e04542a1871f0fc9049e000813d06a501c669c80011a6601c4698813d089634da038c0711a6500f623580bd000230bc01e8d3901fa037c0e081a10b3e3c241a98497027a34c422281271a6504a60008c2f1a7203f409384a71a62148c24b84cf011a11ac28981291a762f1409c84ff0b3a02f40af81ab19bd04e669d8001185e34e469885231f1218b47ce87491efa0154550845f0b3e2d3c0af8cde8253154c0008c2f0a7e159462e8c9d03861fb2093c4cf19d6386c27e84fb032a171422d90b90b0219cc1c681ad172902f669c8d35169e0d6c69c8b4f017a129c09340bd9a722d3c05e812788be34c205ec0011c2e1b147cd81b0816711a469c406381fa12ac0028fd4802b06f40008c2f0206018c0d080df007a020c07e8147069e1b443698e2f0b3a1ad436586e7016604a40938497093a1474698804f086641cc1fe8d3b017a0052054c001185e066c0828d39027201145a7813d1a61019e07e8475098e000461786dd1d9a019c695838105b22caa033c001185e04140dd86dd0306154c07e8475028a34fc0548d2f05be019c6998e390b8a3ee2033c1bb00fe019c2618148828b0b6c1738d2b015234ba09ec407009e1c6a09cc10921fe34ec29f84531a65042e2a98e1682130784000817082033bec36440a981d23aea000c001010b34c469c845d1a7901c62228d388003000402ccd3300a30d8469c400180b22d3c0ad8c5d00a206bc1b7826b02022fd40b28cdf000204f404284130ac2162405680a906e632740ce885880b304045fa805100b206bc038836f0a5a021424b8e3102720a6c18e826e810b01440d7836f0a5a01644a4835f0109040669c81af135634dc0808465169d04060d789ab04d605942db4051880a01640d780fd005a009c0808bf51406014429a90ef086d04060848c5d021632740e181011a7209ac2ce81450da61b9c2018cdf02ca0d345a741af835e06d45fa41af835e0e165a7834d1a7106be0ad8c5d033209ac2ce838502ca337c57b81af0dcd0b2669f82c91a550e1606f820119bd06be36981ae84d7046c1358d3900ba3a5419d83191cae3a1a0d7ce79035e32721b7c05d0b3509ae1a9826b01fa3bdc27d84cd0be109ae79580590a5a10a4002831d025e09ac69e885b02fe1a8a1b0c4511a790d7e0bf8d3c86b7119469b43558aa6205a07ec0fd06a734dc69c84631a790d3e0d08e6f028d0d362348d3c81fb03f4754434b8c4e35a2187c3ad061d09de1338a0c84e72c440d4422788e23512102c3a70d2a1a4c2b886150b4e0f7c327415d831a05720facb990c0507b6447812313d9071e02e8304817b1ae425e808301be212405e81ed044e09dc78982a482eb28440878a04822744cc03cc369022501be0828555038d00a60ba83bb077e01741c8839b00de44cc014801904860e74066808b01121774787900b00821fd40fa8e970f4501be104839b02ea0ef41dd8369072208141a585b70bba133406d807900de09ca1a5c3eb02e908160a98175077a08241dd85b7040a11d20bac36902a608242798174869309244774343844a0d06702867a829f0da40a743318c760f3c10880da865b0cbc1c7432b9f8a195a193c6230ca90c8e10a805d0485028e33380a316290c3e30b8d450d1a15544ac42f7845e01744a6402f803600ba172c02d0036090a170c6b710b90b56173865684b313ac17e8258841f083c054853083670cb40d9411d86360472128c8e101fe19120a7c38506220efc814834d0cb9044e2de8d6904a217bc26b8113029e0fe2089c2510b7a044c2f787dd0cd61a1a169c425085a0eca15fc4770ca909fe46f81231559092648c812310cd08d62e2843f090a108c20a405380a61c22116cdff05ee2b7202bc0570485084e29a8040841b12042ee4207853a0dda101c43f08b107e6195824883af156c30641b38a2e)) (q (ReplayFast.packedGroup 6 0x40e03f80810fae3d64080c05d0f0d03fe02e87a10fb60e5c3f940fd81fa01743d040fd80fe01f407f87751ec220b40d380fd0d8d03fe03f8081072a3d643f940fd882e020c03e80810f92214c6cf8429103903ee2fc883481f30e5c01d40cf849e19fa066c0690cfe154402e808500d23bc2065c2b504cd022e06780848113022404580cb019a11ea07ac4050e4d03ce1ca893081cb01341a040e39d2e28ba04dc513032a444c2a34027804e026a01ec42b125208c40628429027610ec01e40db80d20d02068c05d0089033e7198062818316340b490e680b7016c18e40bd91f6043c47f402f89ca08141f04027805a009c29a802e816b152c67e40198032191a059c50b046902ae07a82c481530db40fc4045808a26c2053c63304f9028e38282d0813f0a8c5fd409d84ea380204cc3ad0145021e8658f5c809f013c7ae4085800a01ce4cf8945010a013415b8072810b01341ea89a1050a021c0428945013218c46b44099928a01a447485bd013219fc4908e94813301a4182806304f619ec32f8663020d021e042806911d20c1403189990cf6198c03340858dee2682039c3d5134101c6732864b09321742037c22f05e60aac19f81a10831019e29d87371fa5018e0338063147e426c02e8e0712ad018e112904d00c5019e03187e30021018e51c805d12ae28fc2fc80631de2240c1d180ac80c728fc02e8a390bf2255c778839b1205014657883ad14dd008e03188fe80330064377400180023cdc61f8022805723bc48c83491631008e028802300563c0469185b280bf0e445224007a14e176a000c001004616c2000c5890b0a000432e865709ee001c31580da800f01442c380ef0056001c000865d0de62384149849100be019c597826680cf05fc1b683d5063d0006470802b00a2161c0778007052616142c4849100460ba418184d503e2095c043805f209a098413182551ab232fc6798b85181600041ea86f507c201ca028c02309e2014487090e71cc2402c01582fe80a303bc028904c80b307b44a6405180463984278802b00a20c5c626405189e20ae432e4023a09a008c2d684dd0cba05fc13082631b462e142328da6804700ac64885af157e014402c802301f61c941f683a7209a1c1c0f0802b000a05fc02f826707aa0f8c2608d011021017e0bf87770eb2217440f813f1079008e2d78c9100562afc02c83ed03a2413401184ef0cae0de416c817f068e0984594837f1dd6099c170405999221c2c01585af09de014402c82010412017c02e88e1000e0a4c1d284930392317c386405f841207f401585af09de099c02f86570f9e135202fc02b0b5e082413381fd0f9e0fc202cc3f5209a0d140158c910b5e014410081fd02c2001405691111c4e104c037909f01c501464ad805080a717042ef4051957e0aba015c02b09e21974184805101f200ac1fb85bf09e244cc02e85d901fe19540688425057e017c1d281d1039e014a028c5bf005613c48998e6100a2017418485d901fe19541888313084a3d6c15f830d01de076402f83a500a7182419640519d6200ae899805100563e0c311865301da1352015c051005644cc02990b90316122426a4053a13213bc1934051805616fc5d68051094642642df91332172062c1c3816680a344cc7c184a308ee03947c6858902a2150a027c32b21f500ae8559014804b241449c83ad121500661cb802507260e5400c848700560464191801f0396019a00cc05900a6013c23f801900a101be10a829280a70e5402780250726007c02f83b700a5019e029861d095d016601283950726013c00f8181013a017c029c61d00a612ca027c04f04f2349c128404f872a009411b82930a26174c012824121aa0cbc128818d0ada0e3c23f81df09aa0b542f34025872a009408c85db0bc203fc336866f0b860a4c86a8121031a349c2b6838f08fe1b140ef818e804b013c012802b890e0d4458985cd0c1e05740c5862508ee146404f4025872a01641cb80250c5e0e0c02f8519003300647fd802a804b01641ca83970132061403383130606009428c818b1cc5019e1ca804f072e016404c81850cae19740338133031637d42a0406789ea0c34173856b03161462031c2f7140d01661c9818108fe022c028c5930bce1354851404f872a013c243848300a20a4c23f80590cba088c110801d0b260e04079903102f612d202cc395009e121c0288293051202242c9851880a30e4c0c0404f870e398a024c02701b5011e1128b5a808b1b0401c8835130d00e602289a50072392c02340458f36004682685bd1e563e242138010807b33340538cdb0fb100e601e8039136500f601e83d4807300e480f899c807300e433f803d8bf2230c4d240398b3a076a018c04d0cf5007e018801f0485005600a80051225006e865904c802b01744c08015145200e400d4015802a0e44528401b93ca2a74550801b153e01a400a8a510dee19ec551865f0cc60e6439989810c2a0ce4301829d0c99006e00d8aa30dee2a8200dc01514a2099400a8a511542006c1c88a2880372a7413d8373002a294414d80691f221b0c1b88d58802b2794550804d07aa2a8c02e89811de22a6c00a8a9d003628a41e3890d153e1e5c796401b802a2a7400d80399d2e08941178f5d1535006e02e8980802b005455086f700d22a8c33d805d0cbe04744c040158df6) (ReplayFast.packedGroup 6 0x1244618f291a823d0c024804b00020d2c13388c31e5235042ca80bf02fe20f442e884b103e13ec23884e11be1012e1a58391011e1652024c5bf0bb209943528c3f0c42087c2df9133121a0d2c2cc911505be0f44216828f07fd00e607f904c806300e4024804b1e56105c7c4811b203e00c4331865f009a0f5402e833b0ba226a201cc0491186413402e82250092012c80f8005009a0f5401c834111e100e6026804900963cac20b901f00e60f54072803912fe392c271832480970174026867f00961544042404b809a012c1a1904c8097017402480050a16013433f80570aa2016c72580a9042500562a8801480930014026867f07aa012c7568049002f0db400b404b80e60134018804b06ae20e4741404b80ba013433f809b055a012c083409b80e601340c9867e809700c4331833b02360124026867f02a63a8c0a1841880930b1c067820906d6054c1ce9021223a2af4025809b016e16dc12e839901ee07ec024814081370d9c0a54073814601cc5ee85c50c3e3c340a980c701ea026c2788c910ac6029c07640f584723c3430f85c517ba319c7be8e1b088213c42b180ed9d3a42f41bd40c78a2a103463340a380e6028c2788c9117721c4c2b180ed0b0a1aa41ae40a38146040402683d50cfe031c2a78a7920a62aba063c04d018d028e08080730002013433f83d50a9e2aac0028f891e5631b405180f4820340ec039c04d0cfe04040028115209a08942a8805d01ca01ca08ac005009a19fc1ea855115b2033449640cf809a033a088c04d14a9041e02681f68203013433f8551000a0d2c2ca805b8ed603344234057842e016c02b853281ff089407240fd809a2d52033c0ff00ce03f400a8a5900ba26240808aad072e28bc18d8e971fa608bc55489ed06962ac4081c4e9040904064f68101074e1cc41d3890d156203f400a806714b201744c4908f045e27b455484091bc504060338a591f66019c52c83e105d243e207fc8bd00ce296407e801503d22f841f18ab1074e0f9c34a82e90ae234242d340fd80ce296414d85871e4a0e9c07e8fc1156216bc648800109b629dc0b78ab7155103f674186151e4a0e9c03380af14b20a6c07e8aa900023eca07ecaad0b760e5c17d860280cf017407f839101fa2ab402e8989145e0c6c033904d155103fe02e898901fe0e44847822f1eba2aa207fc05d072203f6112908e81c7038c417807913d9038e07188bd0002005402e8989044a296474b8e45145e27b407cc3a70e61038e112805d13120e5c071400380063bba06ac0030d7d02ee001869e817313e4218822d0e7e365205bc2e305ae0fea058cabb0eaa2982055c0051249020e0498c1080ab001456080550103264c4918ef1158101f641f867a80232b44008804d13f1004633f8ad100fa2b14420854f00222a6203fc23704b101f602e899700fa2b44420854f07e62a6203ecad10bf201f401d4055809a015203ecef10746249a027c621009d01ee2e287e0801b0a9c7718604801725f443c809311dd002600185250a12141c73840038006002c8268225020d000e00580fd00120c84026800310ae3bc407f4003801603f4004804d0cfe000c05780cd0aa22112005c0fd0012013433f8321000600143bc80af0aa21da2004c00b001201ec1ca8f950ebd002e00480fd001603e43e0400b8f96000c07e80010f7a002c1d3890d0f721f42005c7cb00021ef4001807b07c23914174873d21f203ba004c7ab00ba1f6c3be400380063d5c07e8069000601741828ef10015000e07e807b07ba099c00180090642217a005c0050edd002607e807b07ba099c004865f0061002604180810c0d000e07e807b07ba099c58f828500fa03f403d83dd04ce086c001800901aa0f341344009832e086c14c884d005a42841b1400384360404004829516a2000c71c8c710be5000e14d800b000602e403f8083193232841198246801303f403d83dd04ce02c405d80b7017201fc04180d9079a18f434c80ab19420024628800d0a7e3322080c0fd00f60f74133807d042a086c8528e75166a425c15980d501b209a40b980ab9c7231ec2f9407d81fa01a45a280fd00d2020c04081970a22443c71c8d6e80f701f403d81030f8101ee07e811100d201ec0558101021e40241908b6710bd044608a80aa80f702ac03e810101fa01ec088810f022e165442b41178dee03f2081c0fd064202ac03e8103020104461128101059e02ae055810100ba04443cc407d80ba02ac03e87990202044603f80811eb20e443f5407d80fa0402055c0fd015604262fd867a815703f4055810100fe020c33086750212045c02e878b02221e9208bc05d0ef9042607e86750cc202ac080807f01061f6c08b87b70fa21eac0848dca822f1f6c0808337020203f433a8661015601fc04187f70fbe044681481098ae2157a055c101072202ac02e877d015601fc0408f590f5502ae02e810101fa0c8408487a5066e1f6c3fb407d873a020c03e8081000a406c4708111022a0a4c60080ab1add04562bb8100822301a407e410985ba0402081c07b029e215a00ccc3f0031040608087af000a1d8c07e804d1de220143d78103065203f4026867f0642203c1e38f250df23a8a083c07d01020aa207fc05d0f4903f608380ff01fa1d5a083c0ff0eae01fc03e883b034e046c0838f891059041e03f80831e9d)))) (q (q (q (ReplayFast.packedGroup 6 0x269c091893115ce068c0bc80a30722290c01b80a78d9e0042051cbe114d5027e1ce8a6a812b281c11e8be7124217141c5408f94d6040c7e0408180ba269a03eca6b00fa23645f0807f800a24c203ec05d134e2b5c80f8f2515520e9c7e08931074601a646c8c77072a290a030c2830021015620b8b18808323640618e531485008600a802100820154133913300fd015600a80211e56109c11d83911f12023c09a40418042090400a4021a09a005601080150bf203ec02d83d513dd00ee3818033853a4182010c0e1002b00844e680150066407c019802113f6001447d8c7f140a00ec06589be80770084019800506e6165c1334033941200cc3dc89fa806700547c4811b004201744a38033140a25e42c282670f8644b426a9014806717ec61240158042017414b805b002a01cc2a78ff2802b0e5c02d80330a9e00545558061145500ce02d8ff280430e64087839d004200ec33b80328077043c010803b0412158c3558040809b05f42b94041814e043c0208a08804300847c483910236043c71989be80770e7401d40419ffa17ec0ba403b87320e6c0878041012a00ec2a78f2b13cd00ee053810f1fe500ce08789fa80430e6408789468033185c18240118032004401980690042099c1d18397060100860188032802300440888032802300cc02e8021002200ec040804d13e90046019805507aa01f40088033015e00c40dc407d80aa00cc010806914be027c0088005123e0bcc4f980fd00fa2ad204fc05507aa00ca02ac033009a00842fa89f280434134112803301ba03fc74b80211375011e35a80d48067001402e8995006629f40238ac3124a08bc19c833f0cce046c2ea8417084214dc54b404f845e01266a385d4808f00ec4928047159a01a453089f7006629f42718f3b1ad1011e41e80190b2a03ba019c01900661a040238acd009203bc5614049803201240108117146d011e00c804715860e5c51b904d044a017474b899480930e8c49240478bee00641d1810680770e8c00c40398c2a40f2019c03300722b32019c0ab00662b0c2fb805d05962652019c033157600ec00c83a302620e744928de314c100ee0198abb00722b3427480a3002200641d1839d124a29847e08f3305da168a01cc01100ba265400c8397074628dc492831b00720d2c7a58ac280731bb40084033802220f41604021872e006601089f7004200cc00c88c7007600e402486e3146e2b3453e804f158601545648395124a0bcc0238f5c80ab00840198019118e00ec01c80490dc628dc53e8acd0c2e0e5449284e31e65013e0108033118e00ec01c8acd00de02aa024c021107a012405485348093006401c8021159a231c01d80330dc628dc0248ac300de0482024c021118e00ec3748a968033008441e80190582004201dc05d0042265201cc02100ba265400c800100422b0c41e88c7007202a40a68a970246107c58c4039804227da019c06914c2008601880e701ba008444286e913c5008601d805d003216740aa8021131e00040848992804301544618041044a03944618041044a006400089f50bf60d0200cc03900d2006452e8a610222012452f80cd000a242200cc019157600c44f84019818a231c0678019004227dc3418a97107a02d41288a7c8043033c00c85bf018a013c51b892113ed006601c80cf018a231c0278a37107a01744ca8069072a2494058809f0236048c4708a9721b200642178a7d13ee0bf4019874702f20082067c0c5158602ac062804f146e033c02e8ae51329033e02e8995118e2a5c1ca8e731249031602a81110072012602480ce80330e5400c8429018a04ec3ec411180d200c413340dd80ba00c44a1404f80ba00e406e886f132a07a4088805506e6013c8488010822301a4088826681bb432c74b80dd209a2b0c11780aa81bb010402a811500b6033e3dc801080ab00c4073403980ba033c01c80dd1326231451a8acd1a9e2a5474b82250082015408accab1609037601c80dd00d20454530403b806200ea06ec03901ba045446340dd83d21e545f080aa807300e455d804d01b900e601c8ab500762aea01cc05d010a27c401c8aba819f047408c89f500d227244f88be1019d047644281198062231c0188119023a04861ca8924823b01a45308be1157504660188acc822b1544183406980d20e6c08a411780ba40744ca4115924a0e4451b805d132a045480e8ac2822b006c51b410780ba2654165892482033a7c79584db15a5039e01d89f280d301a405383d50021033e1ca88f68197413c065400f81ce003a063ca49148e185c52240718b7601c202dc0cf0b7a031c318856f026e3e0c34e840d02020a3c02d4101818e165c87780cf80620404067805d007619f2063c031018d04061cb8031018e0e8c2cb40f58c6e083200ac54f002901f6141807c81db0f0c83c84ba819f00c405780c7814e099a05fce97148902f6521822f12bd029e00280a7072202f404782c0817b184c053c031014e16f4053805d209a08dc1c88241017a023c17e8673066641747c440bd814e01a4826822500ba0d040fb40a7858e0e4408780bf0c620e6c05380bd0f8a26fc13d8587049902fe74180a7858e043c03480a6816f18ec10540a7849619fa04fc09f067d028e2a8854b152d026e0bc8b5e80e7271c0188a5880b7001c1ff405795b624ac85d80628097) (ReplayFast.packedGroup 6 0x59e00a87a282cb00543ce4161802a1f3a0afc0150eb1057600a877282b700544174159802a21820aac0151019054600a8a20829f0054532414d802a29ba0a5c01514ed052600a890e828f00544be4145802a2a320a1c0151499050600a8a8e827f0054540413d802a206a09dc015116504e600a88d0826f00544714135802a219a099c01511bd04c600a896e825b00544af412b802a2532094c0151311049e00a8a6c82430054556411d802a2bb208cc01515b5045e00a89d2822b00544f64111802a2462087c015126d043600a892a821300544854107802a24ca081c0151271040600a877681ff005456e40fd802a280207dc01514e103e600a8af081e7005454840f1802a2922073c0151565039600a8a4481c3005451340dd802a241206dc015148d035e00a89c281ab005451740cf802a1fd2066c0151369032600a88fe818b005450840c3802a22a205fc015113502d600a88e48163005447740ab802a2bba051c01510f1028600a888e812b005445e4083802a2ac202fc015155a2dbc46f404b800a005402e83051266012c001822f072202fa025c39d002a0e4402e8305009609fc7198a44809700541c8804b00022b6c461801511be24cc5228a8d01261384647841701ae3e3c11f80108097005446f893315da230c546810115b61bfc2be4037802a012c536805f002a020c02e830511be0dcc04a8005006e24ca025c005002a012c576808311be028456d8be11265012e025904f0135028604d90490095026e00a8a0c80970054522804b0135027e17a80108097005404f804b000a24ca025c0150106237c0f4805d060a0a6c0478be104fe012c576409f802a01741828a450636000c0028f4b1265026e56d901f012b005402e83050106237c63b8aac810700541ce8a6d04ee0e5c00a8a45021a020c00a805d060a0e8c74b8933069608bc0014083802a2bb47e083a31265020600a89371266185c49c4019802a26d400c804480fb0da40a990d280a7109402940318b220042010c50d002100560188021002900ce169803280b741ac1284015802a413411280db00b5011e023809680b7016c37b803100ba253a035d137002101a67cb8010809b11ac020c567002100d617790f4804f18ec10883cf05060cc41e18026802b00c400a403381520562017c34905f6420c091872b04fd000e02088d9010200cc46c8003006a290c0178a6b00d20134008406991b201a44988003005e29ac74f84db006a10ec0358417094e323c5444069805e0e6c53540038006281a019c03501aa290a001c02f14d6054c0018ad7006a290c575806900222d8c1de823d155201940194069806a290c040831b10aa02ac46c83f301690106017809e806b39b4017c081005e07840418069155200d446c807d0ac60102017c03511b201a45548123019e00ba041c03511b201a45548123000a24c41ee8ad70186023a034c003016200bc04a8a070e8a001400180b1005e2bac01a88d906da0ca403480f11bd20e9c1e283e3161e083c0f0828a80fb0014498802f15ce03347e0406990aa14d40548a06806b0e5c017c00307ba07fc52180a300062bac37188d8804f028446e40038006392c017803501862364001802715122b5c535805d134e01a400286d5126204b404785451b3d01a6017803511b22b5c535807d01922b9a001c05d134e2aa4001806915520e8c001c027010623641cb8002810701744d38027151200d456b802f14d6020c49840418e7e35fa01ac8550581009e42a82c110aa00d405580410a1a10ec1188b79004e0e245d34041955200bc05580c311b201744d3809b0d9d00d601a839700ba269c0178a6b15ae236406180411552048c0478931072a00d203ec02f00f9023e5888bfa808300bc06188d900ba269c53580051f1224c408d8272806b0044017805d134e290c04788d90186010401a811b1f122aa2047cad710aa392c1d18595011d00be0198391148600bc56b901f01b900be0178391148601744d3839b12620314047803783323e245d3811b00220cf40be8ee71eb100be544839b12620e7446c80930722290c0628ae700ba269c6148ad7005e3d54554846b02463d0c01b801081bb01744d380d598ee2aa2019c03311b1031606a80c516d6079c10c812a81ab0c2c87c80c595c60f741c88a43013e01744d388d9050e00440be90bf073624c2058c0b1018a08e450340cf83522c4407940c5818a033607c8a0681970e9c6f440c581562b5c72288d8816b2dcc55440b187ba07fc5218aeb01622b5c85c81791d360202058c0ab15062362055c39d14d601744d380ab031216445218ddf014502ae575839714860e74535805d134e0eb4051c31b07c23a5c1bb829d074624c2001c003148501fe6898e968007000c019c3dd013d000e498819914d60e8401989a715d60c6c74b8003040e0f82019c68112620dcc1d089a706363a5c1ce8a6b03fe00cc1f0402f95ce2a241b98199005e01fc235806a80ff01744d38729082e32ac7cb402f95ce2a24272801102fa00bc647807e805f105c017809300fd00be12281a6800724c45448a6b07560ea41d388510d26185472e8ae708323ccc01784e709be000a017c2f3005d023e4988ae7014623641ce808e814701744d38aa90b3a066409180a301860e44521803700222c6c2c88ae3039a0932051caa900ba)) (q (ReplayFast.packedGroup 6 0x28c058812b065203040228be105e63f0420c8085074e01ec7268179033a094c24940c1816e00e42b88129014603040f081e9010a000403d80030ac6393428281470336359a060c0cb07c502de2858f7f000a030400180ef0bee02dc0628023023203b40834119816e030400180ef0bee03140028023020e142c5bc8231000a03bc0bf857b065e0c02076c61f0c5203b2077c6ff000a030405b80ee820315dc01740ef8006008c2eb40ed832a03067c48f2b084e04bc82680b702c21a1a05bcf89016e16f428586730632046c02e83f30676059a05bc05d016d01d603a810c816f02dc0b383f2816f001405b810107e502de572800280eb000c042901d00c500de01b81b2807f4074001402d803a051c02280b105e600b404285f7164d00b603080af200200ba00ec02d008a02c4066801d0b6a04c200ec0b106e6017c0668075010a00fc00e812880eb0dcc058805f005204aa016c0b106e6059c0168075016e04c203ac0b106e600b42c3804501de14ec12f802e804f02c41b9802d008a059c01385710d221a5430a82e700ea0e74076813120aa0302013c8c301620dcc016806102ce061c08c846b16ae30a41d28027025504662ab8060820b033424b81050002067c03a839702321a2430a839d1b3604c208cc005023202c20d0c0b10d1604663318119060200ba0cfc3a7033e178c098419f80720eb41cb812c812304a474a8090832f02fc09180d4807f0e6401f41958a1613620c8c05d0261063e7ae8002831b108402441878a0a019e033811080d705e403540d381a60372093ce3301ba038468d80be82434134011411d883e000a00cc019010208bc08e40d38126038200acc2901a60e7402e839b03120e440938121005e017c00a8001062a000a093c12707220e7409180bf02be034c02e839b0312016403cd01d00f2000a090c39d00ba034c0904133819a048c05a41278722034c1ce805d07360624094809502660ba406a8127033e0aac0c0c22502af08bc0a2d04d0005049e1ce805d01a60e6c0c490bf024d04ce02e80d302520e741c880d50636096c1d3839b03123f4c093c02f024300a402c411d805e020485d80c68233000c2dd85d51fa602f2083cfc3005d01062b88040804300842984105828e000420e800280eb00e4542813080bf006402f403980ea046401c8107008900e600280390016051c03a80b10146059401e8001019a000c08e81a503520f8c0bc8105074e07141d683af025a04ac24983e704ea0bc46e48043045210746cf846b08da01aa08ec00500ea000400180390016051c0f0841d0d0a129201cc0750072011473081e104e20f9a01cc075000a02c401c811d01df18547bd86968073001405882f30c8203bc03a80a3023a006401c8275054e067420c411d9e66136c7b2841881df01d40778045020e04660f085b0820f001420c80b081df01d41ee80050146398427881e1034a068c046811b096211ac1d280ef1e9e3e2409440758146021403a812d020e046459b811b023a034401e80cd024215d475e855902ae04a2090c0ef00ca0102077c0ef0301047604280a3000a2f8405841198146021400280b10e8e051a083c179020e01940084107800a02c4051808503d2041c20c8044820f028c0f4803d019a241c7124075814602140f48005016201d484880cc80eb0dcc04281e9007a00b402281471ed20bcc03a83750e8d00462b4801081eb15b400840ef890e0042059c483002101ee2c0801080cb144c008404b81be1aea023c0d901e900fe4618045010a13a400185f70c9600e4059850b1fa2059c5d0402d807e0a6c2cb401d825a007400880650095007614d84870b8a01ec148801d005a0884378403f81de185400c803f0e6604aa01fc0ef008a00bc30d8619053606140968085092e059409882f3054a0a9c01f8fc117c210641d581eb008d03be14d8185005e0114096805f010a03bc12685711d2a396a077cf731186000a02fc05f025503ae6ee800280bf04b401780cd01ca04c40c2816700f2017a072cf67075a198c7e940ab807a040c4ac839d0211027601e80ee813708bc7968615013a40f203fc05d019901be09a81e90211017e7b9800280970e74051403d8b2a03ac18882e91cba0e9c1f08154806f061c008402f800a012c093810700be04740c78133005e000c03781c6805f063c099802f028a041c025812700be047417984e316b63c6c647402f8096049c01b80ab005e04cc01e83ad031900f602f811d0096049c7e08106805f0174017805f023a041c0258127060a01bc01e800280bf012c093818f0266041c02f811900fe391407283a70e62026a02fc02f0002000c57281c6805f0174182805f020e00dc0258191026602ac09386e3005d017e090819102660174182805f1afe39cc11284170327178400141918746063e083818d00ff00dc025812701560eb41f0805d00fe0c12047c1e9011d06361cb80e4805f0e540724015802a00ba0c5c0152251000e00a8002818f005406340e3802a038a05ec0150179015e00a805680cf0054033400b802a002a05cc0150171016600a805880a300540284023802a008a015c0150055009600a8024831300541a44185802a420a0c1c0151fe905f600a824880ef005403b417b802a08b20bac0150e7d05ce00a81e282e3005439d416f802a421a0b4c0152101) (ReplayFast.packedGroup 6 0x3804112829b02410046008802f1d2e08940028f5d0045006e1d180dc80270174096401180ba04aa004c03d00ba006c0378011002600ac1cb803d000a02c4066812d010a0eb4015812902ca424438180e903ca0bac04e8e950006068429585210af2010c11480088057021400280cd01460154541812c80270044037801b00ba00f4002801306e600e40188e33005603b45418090807301bc02e80110026001400d831b007a3a5c01c80e70076044201cc373013a01d474b809d000608ac719811f00860c6c01e854b207e14947a585070206057405580bb21221b744d74013800a004400d8013072e035403180dd0a9614943348f4b0115004e0028055003603546bf80be802301bc02e803d0022039c094801302220e5406a83a300ed004e008805d02520004001801b009d0046037801b00ba00f400880cd00b204b41d68013028e13c401e80cd025a0eb40028001034215c48348038802700f400280cd000204142b881a080230004001801b007a00fc0088d7f1d2e02d411783a302050046037803f06e6167400d8641075a01244ac81790022048c0488012802314a45fb85030cc23ea400840498002000c2ce864103323a5c117801386364244381895920c203a40dd82c305f2004c0f7403f8002000c00d8049072e0e8c06e8001007d012600d805d1afe012405f822f072a00aa037c06f0002000c02c815100ba04c40398c771d2e030c117807c80df01640a8805d026201bc00181171d2e08941178f87021101be02e8131003601cc037808d16920274061408d80e6147c58c406f803601cc7518524807f013c001401b80ba00fc098806f02120e540a8801b007e01bc03ec3a3021101be01f805d0262105c037839702a201f474b406f80ba00fc098829b00e6030c63b805502a100fe20b805d00de0e5c04681290746044406a803f01c61782046c06f083e022e04e800280fb0894117819280df001403e808d082e022c02e808f00de107c2a580030bc20894627805502460242037c03d00aa01ba048c03d016a02fc030831b0075023e051803903d215c42a585a4811b021c03e408b80ba02140c58e3300aa018a043c001023901f6002805d007a039c04a81290dc6015406a40778dc60252037c0dd02120434081806f212101a603285bd011e102c16980b30405018674b8197067d015e341868e809b03fc2a580828063062c045402198ee04da007c0b7001d006e0b88e32801f0174007859d0042006c0a3812901223b6c20d850300620134394401b8042015c017801b000605d42fb902c8037006c034405780d2021c007859d007a05ec27c8021000610c40ba85f71ba9008602e8069007a011401080a7006205e46ef8e9a8043003c01e8141016e3b6c041400f807a003c0ac82c101fd003e02b800f005e008403090ef000603f41d1805d028e01a471980b701dd008602e8069010a3a5c112814500ee017404280691d2e38cc09f8057001e00bc2dd85cf00fa00841d1818a8043046c010407d88e205ac767407780ba02140348e97001e00bc075902d016e01da02bc00f00d20dcc02e809f00fa053c086809305e6000c6ee805680fb01a401780af0196052471980b702360184238818702fa382c1008179036e023403e40cb815e0184017806904f63d6484483a70bd6383c302813d028611cc1d48f630832442c82340af80ba04c4030802f028e11c40348373030a02c430287371f81027e065800f015e00bc034810d00ba021418d809f1fe1032e00780af021a04fc017847100d209ec7ff8e0f0cca185415d40af80d201740178061015e09ec0658147073a07cc05140cb80d2005471940af802a01a402e8e330161024e042901d021900b601e805d005a04c2007c00500d2032c0578c29021a00fc06580af18520e7405b810d027e04e4049818b001d02be02e80af0109032e02e80cb010a01a41b9805d007a04c401680d90005032e057810d029e032c001822f057a380206cc5bf00c23d74790817706aa042c06c858b0c6e146c2d940cb810e01a6002805500d101f62ab84a10ae21a12007c05d0b7e0ac4007406981c201f403180691db6032a069c3191bd101f603480e1000a037401e80db00fa02fc06984e3191e128420b841d08d611c4001802f1e0616a421e8f8280fb001406e803d01b60e7414f815080d3038400280dd00fa01a208cc225209a02f203ec03d00c2036c03184e5073a05447e08f33074e0462034c05d025a0014070803d00c2036c06e8063017e15f420b8be102a201a406b833f024e0da41df80bd03c201f41fd4069823601a40cb41198c2a00c434c40fd88e23392065c0b701a9030607a8f010021023e0328fea80b3001402ac39701820d9402a80590002000c05b80c9014239cc08a4059872202dc060833506ca016405080fd022e023c064405580aa0d94062405582320a141c880cb02320ca40608335025e0154060833f0196041c06040558722032c08c832901820cd405b802f025e1d7400187970eba000c19f82250676198c0fa82a104ea0a7402a83a71f460f8407d4055892605e40d385e100aa0252097c0b702e2054c1b690951f81046606480b70182028408c80b7022a39cc0014119866a01641ac4107844a08bc0c740ef8296048c09d40ed8266039a065c3650191030602e8391016e04c401c85710252))) (q (q (ReplayFast.packedGroup 5 0xe7402e80030252044404a80d50ff60402009c01100124134001841f07360e7402e852b0312148411782cf02550046004839101a2036c0418021001b0e74004c05d0012016405640098012008c00b800f002203cc009800d072e03c2006c0fb0746040c01782f306e600cc85d800d044a017400c81448027005c0078011072e03c40098e9707420332009c017001e00441d18103020e01fa008c05d002600441cb8017001e008c00d802f0056001406e81110162009418d83e107c60cec74b82ef024a256404c8ef5006a012c80c864902c500ae00880170055006e0088017003600ae1d181488037006c00180230c2e17dc038401b804617f40098011072e005c00d814701c20c3c4ac81791f1a030461f80f48037185c00d83ad1a8a1a24113868d08d6198c2b8806b215d006e1cb801a802701f4008c29b00aa004400b814300460544009802f0c2e09ec70786030c0a3e9c333846b0ae201ac1be4013802206440a881071d2d00461cb80230022004c0048017001e0bcc1f083ad02de038417983e1075a00ac016822509c63ccc7ae80c6805b0bcc1f083a701a60ce2015c335000602f40c64013872e008c2da8012802f008c00b802d00ba00140158131019a16d4058402b805a002400b8037011200e40088e97044a00aa01ac109006a0a048304039805a001401b80170046000c01c822f0222040c08480990bee20a201cce97005900de002802f00ba00b400b83970046002401b827b00be00e407d81811c0100e6008802d0046185c0728155007216e42dd805b000500e601680230c2e3f9201bc02f002e00240408023005a005c081810900ba02c41878397004a01946a2846b00821a32019c02f04f605a43818108805b01741cb801702a2002401180110746037401680c70066000c0b98f2c8067033c2de805a805b0e5c2e580dd072e054409680cf00ae000c0b9809a802f0e5c0118199002e05441d1805d01aa1a0406e82f3025a125c7e08419023206fc19f82a50556049416680df012e0ed438786b2802f002400b83a3005900c60948e9500d900b602e802d004e000a00bce97002e0e8c033402b8b7e16a42168032802f08940ab802300220e8c6ee80030bee107c13680170559008e004839701b60e8c004805d008a3a5c004802300ba011418d8373021e03e4041800f002208940c1800306da401407f804d1c66046c01584db0b56168c0f0857102da03dc27f8047099a00bc23786988057014c0ac80a50766178420b903f006e02a422a402380120344004814d0d020e5c06d805101b60c6c1d190611d2e42dc0874011872e0024062811701ae00441d180c904f6) (ReplayFast.packedGroup 3 0x2c003839b01b9003614d80550022002c06a800d16de02fa008c3350232002e0088115001604440ad807900110046005800d001231dc0af813500f2003463b80a080170e6c0044001800e004c0068001044a0182003c00907360152000c0090736015400480110aee01740948013001200441cd90a5030a001c0008015003e0b941ce80870c3a1af4618400780ba0024008839b030a004c0b381290162089474a80310256000c1548f9d0b7a02740058007082e40fc0344013801241340018017083e004c00c8015041216c45fb807a8033000c20f805d001200441cd8e95055a08bc7e18100802f0044004839b00aa)) (q (ReplayFast.packedGroup 1 0x2602e80070002190400280b10012015402f812d0016000c00e812b06d200a405c400b800a017400380b10002190402f8009022604aa003c009001a) (ReplayFast.packedGroup 0 0x5b8005000e0004320805d0012003c00180550259000e013801d0005))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25962 : (runProg 6 (evenMask 217) (s25962,get4 s25962 0) p25962).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [2, 4] 0 1 (by decide))
  have Z3958 := (m.poolC true [52] [2, 4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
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
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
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
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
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
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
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
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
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
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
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
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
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
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h36 h46 h54 h58 h61 h64 h76 h84 h94 h107 h108 h115 h116
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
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
  have u100 := (R u36 Z1818 36)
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
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s25962 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4432,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u76 Z797 76),(R (R Z5492 u27 27) u124 124),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u1 Z1666 1),(R Z6980 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4955 u27 27),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1046,(R Z5736 u124 124),Z1046,Z1046⟩,⟨Z1900,(R Z7276 u116 116),Z1900,Z1900⟩,Z3211⟩,⟨⟨Z387,(R Z5221 u27 27),Z387,Z387⟩,⟨(R u84 Z1213 84),Z6725,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2082 u100 100),(R Z7472 u116 116),(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3522⟩,⟨⟨Z620,Z5375,Z620,Z620⟩,⟨(R u94 Z1475 94),(R (R Z6844 u28 28) u108 108),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R u107 Z2428 107),(R Z7701 u108 108),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z4258⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4558,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z854 65),(R Z5519 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1729,(R Z7033 u108 108),Z1729,Z1729⟩,Z2853⟩,⟨⟨Z288,Z4983,Z288,Z288⟩,⟨Z1082,(R Z5772 u124 124),Z1082,Z1082⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z7326,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,Z3322⟩,⟨⟨Z458,Z5288,Z458,Z458⟩,⟨(R u121 Z1265 121),(R Z6760 u108 108),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2145,(R Z7561 u108 108),Z2145,Z2145⟩,Z3665⟩,⟨⟨Z663,Z5402,Z663,Z663⟩,⟨(R u126 (R u94 Z1545 94) 126),Z6866,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨Z2472,(R (R Z7759 u28 28) u108 108),Z2472,Z2472⟩,(R Z4307 u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4648,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z906 84),Z5571,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u115 (R u107 Z1808 107) 115),(R Z7159 u108 108),(R u115 (R u107 Z1808 107) 115),(R u115 (R u107 Z1808 107) 115)⟩,Z2878⟩,⟨⟨(R u71 Z319 71),Z5029,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1129,Z5825,Z1129,Z1129⟩,⟨(R u7 Z1995 7),(R Z7366 u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3385⟩,⟨⟨Z491,(R Z5317 u27 27),Z491,Z491⟩,⟨(R u94 Z1319 94),(R Z6796 u28 28),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),Z7612,(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,Z4065⟩,⟨⟨(R u7 Z714 7),(R Z5428 u27 27),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1588,Z6889,Z1588,Z1588⟩,⟨(R u121 Z2541 121),(R Z7789 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4347 u27 27)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4724 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1007 84),(R Z5630 u124 124),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u36 Z1834 36),(R Z7223 u108 108),(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z337 7),Z5053,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1171 71),Z5857,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u36 Z2041 36),Z7416,(R u36 Z2041 36),(R u36 Z2041 36)⟩,Z3447⟩,⟨⟨(R u76 Z578 76),Z5339,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1392 u123 123),Z6822,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2332,(R Z7656 u108 108),Z2332,Z2332⟩,(R Z4196 u27 27)⟩,⟨⟨Z758,(R Z5463 u27 27),Z758,Z758⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6925,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z7823 u108 108),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,Z4392⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4456,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u76 Z803 76),(R Z5498 u27 27),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u65 Z1694 65),(R (R Z6997 u28 28) u108 108),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2761⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4960 u27 27),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1060,(R Z5741 u124 124),Z1060,Z1060⟩,⟨Z1911,(R (R Z7288 u108 108) u116 116),Z1911,Z1911⟩,(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,⟨⟨(R u65 Z415 65),Z5239,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1221 84),Z6741,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u57 Z2093 57),Z7494,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3547⟩,⟨⟨Z635,(R Z5380 u124 124),Z635,Z635⟩,⟨Z1484,Z6848,Z1484,Z1484⟩,⟨(R u107 Z2434 107),(R Z7719 u108 108),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z4264⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4580,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z871,Z5544,Z871,Z871⟩,⟨Z1755,Z7073,Z1755,Z1755⟩,(R u115 Z2857 115)⟩,⟨⟨Z295,(R Z4989 u124 124),Z295,Z295⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5777 u124 124),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1954,Z7334,Z1954,Z1954⟩,Z3351⟩,⟨⟨(R Z462 u12 12),Z5294,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 Z1274 121),Z6767,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z7574 u108 108),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3756⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5407,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1555,(R Z6870 u108 108),Z1555,Z1555⟩,⟨(R (R Z2479 u64 64) u176 176),(R (R Z7768 u28 28) u116 116),(R (R Z2479 u64 64) u176 176),(R (R Z2479 u64 64) u176 176)⟩,(R Z4313 u27 27)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4666 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z945 84),(R Z5586 u124 124),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u36 Z1822 36),Z7176,(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z2897⟩,⟨⟨(R u71 Z324 71),Z5035,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1139 7),(R Z5833 u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2010 71),Z7377,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3412⟩,⟨⟨(R (R (R Z518 u12 12) u27 27) u43 43),(R Z5323 u27 27),(R (R (R Z518 u12 12) u27 27) u43 43),(R (R (R Z518 u12 12) u27 27) u43 43)⟩,⟨(R u94 Z1331 94),(R Z6804 u116 116),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z7619 u108 108),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z4084⟩,⟨⟨(R u7 Z722 7),(R Z5435 u27 27),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1594,Z6894,Z1594,Z1594⟩,⟨(R u121 (R u115 Z2548 115) 121),Z7797,(R u121 (R u115 Z2548 115) 121),(R u121 (R u115 Z2548 115) 121)⟩,(R Z4358 u27 27)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4936,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1017 84),Z5640,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u36 Z1838 36),(R Z7244 u108 108),(R u36 Z1838 36),(R u36 Z1838 36)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z342 7),Z5201,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1182,Z5861,Z1182,Z1182⟩,⟨(R u36 Z2047 36),Z7433,(R u36 Z2047 36),(R u36 Z2047 36)⟩,Z3472⟩,⟨⟨(R u76 Z586 76),Z5346,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u84 Z1425 84),(R Z6829 u28 28),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7671 u116 116),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z4227⟩,⟨⟨Z774,(R Z5469 u27 27),Z774,Z774⟩,⟨(R u94 Z1633 94),Z6937,(R u94 Z1633 94),(R u94 Z1633 94)⟩,⟨(R u115 Z2658 115),(R Z7829 u108 108),(R u115 Z2658 115),(R u115 Z2658 115)⟩,Z4410⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4468,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z817 1),(R (R Z5506 u27 27) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1703 65),(R Z7018 u108 108),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨Z264,(R Z4965 u27 27),Z264,Z264⟩,⟨Z1070,(R Z5752 u124 124),Z1070,Z1070⟩,⟨Z1921,Z7300,Z1921,Z1921⟩,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R u65 Z424 65),Z5267,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1226 84),(R Z6746 u116 116),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u121 Z2119 121),Z7506,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3609⟩,⟨⟨Z647,Z5393,Z647,Z647⟩,⟨(R u126 (R u94 Z1530 94) 126),(R Z6852 u108 108),(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨(R u107 Z2439 107),(R Z7733 u28 28),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z4288⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4588,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z884,Z5550,Z884,Z884⟩,⟨(R Z1759 u100 100),Z7110,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u115 Z2862 115)⟩,⟨⟨(R u7 Z302 7),Z5008,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u94 Z1107 94),(R Z5786 u124 124),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R (R Z1974 u110 110) u118 118),Z7342,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z3357⟩,⟨⟨Z473,(R Z5301 u124 124),Z473,Z473⟩,⟨(R u121 Z1280 121),(R Z6775 u108 108),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),(R Z7589 u28 28),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,Z3854⟩,⟨⟨(R u94 Z690 94),(R Z5415 u124 124),(R u94 Z690 94),(R u94 Z690 94)⟩,⟨Z1563,(R Z6878 u108 108),Z1563,Z1563⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),(R Z7772 u108 108),(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,(R Z4320 u27 27)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4685 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u115 (R u84 Z952 84) 115),Z5610,(R u115 (R u84 Z952 84) 115),(R u115 (R u84 Z952 84) 115)⟩,⟨(R u36 Z1826 36),Z7182,(R u36 Z1826 36),(R u36 Z1826 36)⟩,(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,⟨⟨(R u71 Z328 71),(R Z5040 u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1146 7),(R Z5837 u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2018 71),(R Z7384 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3424⟩,⟨⟨(R u107 (R u76 Z526 76) 107),Z5327,(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨Z1372,Z6809,Z1372,Z1372⟩,⟨(R u36 Z2259 36),(R Z7629 u108 108),(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z4112⟩,⟨⟨(R u71 Z739 71),(R Z5440 u27 27),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1600,Z6900,Z1600,Z1600⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z7804 u108 108),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,(R Z4367 u27 27)⟩⟩,⟨⟨⟨Z141,Z4945,Z141,Z141⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5652 u124 124),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1879,Z7258,Z1879,Z1879⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z362 71),Z5207,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1196,(R Z5872 u124 124),Z1196,Z1196⟩,⟨Z2070,(R (R Z7449 u28 28) u108 108),Z2070,Z2070⟩,Z3498⟩,⟨⟨(R (R u76 Z595 76) u108 108),Z5351,(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z6835 u108 108),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2401,Z7677,Z2401,Z2401⟩,Z4244⟩,⟨⟨(R Z781 u12 12),(R Z5481 u27 27),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1640,(R Z6955 u108 108),Z1640,Z1640⟩,⟨(R (R (R u115 Z2664 115) u116 116) u123 123),(R Z7835 u116 116),(R (R (R u115 Z2664 115) u116 116) u123 123),(R (R (R u115 Z2664 115) u116 116) u123 123)⟩,(R Z4414 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4544,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z847 65),Z5513,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1713 36),(R Z7025 u116 116),(R u36 Z1713 36),(R u36 Z1713 36)⟩,Z2828⟩,⟨⟨Z270,Z4976,Z270,Z270⟩,⟨Z1075,Z5767,Z1075,Z1075⟩,⟨Z1925,Z7314,Z1925,Z1925⟩,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z436,(R Z5275 u124 124),Z436,Z436⟩,⟨Z1235,(R Z6754 u28 28),Z1235,Z1235⟩,⟨(R u121 Z2126 121),(R Z7535 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3645⟩,⟨⟨Z652,Z5397,Z652,Z652⟩,⟨(R u126 (R u94 Z1539 94) 126),(R Z6861 u116 116),(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,⟨(R u107 Z2446 107),(R (R Z7750 u28 28) u108 108),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z4303⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4640,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z897,Z5566,Z897,Z897⟩,⟨Z1763,(R Z7141 u108 108),Z1763,Z1763⟩,Z2866⟩,⟨⟨(R u7 Z309 7),Z5015,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1114,Z5820,Z1114,Z1114⟩,⟨(R u7 Z1987 7),(R Z7353 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3376⟩,⟨⟨(R u76 Z480 76),(R Z5312 u124 124),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6786,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 Z2226 107),(R (R Z7593 u28 28) u108 108),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3950⟩,⟨⟨Z705,(R Z5421 u27 27),Z705,Z705⟩,⟨Z1583,Z6884,Z1583,Z1583⟩,⟨Z2507,(R Z7780 u116 116),Z2507,Z2507⟩,(R Z4340 u27 27)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4710,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z999 84),(R Z5615 u124 124),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u36 Z1830 36),(R Z7198 u108 108),(R u36 Z1830 36),(R u36 Z1830 36)⟩,(R (R Z2927 u116 116) u118 118)⟩,⟨⟨(R u71 Z332 71),(R Z5045 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1163 71),Z5842,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2023 71),(R Z7394 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3430⟩,⟨⟨(R u76 Z573 76),Z5334,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1384,(R Z6816 u116 116),Z1384,Z1384⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R Z7650 u28 28) u116 116),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,(R Z4116 u124 124)⟩,⟨⟨(R u71 Z746 71),(R Z5457 u27 27),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1604,(R Z6913 u108 108),Z1604,Z1604⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R Z7813 u108 108) u116 116),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,Z4372⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R Z4950 u124 124),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1028,Z5716,Z1028,Z1028⟩,⟨Z1894,(R Z7268 u108 108),Z1894,Z1894⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 Z368 71),(R Z5215 u27 27),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1205 u20 20),Z6719,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2077 u100 100),Z7461,(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z3505⟩,⟨⟨Z599,Z5369,Z599,Z599⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z6840 u28 28),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2409,(R Z7684 u108 108),Z2409,Z2409⟩,Z4251⟩,⟨⟨Z788,(R Z5487 u27 27),Z788,Z788⟩,⟨Z1649,(R Z6967 u108 108),Z1649,Z1649⟩,⟨(R u36 Z2680 36),(R (R Z7849 u108 108) u116 116),(R u36 Z2680 36),(R u36 Z2680 36)⟩,Z4420⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4440,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z799,(R Z5495 u27 27),Z799,Z799⟩,⟨(R u1 Z1672 1),Z6981,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4956 u27 27),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1047,Z5737,Z1047,Z1047⟩,⟨Z1902,(R Z7279 u108 108),Z1902,Z1902⟩,Z3229⟩,⟨⟨(R u1 Z389 1),Z5228,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1215 84),(R Z6727 u108 108),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2083,Z7474,Z2083,Z2083⟩,Z3524⟩,⟨⟨Z621,Z5376,Z621,Z621⟩,⟨(R u94 Z1476 94),(R Z6845 u28 28),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2430,(R Z7708 u108 108),Z2430,Z2430⟩,Z4260⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4560,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z856 65),Z5520,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1743,(R Z7049 u108 108),Z1743,Z1743⟩,Z2854⟩,⟨⟨Z289,Z4984,Z289,Z289⟩,⟨Z1088,Z5773,Z1088,Z1088⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z7328 u108 108),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,Z3323⟩,⟨⟨Z459,Z5289,Z459,Z459⟩,⟨(R u121 Z1268 121),Z6761,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2151,(R (R Z7562 u108 108) u116 116),Z2151,Z2151⟩,Z3752⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5404,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z6867 u116 116),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R Z7761 u28 28) u116 116),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,(R Z4308 u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4650,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z915,(R Z5575 u124 124),Z915,Z915⟩,⟨(R u36 Z1819 36),(R Z7163 u108 108),(R u36 Z1819 36),(R u36 Z1819 36)⟩,Z2884⟩,⟨⟨(R u71 Z320 71),Z5032,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1132 7),(R Z5826 u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1996 7),Z7367,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3386⟩,⟨⟨Z493,(R Z5319 u27 27),Z493,Z493⟩,⟨(R u94 Z1320 94),Z6799,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),(R Z7614 u108 108),(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,Z4068⟩,⟨⟨(R u7 Z716 7),(R (R Z5429 u27 27) u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1589,Z6890,Z1589,Z1589⟩,⟨(R u121 Z2542 121),(R Z7791 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4348 u27 27)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4732 u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1008 84),Z5631,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u36 Z1835 36),(R Z7228 u28 28),(R u36 Z1835 36),(R u36 Z1835 36)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u7 Z338 7),(R Z5054 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1172 71),(R Z5858 u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u36 Z2042 36),(R Z7419 u108 108),(R u36 Z2042 36),(R u36 Z2042 36)⟩,Z3469⟩,⟨⟨(R u76 Z580 76),Z5342,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1393 u123 123),Z6823,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2334,Z7659,Z2334,Z2334⟩,Z4203⟩,⟨⟨Z762,(R Z5465 u27 27),Z762,Z762⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6926,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u115 Z2651 115),(R Z7825 u116 116),(R u115 Z2651 115),(R u115 Z2651 115)⟩,Z4396⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4462 u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z804,(R Z5503 u27 27),Z804,Z804⟩,⟨(R u65 Z1695 65),(R (R Z6999 u28 28) u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4962 u27 27),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1062,Z5742,Z1062,Z1062⟩,⟨Z1914,(R Z7289 u108 108),Z1914,Z1914⟩,(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,⟨⟨(R u65 Z418 65),(R Z5245 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1223,Z6743,Z1223,Z1223⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7501,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3548⟩,⟨⟨Z641,Z5381,Z641,Z641⟩,⟨Z1487,Z6849,Z1487,Z1487⟩,⟨Z2435,(R Z7727 u108 108),Z2435,Z2435⟩,Z4283⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4582 u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z873,Z5545,Z873,Z873⟩,⟨Z1756,(R Z7078 u108 108),Z1756,Z1756⟩,(R u115 Z2858 115)⟩,⟨⟨Z296,Z4990,Z296,Z296⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5778,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1957,Z7336,Z1957,Z1957⟩,Z3352⟩,⟨⟨(R u76 Z467 76),(R Z5296 u124 124),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u121 Z1276 121),Z6768,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z7578 u28 28),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3757⟩,⟨⟨Z680,Z5412,Z680,Z680⟩,⟨Z1556,(R Z6872 u116 116),Z1556,Z1556⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z7769,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,(R Z4315 u27 27)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4668 u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u115 (R u84 Z947 84) 115),Z5598,(R u115 (R u84 Z947 84) 115),(R u115 (R u84 Z947 84) 115)⟩,⟨(R u36 Z1823 36),(R Z7178 u28 28),(R u36 Z1823 36),(R u36 Z1823 36)⟩,(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,⟨⟨(R u71 Z325 71),Z5036,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1141 7),Z5834,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2012 71),(R Z7379 u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3413⟩,⟨⟨(R u76 Z522 76),(R Z5324 u27 27),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1338 u122 122),Z6805,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u36 Z2253 36),(R Z7623 u108 108),(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z4092⟩,⟨⟨(R u7 Z723 7),(R Z5436 u27 27),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1595,Z6896,Z1595,Z1595⟩,⟨(R u121 Z2550 121),(R Z7799 u108 108),(R u121 Z2550 121),(R u121 Z2550 121)⟩,(R Z4359 u27 27)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4937 u27 27),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5641 u124 124),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1871,(R Z7250 u28 28),Z1871,Z1871⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R u7 Z343 7),Z5204,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1184,(R Z5862 u124 124),Z1184,Z1184⟩,⟨Z2058,Z7437,Z2058,Z2058⟩,Z3473⟩,⟨⟨(R u76 Z589 76),Z5348,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u76 Z1426 76),Z6830,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7672,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z4228⟩,⟨⟨Z778,(R Z5470 u27 27),Z778,Z778⟩,⟨(R u94 Z1634 94),Z6939,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R (R (R u115 Z2660 115) u116 116) u123 123),(R Z7830 u116 116),(R (R (R u115 Z2660 115) u116 116) u123 123),(R (R (R u115 Z2660 115) u116 116) u123 123)⟩,Z4411⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4516,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z823 1),(R Z5507 u27 27),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1704 65),(R Z7020 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2771 u125 125)⟩,⟨⟨Z267,Z4966,Z267,Z267⟩,⟨Z1072,Z5761,Z1072,Z1072⟩,⟨Z1922,(R Z7303 u108 108),Z1922,Z1922⟩,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R u65 Z428 65),Z5270,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1227 84),Z6748,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7516,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3610⟩,⟨⟨Z649,Z5394,Z649,Z649⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z6854 u116 116),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R u107 Z2440 107),(R (R Z7737 u28 28) u108 108),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z4292⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4624,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z887 u20 20),Z5559,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1760 u100 100),(R Z7114 u108 108),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u115 Z2863 115)⟩,⟨⟨(R u7 Z304 7),(R Z5010 u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1108,(R Z5788 u124 124),Z1108,Z1108⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z7343 u28 28),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z3372⟩,⟨⟨Z476,(R Z5308 u124 124),Z476,Z476⟩,⟨Z1282,(R Z6777 u116 116),Z1282,Z1282⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z7590 u28 28),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,Z3866⟩,⟨⟨(R u94 Z692 94),Z5416,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R Z1578 u27 27),(R (R Z6879 u108 108) u116 116),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z7774 u116 116),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,(R Z4328 u27 27)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4687 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u115 Z961 115),Z5611,(R u115 Z961 115),(R u115 Z961 115)⟩,⟨(R u36 Z1827 36),(R Z7184 u108 108),(R u36 Z1827 36),(R u36 Z1827 36)⟩,Z2914⟩,⟨⟨(R u71 Z329 71),Z5041,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1148 7),Z5839,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2019 71),(R Z7388 u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3425⟩,⟨⟨(R u107 (R u76 Z529 76) 107),Z5330,(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨Z1373,Z6811,Z1373,Z1373⟩,⟨Z2295,(R Z7639 u108 108),Z2295,Z2295⟩,(R Z4113 u124 124)⟩,⟨⟨(R u71 Z740 71),(R (R Z5441 u27 27) u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1601,Z6901,Z1601,Z1601⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z7808 u108 108),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,(R Z4368 u27 27)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4946,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5710,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1885,(R Z7261 u108 108),Z1885,Z1885⟩,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u71 Z363 71),(R Z5209 u27 27),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1197,Z6713,Z1197,Z1197⟩,⟨Z2071,(R (R Z7451 u28 28) u116 116),Z2071,Z2071⟩,Z3500⟩,⟨⟨(R (R u76 Z596 76) u108 108),Z5363,(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨Z1447,(R Z6837 u116 116),Z1447,Z1447⟩,⟨Z2403,(R Z7678 u108 108),Z2403,Z2403⟩,(R Z4245 u124 124)⟩,⟨⟨(R Z783 u12 12),(R Z5482 u27 27),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u94 Z1643 94),(R Z6957 u116 116),(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R (R u115 Z2665 115) u123 123),(R (R Z7838 u108 108) u116 116),(R (R u115 Z2665 115) u123 123),(R (R u115 Z2665 115) u123 123)⟩,(R Z4415 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4545 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z849 65),Z5514,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1723 36),(R Z7027 u108 108),(R u36 Z1723 36),(R u36 Z1723 36)⟩,Z2829⟩,⟨⟨Z271,(R Z4977 u124 124),Z271,Z271⟩,⟨Z1076,Z5768,Z1076,Z1076⟩,⟨Z1928,(R Z7316 u108 108),Z1928,Z1928⟩,Z3317⟩,⟨⟨Z440,Z5276,Z440,Z440⟩,⟨(R u57 Z1242 57),Z6756,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2128 121),(R Z7548 u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3647⟩,⟨⟨Z653,Z5399,Z653,Z653⟩,⟨(R u126 (R u94 Z1541 94) 126),Z6863,(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,⟨Z2451,(R (R Z7752 u28 28) u116 116),Z2451,Z2451⟩,Z4304⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4643 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z903 84),Z5568,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1764 u100 100),(R Z7148 u108 108),(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u115 Z2868 115)⟩,⟨⟨(R u7 Z310 7),Z5018,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u94 Z1116 94),(R Z5821 u124 124),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u7 Z1990 7),(R Z7355 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3378⟩,⟨⟨(R u76 Z481 76),(R Z5313 u27 27),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z6789 u108 108),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 Z2228 107),(R Z7594 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3958⟩,⟨⟨(R u7 Z707 7),(R Z5423 u27 27),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1584,Z6886,Z1584,Z1584⟩,⟨(R u57 Z2512 57),(R Z7783 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R Z4342 u27 27)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4712,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1001 84),Z5616,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u36 Z1831 36),(R Z7211 u108 108),(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R (R Z2928 u118 118) u128 128)⟩,⟨⟨(R u71 Z333 71),Z5046,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1165 71),(R Z5848 u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2030,Z7404,Z2030,Z2030⟩,Z3443⟩,⟨⟨(R u76 Z574 76),Z5336,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1389 u123 123),Z6818,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z7652,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z4120⟩,⟨⟨(R u71 Z748 71),(R Z5458 u27 27),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1605,Z6920,Z1605,Z1605⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z7814 u108 108),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z4382⟩⟩,⟨⟨⟨Z194,Z4951,Z194,Z194⟩,⟨Z1032,Z5725,Z1032,Z1032⟩,⟨Z1897,Z7273,Z1897,Z1897⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 Z369 71),(R Z5216 u27 27),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1207 u20 20),Z6720,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2078 u100 100),(R Z7464 u108 108),(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3517⟩,⟨⟨Z603,Z5370,Z603,Z603⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z6841 u28 28),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2415,(R (R Z7693 u28 28) u108 108),Z2415,Z2415⟩,Z4252⟩,⟨⟨(R u76 Z790 76),(R Z5488 u27 27),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1657 u128 128),Z6975,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u36 Z2683 36),(R Z7850 u108 108),(R u36 Z2683 36),(R u36 Z2683 36)⟩,Z4428⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4447,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u76 Z801 76),(R Z5496 u27 27),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u65 Z1689 65),(R Z6988 u108 108),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4958 u27 27),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1053,Z5739,Z1053,Z1053⟩,⟨Z1903,(R Z7283 u108 108),Z1903,Z1903⟩,Z3231⟩,⟨⟨(R u1 Z392 1),(R Z5233 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1217,(R Z6729 u116 116),Z1217,Z1217⟩,⟨(R u57 Z2089 57),(R Z7475 u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3545⟩,⟨⟨Z626,Z5378,Z626,Z626⟩,⟨(R u94 Z1479 94),(R (R Z6846 u28 28) u116 116),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u107 Z2432 107),(R Z7714 u108 108),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z4262⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4562,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z864,Z5539,Z864,Z864⟩,⟨Z1744,Z7059,Z1744,Z1744⟩,Z2855⟩,⟨⟨Z291,Z4985,Z291,Z291⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5775,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z7332,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,Z3325⟩,⟨⟨Z460,(R Z5290 u124 124),Z460,Z460⟩,⟨(R u121 Z1270 121),(R Z6762 u116 116),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z7568 u28 28),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3753⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5405,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u94 Z1547 94),Z6868,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R Z7763 u28 28) u108 108),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z4311⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4651,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z938 u20 20) u27 27),(R Z5582 u124 124),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨(R u36 Z1820 36),(R Z7167 u108 108),(R u36 Z1820 36),(R u36 Z1820 36)⟩,Z2885⟩,⟨⟨(R u71 Z321 71),Z5033,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1135 7),Z5827,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1997 7),Z7369,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3388⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R Z5320 u27 27),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R u94 Z1325 94),Z6800,(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),(R Z7616 u116 116),(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,Z4072⟩,⟨⟨(R u7 Z719 7),(R Z5430 u27 27),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1591,(R Z6891 u28 28),Z1591,Z1591⟩,⟨(R u121 (R u115 Z2544 115) 121),(R (R Z7792 u108 108) u116 116),(R u121 (R u115 Z2544 115) 121),(R u121 (R u115 Z2544 115) 121)⟩,(R Z4354 u27 27)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4922 u27 27),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1010 84),(R Z5636 u124 124),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u36 Z1836 36),(R Z7234 u108 108),(R u36 Z1836 36),(R u36 Z1836 36)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z339 7),(R Z5056 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1174 71),Z5859,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2044,Z7427,Z2044,Z2044⟩,Z3470⟩,⟨⟨(R u76 Z583 76),Z5344,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u84 Z1422 84),(R Z6825 u108 108),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2336,(R Z7663 u108 108),Z2336,Z2336⟩,Z4204⟩,⟨⟨Z768,(R Z5466 u27 27),Z768,Z768⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z6928 u108 108),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u115 Z2652 115),(R Z7827 u108 108),(R u115 Z2652 115),(R u115 Z2652 115)⟩,Z4400⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4464 u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z808,(R (R Z5504 u27 27) u124 124),Z808,Z808⟩,⟨(R u65 Z1698 65),Z7001,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨Z247,(R Z4963 u27 27),Z247,Z247⟩,⟨Z1064,(R Z5748 u124 124),Z1064,Z1064⟩,⟨Z1919,(R Z7297 u28 28),Z1919,Z1919⟩,(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,⟨⟨(R u65 Z421 65),Z5264,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1224,(R Z6744 u108 108),Z1224,Z1224⟩,⟨(R u121 Z2115 121),(R Z7502 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3550⟩,⟨⟨Z644,Z5390,Z644,Z644⟩,⟨Z1490,Z6850,Z1490,Z1490⟩,⟨Z2437,(R (R Z7728 u108 108) u116 116),Z2437,Z2437⟩,Z4284⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4583 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z881,Z5548,Z881,Z881⟩,⟨Z1757,(R Z7091 u108 108),Z1757,Z1757⟩,Z2859⟩,⟨⟨Z297,Z5002,Z297,Z297⟩,⟨Z1103,(R Z5784 u124 124),Z1103,Z1103⟩,⟨Z1963,(R Z7339 u108 108),Z1963,Z1963⟩,Z3353⟩,⟨⟨(R u76 Z469 76),Z5297,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u121 Z1277 121),(R Z6769 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2171,(R Z7584 u108 108),Z2171,Z2171⟩,Z3823⟩,⟨⟨(R u94 Z681 94),(R Z5413 u124 124),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1557,(R Z6874 u108 108),Z1557,Z1557⟩,⟨Z2489,Z7770,Z2489,Z2489⟩,(R Z4316 u27 27)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4680,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z948 84),(R Z5606 u124 124),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u36 Z1824 36),Z7179,(R u36 Z1824 36),(R u36 Z1824 36)⟩,(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨⟨(R u71 Z326 71),Z5038,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1143 7),(R Z5835 u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2013 71),(R Z7381 u116 116),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3415⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R (R Z5325 u27 27) u124 124),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨Z1368,Z6807,Z1368,Z1368⟩,⟨Z2254,(R Z7627 u108 108),Z2254,Z2254⟩,Z4100⟩,⟨⟨(R u7 Z725 7),(R Z5437 u27 27),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1597,(R Z6897 u108 108),Z1597,Z1597⟩,⟨(R u121 Z2551 121),(R Z7801 u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,(R Z4360 u27 27)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4941,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5648 u124 124),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1873,(R Z7251 u28 28),Z1873,Z1873⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z344 7),Z5205,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1186,(R Z5869 u124 124),Z1186,Z1186⟩,⟨Z2059,(R Z7440 u108 108),Z2059,Z2059⟩,Z3489⟩,⟨⟨(R u76 Z593 76),Z5349,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z6832,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7674 u108 108),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z4232⟩,⟨⟨(R Z779 u12 12),(R (R Z5471 u27 27) u124 124),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u94 Z1635 94),(R Z6942 u108 108),(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R (R (R u115 Z2661 115) u116 116) u123 123),(R Z7832 u116 116),(R (R (R u115 Z2661 115) u116 116) u123 123),(R (R (R u115 Z2661 115) u116 116) u123 123)⟩,Z4412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4524,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z843 65),(R (R Z5508 u27 27) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1706,Z7022,Z1706,Z1706⟩,Z2825⟩,⟨⟨Z268,Z4971,Z268,Z268⟩,⟨Z1073,Z5765,Z1073,Z1073⟩,⟨Z1923,(R Z7310 u28 28),Z1923,Z1923⟩,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨(R u65 Z430 65),Z5271,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1228,Z6752,Z1228,Z1228⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7518 u108 108),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3613⟩,⟨⟨Z650,(R Z5395 u124 124),Z650,Z650⟩,⟨(R u126 (R u94 Z1535 94) 126),Z6856,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2443,(R Z7743 u28 28),Z2443,Z2443⟩,Z4298⟩⟩,⟨⟨⟨Z35,Z4628,Z35,Z35⟩,⟨(R u84 Z892 84),Z5563,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1761 u100 100),(R Z7124 u108 108),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u115 Z2864 115)⟩,⟨⟨(R u7 Z305 7),Z5011,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u94 Z1110 94),Z5817,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z7349 u108 108),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z3373⟩,⟨⟨(R u76 Z477 76),Z5309,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1288,Z6782,Z1288,Z1288⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z7591 u28 28),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3868⟩,⟨⟨(R u94 Z695 94),(R Z5417 u124 124),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R Z1579 u27 27),(R Z6880 u108 108),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R (R Z2505 u108 108) u128 128),Z7777,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,(R Z4332 u27 27)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4688 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z997 84),Z5613,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u36 Z1828 36),Z7185,(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R (R (R Z2925 u116 116) u118 118) u128 128)⟩,⟨⟨(R u71 Z330 71),Z5043,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1158 71),Z5840,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2021 71),(R Z7392 u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3427⟩,⟨⟨(R u107 Z535 107),Z5332,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1375,(R Z6814 u108 108),Z1375,Z1375⟩,⟨Z2310,(R Z7646 u28 28),Z2310,Z2310⟩,(R Z4114 u124 124)⟩,⟨⟨(R u71 Z742 71),(R Z5442 u27 27),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1602,(R Z6907 u28 28),Z1602,Z1602⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7810 u116 116),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z4370⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4948,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1023,Z5711,Z1023,Z1023⟩,⟨Z1888,Z7262,Z1888,Z1888⟩,(R u57 Z3019 57)⟩,⟨⟨(R u71 Z364 71),(R Z5212 u27 27),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1202,Z6714,Z1202,Z1202⟩,⟨Z2072,Z7454,Z2072,Z2072⟩,Z3501⟩,⟨⟨(R (R u76 Z597 76) u108 108),Z5366,(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨Z1461,Z6838,Z1461,Z1461⟩,⟨Z2404,(R Z7682 u108 108),Z2404,Z2404⟩,(R Z4247 u124 124)⟩,⟨⟨(R Z784 u12 12),(R Z5485 u27 27),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u94 Z1644 94),(R Z6961 u28 28),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2677,(R (R Z7844 u108 108) u116 116),Z2677,Z2677⟩,(R Z4416 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4547 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z851 65),Z5515,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1724 36),(R Z7031 u108 108),(R u36 Z1724 36),(R u36 Z1724 36)⟩,(R Z2850 u51 51)⟩,⟨⟨Z272,Z4978,Z272,Z272⟩,⟨Z1077,Z5770,Z1077,Z1077⟩,⟨Z1931,(R Z7322 u28 28),Z1931,Z1931⟩,Z3319⟩,⟨⟨Z447,Z5285,Z447,Z447⟩,⟨(R u57 Z1253 57),Z6757,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2136,(R Z7553 u108 108),Z2136,Z2136⟩,Z3649⟩,⟨⟨Z654,Z5400,Z654,Z654⟩,⟨(R u126 (R u94 Z1542 94) 126),Z6864,(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,⟨Z2454,(R (R Z7755 u28 28) u108 108),Z2454,Z2454⟩,(R Z4305 u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4644 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z904 84),Z5569,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1791 u43 43) u51 51),(R Z7154 u108 108),(R (R Z1791 u43 43) u51 51),(R (R Z1791 u43 43) u51 51)⟩,(R u115 Z2869 115)⟩,⟨⟨(R u7 Z317 7),(R Z5019 u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u94 Z1119 94),Z5822,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u7 Z1992 7),(R (R Z7358 u28 28) u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3382⟩,⟨⟨(R u76 Z482 76),(R Z5314 u27 27),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z6791 u116 116),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u107 Z2230 107),(R (R Z7595 u28 28) u116 116),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R Z4063 u27 27)⟩,⟨⟨(R u7 Z710 7),(R Z5424 u27 27),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1585,Z6887,Z1585,Z1585⟩,⟨(R u121 (R u115 Z2535 115) 121),Z7786,(R u121 (R u115 Z2535 115) 121),(R u121 (R u115 Z2535 115) 121)⟩,(R Z4343 u27 27)⟩⟩,⟨⟨⟨Z87,(R Z4716 u124 124),Z87,Z87⟩,⟨(R u84 Z1002 84),Z5625,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u36 Z1832 36),(R Z7217 u28 28),(R u36 Z1832 36),(R u36 Z1832 36)⟩,(R (R (R Z2930 u116 116) u118 118) u128 128)⟩,⟨⟨(R u7 Z335 7),Z5051,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1167 71),(R Z5850 u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2032,(R Z7407 u108 108),Z2032,Z2032⟩,Z3445⟩,⟨⟨(R u76 Z575 76),Z5337,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1390 u123 123),(R Z6819 u28 28),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7654,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,(R Z4194 u27 27)⟩,⟨⟨(R u71 Z749 71),(R Z5461 u27 27),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1606,(R Z6922 u28 28),Z1606,Z1606⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7819 u108 108),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z4384⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4952 u27 27),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1038,(R Z5730 u124 124),Z1038,Z1038⟩,⟨Z1898,(R Z7274 u108 108),Z1898,Z1898⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 Z370 71),(R Z5219 u27 27),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1209 84),(R Z6721 u28 28),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2079 u100 100),Z7469,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3519⟩,⟨⟨Z609,(R Z5371 u124 124),Z609,Z609⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z6842 u28 28),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2417,(R (R Z7695 u28 28) u116 116),Z2417,Z2417⟩,(R Z4255 u27 27)⟩,⟨⟨(R u76 Z791 76),(R Z5490 u27 27),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1659,Z6976,Z1659,Z1659⟩,⟨Z2719,(R (R Z7851 u108 108) u116 116),Z2719,Z2719⟩,Z4429⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4448,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u76 Z802 76),(R (R Z5497 u27 27) u124 124),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u65 Z1692 65),Z6991,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4959 u27 27),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1058,Z5740,Z1058,Z1058⟩,⟨Z1905,(R Z7287 u108 108),Z1905,Z1905⟩,(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨⟨(R u1 Z398 1),Z5237,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1220 84),Z6730,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u57 Z2091 57),(R (R Z7484 u108 108) u116 116),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3546⟩,⟨⟨Z632,Z5379,Z632,Z632⟩,⟨(R u94 Z1481 94),(R Z6847 u28 28),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u107 Z2433 107),(R Z7716 u116 116),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z4263⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4564,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z869,(R Z5540 u124 124),Z869,Z869⟩,⟨Z1746,(R Z7064 u108 108),Z1746,Z1746⟩,(R u115 Z2856 115)⟩,⟨⟨Z294,Z4988,Z294,Z294⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5776,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1951,(R Z7333 u28 28),Z1951,Z1951⟩,Z3326⟩,⟨⟨(R Z461 u12 12),Z5291,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 Z1271 121),Z6766,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z7571,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3754⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5406 u124 124),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1553,Z6869,Z1553,Z1553⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z7764 u28 28) u108 108) u116 116),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,Z4312⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4652,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z940 u20 20) u51 51),(R Z5584 u124 124),(R (R Z940 u20 20) u51 51),(R (R Z940 u20 20) u51 51)⟩,⟨(R u36 Z1821 36),(R (R Z7168 u108 108) u116 116),(R u36 Z1821 36),(R u36 Z1821 36)⟩,Z2888⟩,⟨⟨(R u71 Z322 71),(R Z5034 u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1137 7),Z5832,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2007 71),Z7370,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3390⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z5321 u27 27),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R u94 Z1326 94),(R Z6802 u108 108),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),Z7617,(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,Z4082⟩,⟨⟨(R u7 Z720 7),(R Z5433 u27 27),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1592,Z6892,Z1592,Z1592⟩,⟨(R u121 (R u115 Z2547 115) 121),(R Z7793 u108 108),(R u121 (R u115 Z2547 115) 121),(R u121 (R u115 Z2547 115) 121)⟩,(R Z4356 u27 27)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4935 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1013 84),Z5637,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u36 Z1837 36),(R Z7238 u28 28),(R u36 Z1837 36),(R u36 Z1837 36)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z340 7),(R Z5193 u27 27),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1175 71),(R Z5860 u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2046,(R Z7430 u108 108),Z2046,Z2046⟩,Z3471⟩,⟨⟨(R u76 Z584 76),Z5345,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u76 Z1423 76),Z6826,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7669 u108 108),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z4224⟩,⟨⟨Z773,(R Z5467 u27 27),Z773,Z773⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z6936 u28 28),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u115 Z2655 115),(R (R Z7828 u108 108) u116 116),(R u115 Z2655 115),(R u115 Z2655 115)⟩,Z4408⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4467,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z814 1),(R Z5505 u27 27),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1701 65),(R Z7005 u108 108),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨Z261,(R (R Z4964 u27 27) u124 124),Z261,Z261⟩,⟨Z1067,(R Z5750 u124 124),Z1067,Z1067⟩,⟨Z1920,Z7298,Z1920,Z1920⟩,Z3257⟩,⟨⟨(R u65 Z422 65),(R Z5266 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1225 84),Z6745,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2117 121),Z7503,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3606⟩,⟨⟨Z646,Z5391,Z646,Z646⟩,⟨(R Z1499 u125 125),Z6851,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u107 Z2438 107),(R Z7729 u108 108),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z4286⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4584 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z882,(R Z5549 u124 124),Z882,Z882⟩,⟨Z1758,(R Z7097 u28 28),Z1758,Z1758⟩,Z2860⟩,⟨⟨Z298,Z5006,Z298,Z298⟩,⟨(R u94 Z1104 94),Z5785,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z7341 u116 116),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z3355⟩,⟨⟨(R u76 Z470 76),Z5299,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 Z1279 121),Z6772,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),(R Z7588 u28 28),(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,Z3824⟩,⟨⟨(R u94 Z684 94),Z5414,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1562,(R Z6876 u116 116),Z1562,Z1562⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),Z7771,(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩,(R Z4319 u27 27)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4684,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u115 (R u84 Z950 84) 115),Z5609,(R u115 (R u84 Z950 84) 115),(R u115 (R u84 Z950 84) 115)⟩,⟨(R u36 Z1825 36),Z7181,(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨(R u71 Z327 71),Z5039,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1145 7),Z5836,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2016 71),Z7383,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3422⟩,⟨⟨(R u76 Z525 76),(R Z5326 u27 27),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1369,(R Z6808 u28 28),Z1369,Z1369⟩,⟨(R u36 Z2256 36),(R (R Z7628 u108 108) u116 116),(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z4108⟩,⟨⟨(R u71 Z733 71),(R Z5439 u27 27),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1598,(R Z6899 u116 116),Z1598,Z1598⟩,⟨Z2576,Z7802,Z2576,Z2576⟩,(R (R Z4364 u27 27) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4944,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5650 u124 124),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1876,(R (R Z7253 u28 28) u108 108),Z1876,Z1876⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z361 71),(R Z5206 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1191,(R Z5871 u124 124),Z1191,Z1191⟩,⟨Z2064,(R Z7446 u28 28),Z2064,Z2064⟩,Z3491⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R Z5350 u124 124),(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z6833,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R Z2347 u125 125),(R Z7676 u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z4239⟩,⟨⟨(R Z780 u12 12),(R Z5472 u27 27),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1638,Z6953,Z1638,Z1638⟩,⟨(R (R (R u115 Z2663 115) u116 116) u123 123),(R Z7833 u108 108),(R (R (R u115 Z2663 115) u116 116) u123 123),(R (R (R u115 Z2663 115) u116 116) u123 123)⟩,(R Z4413 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4542,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z845 65),Z5511,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1712,(R Z7023 u108 108),Z1712,Z1712⟩,Z2827⟩,⟨⟨Z269,Z4973,Z269,Z269⟩,⟨Z1074,(R Z5766 u124 124),Z1074,Z1074⟩,⟨Z1924,Z7313,Z1924,Z1924⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u65 Z431 65),Z5273,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1232,Z6753,Z1232,Z1232⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7531,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3644⟩,⟨⟨Z651,Z5396,Z651,Z651⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z6859 u108 108),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R u107 Z2444 107),(R (R Z7744 u28 28) u108 108),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z4300⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4638,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z894 84),(R Z5564 u124 124),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1762 u100 100),(R (R Z7133 u28 28) u108 108),(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2865⟩,⟨⟨(R u7 Z308 7),Z5014,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u94 Z1113 94),Z5819,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u7 Z1981 7),Z7352,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3375⟩,⟨⟨(R u76 Z479 76),(R Z5310 u124 124),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1296,(R Z6783 u28 28),Z1296,Z1296⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),(R Z7592 u28 28),(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,(R Z3914 u27 27)⟩,⟨⟨(R Z700 u110 110),(R Z5418 u27 27),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1580,(R Z6883 u116 116),Z1580,Z1580⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),(R Z7778 u108 108),(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩,(R Z4339 u27 27)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4691,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z998 84),Z5614,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u36 Z1829 36),Z7195,(R u36 Z1829 36),(R u36 Z1829 36)⟩,(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,⟨⟨(R u71 Z331 71),Z5044,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1161 71),(R Z5841 u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2022 71),(R (R Z7393 u108 108) u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3428⟩,⟨⟨(R u107 Z538 107),Z5333,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1379,Z6815,Z1379,Z1379⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R Z7648 u28 28) u108 108),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,(R Z4115 u124 124)⟩,⟨⟨(R u71 Z745 71),(R Z5454 u27 27),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1603,Z6910,Z1603,Z1603⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z7812 u108 108),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,Z4371⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z4949,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1024,(R Z5715 u124 124),Z1024,Z1024⟩,⟨Z1893,Z7265,Z1893,Z1893⟩,Z3079⟩,⟨⟨(R u71 Z367 71),(R Z5214 u27 27),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1203 u20 20),Z6716,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2076,(R Z7457 u108 108),Z2076,Z2076⟩,Z3503⟩,⟨⟨(R (R u76 Z598 76) u108 108),Z5367,(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z6839 u28 28),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2405,(R (R Z7683 u108 108) u116 116),Z2405,Z2405⟩,(R Z4248 u124 124)⟩,⟨⟨(R u76 Z785 76),(R (R Z5486 u27 27) u124 124),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u94 Z1646 94),Z6964,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R u36 Z2678 36),(R Z7845 u108 108),(R u36 Z2678 36),(R u36 Z2678 36)⟩,Z4419⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4548 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z853 65),Z5518,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1726 36),(R (R Z7032 u108 108) u116 116),(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R u115 Z2852 115)⟩,⟨⟨Z286,Z4981,Z286,Z286⟩,⟨Z1079,Z5771,Z1079,Z1079⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z7325,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,Z3321⟩,⟨⟨Z450,Z5286,Z450,Z450⟩,⟨(R u57 Z1254 57),Z6758,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2140,(R Z7557 u108 108),Z2140,Z2140⟩,Z3663⟩,⟨⟨Z657,(R Z5401 u124 124),Z657,Z657⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z6865 u108 108),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2461,(R (R Z7757 u28 28) u116 116),Z2461,Z2461⟩,(R Z4306 u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4646,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z905 84),(R Z5570 u124 124),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u115 (R u107 Z1805 107) 115),(R Z7156 u116 116),(R u115 (R u107 Z1805 107) 115),(R u115 (R u107 Z1805 107) 115)⟩,Z2875⟩,⟨⟨(R u71 Z318 71),Z5020,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1125 u118 118),Z5824,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1993 7),(R (R Z7360 u28 28) u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3384⟩,⟨⟨Z486,(R Z5316 u27 27),Z486,Z486⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6794,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 Z2233 107),(R Z7596 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R Z4064 u27 27)⟩,⟨⟨(R u7 Z713 7),(R Z5425 u27 27),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1586,Z6888,Z1586,Z1586⟩,⟨(R u121 Z2538 121),(R Z7787 u108 108),(R u121 Z2538 121),(R u121 Z2538 121)⟩,(R Z4344 u27 27)⟩⟩,⟨⟨⟨Z88,Z4719,Z88,Z88⟩,⟨(R u84 Z1004 84),Z5626,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u36 Z1833 36),Z7220,(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z336 7),(R Z5052 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1169 71),(R Z5852 u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2033,(R Z7413 u28 28),Z2033,Z2033⟩,Z3446⟩,⟨⟨(R u76 Z577 76),(R Z5338 u124 124),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1391 u123 123),Z6820,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R (R Z2321 u61 61) u173 173),Z7655,(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,(R Z4195 u27 27)⟩,⟨⟨(R u71 Z751 71),(R (R Z5462 u27 27) u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1614,Z6923,Z1614,Z1614⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7821 u116 116),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z4391⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4953 u27 27),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1044,Z5732,Z1044,Z1044⟩,⟨Z1899,Z7275,Z1899,Z1899⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z386,(R (R Z5220 u27 27) u124 124),Z386,Z386⟩,⟨Z1212,Z6724,Z1212,Z1212⟩,⟨(R Z2081 u100 100),(R Z7470 u108 108),(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3521⟩,⟨⟨Z618,Z5372,Z618,Z618⟩,⟨(R u94 Z1474 94),(R Z6843 u28 28),(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨(R Z2423 u43 43),Z7698,(R Z2423 u43 43),(R Z2423 u43 43)⟩,(R Z4256 u27 27)⟩,⟨⟨(R u76 Z795 76),(R Z5491 u27 27),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u1 Z1663 1),(R Z6978 u108 108),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2735,Z4431⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25962 ok25962)
