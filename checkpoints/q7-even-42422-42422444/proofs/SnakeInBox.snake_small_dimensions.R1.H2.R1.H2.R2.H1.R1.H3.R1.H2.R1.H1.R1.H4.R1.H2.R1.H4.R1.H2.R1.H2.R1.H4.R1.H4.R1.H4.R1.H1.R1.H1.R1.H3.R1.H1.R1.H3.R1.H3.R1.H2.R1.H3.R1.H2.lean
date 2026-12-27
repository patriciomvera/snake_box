import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s17249 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 6493929530858903093260) (lf 155653) (lf 155653)) (lf 10847144912193109417990) (lf 1062962225558880396) (lf 3391851)) (node (node (lf 42334217805837) (lf 7305703369191469744150) (lf 42334217805837) (lf 42334217805837)) (lf 12819226791) (lf 122610245066955) (lf 15302295576)) (node (node (lf 7748434236364146507923) (lf 936849888971980842) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 172627486793770) (lf 1071986469458690250) (lf 125357211254848)) (node (lf 4228112407) (lf 125907840344261) (lf 3195139) (lf 7674512142180183867400))) (node (node (node (lf 1204363) (lf 7674638245168773726220) (lf 1204363) (lf 1204363)) (lf 1515657) (lf 14966972619) (lf 94567060045848)) (node (node (lf 7527046286980775231620) (lf 6272613645666841002010) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 106114751766673) (lf 193520556703776) (lf 16644866072)) (node (node (lf 30238650343447) (lf 936856486981271620) (lf 30238650343447) (lf 30238650343447)) (lf 11732412989545260630046) (lf 1957999) (lf 1117024662674341964)) (node (lf 35736342732825) (lf 13490512067) (lf 3260687) (lf 6051252706886319079432))) (node (node (node (lf 9463472261) (lf 7231844334202947633172) (lf 9463472261) (lf 9463472261)) (lf 8633913990596238000266) (lf 8855378520966094717072) (lf 1080963975187660854)) (node (node (lf 7600842271574581133446) (lf 8781442900588476366880) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 6863008549520194945170) (lf 15369543845) (lf 1116998272247398444)) (node (lf 120407194837147) (lf 175926222913568) (lf 16175194349) (lf 87970057289736)) (node (lf 11208532131) (lf 1646729) (lf 3162407) (lf 7453232278088559411208))) (node (node (node (lf 1237127) (lf 8191291198819703324692) (lf 1237127) (lf 1237127)) (lf 1062946280693907596) (lf 14295802005) (lf 131955623518320)) (node (node (lf 10805715081) (lf 7674728330355460833316) (lf 10805715081) (lf 10805715081)) (lf 855785096552530086) (lf 16712081637) (lf 125358956773466)) (node (lf 1279039888305635348) (lf 13356277955) (lf 2105581) (lf 5534653800828964536328)) (node (lf 99517413499043) (lf 8634058124478226456714) (lf 3506497) (lf 999900281473581064)))) (node (node (node (node (lf 548875) (lf 828747003226963980) (lf 548875) (lf 548875)) (lf 8486322024707295297670) (lf 6376005711) (lf 3408241)) (node (node (lf 95117487743109) (lf 936849887629803542) (lf 95117487743109) (lf 95117487743109)) (lf 1450033) (lf 122060489179290) (lf 136351924568088)) (node (node (lf 99516339626131) (lf 7674737340853250474026) (lf 99516339626131) (lf 99516339626131)) (lf 105015911276699) (lf 1071985919098699946) (lf 1117004871196311624)) (node (lf 10805829783) (lf 125907840311429) (lf 3318163) (lf 6124994647185017716744))) (node (node (node (lf 1597587) (lf 936849886958714892) (lf 1597587) (lf 1597587)) (lf 90067113590792198824411146) (lf 8781650092566125297862) (lf 126452897726488)) (node (node (lf 1302673) (lf 7305658335394219212826) (lf 1302673) (lf 1302673)) (lf 16174817457) (lf 15369789603) (lf 1026926278626246684)) (node (node (lf 12282159251) (lf 1071965575314260038) (lf 12282159251) (lf 12282159251)) (lf 12953575583) (lf 16175194319) (lf 128658163007594)) (node (lf 87046200935750735069642768) (lf 15503777987) (lf 3211543) (lf 7231844327605877866504))) (node (node (node (lf 10000375941) (lf 7674593213570546450452) (lf 10000375941) (lf 10000375941)) (lf 26941055131661) (lf 1745107) (lf 1053944576715079738)) (node (node (lf 3288473613) (lf 7674728328156437577760) (lf 3288473613) (lf 3288473613)) (lf 101167217918116) (lf 61029808136231) (lf 125355869077548)) (node (lf 120409073901723) (lf 141300197744801) (lf 16175177937) (lf 87970325725196)) (node (lf 11476983971) (lf 99740291179273090748661770) (lf 3195179) (lf 7305676339897124077576))) (node (node (node (lf 9739988966106397196292) (lf 828750302432985110) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 3288719399) (lf 1728663) (lf 131950455947360)) (node (node (lf 14027202705) (lf 891813892429758502) (lf 14027202705) (lf 14027202705)) (lf 855784546461073558) (lf 2040049) (lf 16644866228)) (node (lf 88521223348365) (lf 13624729795) (lf 16040845503) (lf 6272523563778688778248)) (node (lf 11611185285) (lf 44535388921925) (lf 3162439) (lf 7674701293364533772296)))) (node (node (node (node (lf 1106053) (lf 7231844329804901122060) (lf 1106053) (lf 1106053)) (lf 1515687) (lf 7449731147) (lf 3187075)) (node (node (lf 95118293049477) (lf 7674728322658879438870) (lf 95118293049477) (lf 95118293049477)) (lf 11216124835161333678096) (lf 14967070927) (lf 1080976068271767576)) (node (node (lf 117108525670533) (lf 1071957878195994672) (lf 117108525670533) (lf 117108525670533)) (lf 104466155454618) (lf 15906726061) (lf 136354744303688)) (node (lf 12819095707) (lf 8412634141899923931268) (lf 3211529) (lf 7231799291609604079624))) (node (node (node (lf 872488965) (lf 828744804740546580) (lf 872488965) (lf 872488965)) (lf 102815948431523) (lf 53331750395977) (lf 136349911965724)) (node (node (lf 1433739) (lf 936849887898239002) (lf 1433739) (lf 1433739)) (lf 12550840499) (lf 15772442819) (lf 1117012564825030684)) (node (node (lf 13745439023113) (lf 7674728344649111994430) (lf 13745439023113) (lf 13745439023113)) (lf 12819325087) (lf 16040943791) (lf 136354072363098)) (node (lf 88521290514576) (lf 44535120453701) (lf 3162395) (lf 6272631650169745866760))) (node (node (node (lf 13221666949) (lf 891813891221798932) (lf 13221666949) (lf 13221666949)) (lf 97318390292621) (lf 1794259) (lf 116561655423048)) (node (node (lf 5435957257) (lf 7305658340891777351716) (lf 5435957257) (lf 5435957257)) (lf 101167217803412) (lf 16040911047) (lf 1117024660526858284)) (node (lf 8043618172539944263818) (lf 869299194036617376) (lf 141303419117745) (lf 12349341728)) (node (lf 15235113123) (lf 129206375243971) (lf 3244337) (lf 7305703361494888349704))) (node (node (node (lf 221195) (lf 6493992586751244533782) (lf 221195) (lf 221195)) (lf 4228243495) (lf 122059885166742) (lf 136355146457194)) (node (node (lf 10134659219) (lf 7305793449980110340134) (lf 10134659219) (lf 10134659219)) (lf 12953526455) (lf 1925227) (lf 1117004869988352054)) (node (lf 86321998758028) (lf 15235375299) (lf 140753462083774) (lf 7231754255613330292744)) (node (lf 15369281669) (lf 114912724082829) (lf 3195211) (lf 8781532959386884407304)))) (node (node (node (node (lf 1597573) (lf 7305658327697637818380) (lf 1597573) (lf 1597573)) (lf 1351817) (lf 14027448519) (lf 9059893259)) (node (node (lf 6346382602072256233604) (lf 8191246163922941165590) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 132504104607919) (lf 1826975) (lf 136354072313880)) (node (node (lf 954848892909928580) (lf 7674737344151785357360) (lf 954848892909928580) (lf 954848892909928580)) (lf 1564735) (lf 15906676941) (lf 1117012568046256204)) (node (lf 14966841503) (lf 56630151028807) (lf 3195149) (lf 8781325793804024987656))) (node (node (node (lf 1409392645) (lf 8191029990041315360788) (lf 1409392645) (lf 1409392645)) (lf 129205167022243) (lf 53331750363153) (lf 136350985707564)) (node (node (lf 1695879) (lf 7674737332057157451802) (lf 1695879) (lf 1695879)) (lf 12282388643) (lf 15369789637) (lf 1117021360918183964)) (node (node (lf 85231410240267290920763402) (lf 8191246189211708604484) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 1581121) (lf 1974385) (lf 136355146186848)) (node (lf 105563922071696) (lf 1646791) (lf 3375389) (lf 7674584199774221926408))) (node (node (node (lf 188423) (lf 7305793440084505690132) (lf 188423) (lf 188423)) (lf 130304007577741) (lf 14698569875) (lf 1080976069815566412)) (node (node (lf 9731940489) (lf 7305703376888051138596) (lf 9731940489) (lf 9731940489)) (lf 101717107957911) (lf 1892581) (lf 136353133527116)) (node (lf 18143888236565) (lf 1153027619828400288) (lf 1728691) (lf 130853695766576)) (node (lf 1315075282931302404) (lf 129207314800843) (lf 3506491) (lf 882806691161735176))) (node (node (node (lf 1269899) (lf 7305658333195195957270) (lf 1269899) (lf 1269899)) (lf 16040468655) (lf 16644735176) (lf 864776894657298456)) (node (node (lf 10403111059) (lf 7674755353052736733222) (lf 10403111059) (lf 10403111059)) (lf 16711688377) (lf 199018785882154) (lf 136354744188986)) (node (lf 6375612447) (lf 117111747289283) (lf 2105537) (lf 5534689829625983565832)) (node (lf 125906229436549) (lf 130305886822541) (lf 3318163) (lf 8781587002582412951560))))) (node (node (node (node (node (lf 286725) (lf 7305586270103599759372) (lf 286725) (lf 286725)) (lf 15503515811) (lf 1062963875027648652) (lf 3457387)) (node (node (lf 80999653353768227677749252) (lf 7674638250666331865110) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 16040452263) (lf 122610245001371) (lf 16644472856)) (node (node (lf 1220629) (lf 7305793452179133595690) (lf 1220629) (lf 1220629)) (lf 172627486793754) (lf 1071986469458690218) (lf 136352327532608)) (node (lf 6375596055) (lf 117111478853765) (lf 3227907) (lf 5682272789415183171592))) (node (node (node (lf 1335435) (lf 882806691430170636) (lf 1335435) (lf 1335435)) (lf 828759099600830600) (lf 16040714443) (lf 112159246352408)) (node (node (lf 81605370723245044590002182) (lf 828750302701420570) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 132504104607917) (lf 15504023779) (lf 136355146186776)) (node (node (lf 84022336846697872777953286) (lf 1071964475802632260) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12953575611) (lf 62129856929895) (lf 15302557792)) (node (lf 53328528777241) (lf 13893181639) (lf 3293455) (lf 6125039683181291503624))) (node (node (node (lf 10000343173) (lf 7305631310497920057364) (lf 10000343173) (lf 10000343173)) (lf 8633913991695749628042) (lf 1080978823360118928) (lf 136351656796214)) (node (node (lf 1187857) (lf 891813892027105312) (lf 1187857) (lf 1187857)) (lf 101716973740181) (lf 130307497435301) (lf 1117004869317263404)) (node (lf 102814874558611) (lf 106115691389089) (lf 17248952559) (lf 108860778528776)) (node (lf 11476967587) (lf 1663051) (lf 3227943) (lf 7674593206973476683784))) (node (node (node (lf 1368199) (lf 8781587009179482718228) (lf 1368199) (lf 1368199)) (lf 1062944631225090188) (lf 117112082825364) (lf 16644735111)) (node (node (lf 11879456905) (lf 7674737337554715590692) (lf 11879456905) (lf 11879456905)) (lf 855785096552530070) (lf 1974501) (lf 136354073051226)) (node (lf 88521223397525) (lf 13624713411) (lf 2097388) (lf 5903588682303826657288)) (node (lf 125905692565667) (lf 8634058123378647646346) (lf 3522881) (lf 1071957875511640072)))) (node (node (node (node (lf 286739) (lf 7305604284502109274124) (lf 286739) (lf 286739)) (lf 11879637157) (lf 7449747535) (lf 3482023)) (node (node (lf 95118293082253) (lf 7305766419586253045782) (lf 95118293082253) (lf 95118293082253)) (lf 62126769446957) (lf 120410617757850) (lf 125357210992664)) (node (node (lf 117108525670547) (lf 882806693846089776) (lf 117108525670547) (lf 117108525670547)) (lf 105015911211163) (lf 16175177963) (lf 125358554284104)) (node (lf 12819112095) (lf 125908377182341) (lf 3514795) (lf 6272568599774962565128))) (node (node (node (lf 1597603) (lf 7674701295563557027852) (lf 1597603) (lf 1597603)) (lf 90068884478223274941366282) (lf 1712209) (lf 131950455947288)) (node (node (lf 1433745) (lf 7674593216869081333786) (lf 1433745) (lf 1433745)) (lf 132504104607889) (lf 15772475619) (lf 1116998271173656604)) (node (node (lf 12282224791) (lf 936859785516154954) (lf 12282224791) (lf 12282224791)) (lf 105015911309471) (lf 16175194287) (lf 131956697890928)) (node (lf 106113677910173) (lf 15503843527) (lf 3227927) (lf 7305631303900850290696))) (node (node (node (lf 11074117765) (lf 828759098391920660) (lf 11074117765) (lf 11074117765)) (lf 24741897609229) (lf 14698586323) (lf 1080966174479351866)) (node (node (lf 5435957261) (lf 8781532972581023940640) (lf 5435957261) (lf 5435957261)) (lf 101167217918100) (lf 16040911075) (lf 136350985355308)) (node (lf 120409073868947) (lf 106115288670369) (lf 132507057660081) (lf 114358605185036)) (node (lf 12013854883) (lf 113813212455107) (lf 3244331) (lf 7674611221371986198536))) (node (node (node (lf 9740205138888510980100) (lf 7305631311597431685142) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 4228259887) (lf 1827015) (lf 16644104288)) (node (node (lf 1543675923) (lf 909828290939273254) (lf 1543675923) (lf 1543675923)) (lf 106115288719541) (lf 1974473) (lf 136354878357606)) (node (lf 720662262378037388) (lf 14161600707) (lf 17181819102) (lf 6493884492663606050824)) (node (lf 15369347237) (lf 44535388921869) (lf 3227975) (lf 7453367386077380771848)))) (node (node (node (node (lf 1138821) (lf 7305631306099873546252) (lf 1138821) (lf 1138821)) (lf 1450149) (lf 6375989319) (lf 3219847)) (node (node (lf 112710479093893) (lf 8781532967083465801750) (lf 112710479093893) (lf 112710479093893)) (lf 11879702701) (lf 1827035) (lf 136353132675096)) (node (node (lf 117110136348821) (lf 7305766433879904206896) (lf 117110136348821) (lf 117110136348821)) (lf 104466155389082) (lf 16175177957) (lf 1117021363870974024)) (node (lf 14966579355) (lf 8412670170696942895236) (lf 3227913) (lf 7305586267904576503816))) (node (node (node (lf 1409359877) (lf 7231799298206673846292) (lf 1409359877) (lf 1409359877)) (lf 129204227498147) (lf 62127843418185) (lf 837764098019508268)) (node (node (lf 1695883) (lf 7674701303260138422298) (lf 1695883) (lf 1695883)) (lf 12148170915) (lf 15772442787) (lf 125354795335708)) (node (node (lf 18143619768329) (lf 7453376422963449479230) (lf 18143619768329) (lf 18143619768329)) (lf 12819292335) (lf 16040911055) (lf 136354744451162)) (node (lf 105563922088092) (lf 40136939708425) (lf 3244315) (lf 6493992579054663139336))) (node (node (node (lf 13221798021) (lf 936849887495585812) (lf 13221798021) (lf 13221798021)) (lf 95119232770189) (lf 1728707) (lf 116561655455816)) (node (node (lf 3288604689) (lf 7231889378995314442276) (lf 3288604689) (lf 3288604689)) (lf 34638307581975) (lf 16040911015) (lf 136351925567546)) (node (lf 8043618171440365453450) (lf 1153027620231119024) (lf 9445818464107209818288) (lf 108862389141536)) (node (lf 8338730055520019054755) (lf 129207314784459) (lf 3309873) (lf 7453277314084833198088))) (node (node (node (lf 352267) (lf 7305649325995941199894) (lf 352267) (lf 352267)) (lf 7449468967) (lf 1745097) (lf 136355549077616)) (node (node (lf 10403094675) (lf 7674728331454972461094) (lf 10403094675) (lf 10403094675)) (lf 12953526453) (lf 61030076604459) (lf 136354744156214)) (node (lf 87971467526284) (lf 8338874188302428700867) (lf 15973728446) (lf 7305541231908302716936)) (node (lf 99517413499013) (lf 130305886871749) (lf 3244363) (lf 7453376393276635529224)))) (node (node (node (node (lf 1204359) (lf 7305676342096147333132) (lf 1204359) (lf 1204359)) (lf 12416589961) (lf 14966989007) (lf 100064618266635)) (node (node (lf 7526974222789667537028) (lf 7674755344256643710998) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 12953460909) (lf 53332689952801) (lf 15301607448)) (node (node (lf 954862087519248530) (lf 891817192172601406) (lf 954862087519248530) (lf 954862087519248530)) (lf 35738356244535) (lf 15906676909) (lf 136353132838988)) (node (lf 8191210140627843104918) (lf 12027628456416746422278) (lf 3244301) (lf 828747002958528520))) (node (node (node (lf 2483134469) (lf 828747003763834900) (lf 2483134469) (lf 2483134469)) (lf 6862972516324592599178) (lf 101553901283135817486237712) (lf 16644472967)) (node (node (lf 1433759) (lf 6494019613846566944800) (lf 1433759) (lf 1433759)) (lf 12282388627) (lf 15369789605) (lf 136351522848812)) (node (node (lf 85232590831888008332066826) (lf 8781560015069509140550) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 175926223028272) (lf 62129856716849) (lf 136355548889184)) (node (lf 2617548835) (lf 1646789) (lf 3244321) (lf 828753600028393480))) (node (node (node (lf 319495) (lf 7674728321559367811092) (lf 319495) (lf 319495)) (lf 130303739076749) (lf 14295916741) (lf 136353133191244)) (node (node (lf 10805715085) (lf 7674638258362913259556) (lf 10805715085) (lf 10805715085)) (lf 105015777091735) (lf 1974503) (lf 14228553824)) (node (lf 18143888236557) (lf 1597507) (lf 15168323762) (lf 13960151120)) (node (lf 11611185315) (lf 129207314768067) (lf 3162431) (lf 891813890416492552))) (node (node (node (lf 1400971) (lf 7674593214670058078230) (lf 1400971) (lf 1400971)) (lf 11745452199) (lf 1794139) (lf 125354794778648)) (node (node (lf 12013723795) (lf 7305703380186586021930) (lf 12013723795) (lf 12013723795)) (lf 1116998273120780468) (lf 130307900334251) (lf 1117004870659440704)) (node (lf 2080595991) (lf 125907840311491) (lf 17249018049) (lf 828743704423596040)) (node (lf 8412526040113556504708) (lf 1062963875027697860) (lf 3490145) (lf 828743704692031500))))) (node (node (node (node (node (lf 548869) (lf 7674521151578461880332) (lf 548869) (lf 548869)) (lf 12282355879) (lf 5436465227) (lf 3285391)) (node (node (lf 81000833945388945089052676) (lf 882806692101259286) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 16040583343) (lf 122060489244874) (lf 136351656099864)) (node (node (lf 10182728842672787832836) (lf 7674728333653995716650) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 172627285327898) (lf 1071986469458493610) (lf 136354744238144)) (node (lf 6375858207) (lf 125908377247941) (lf 3252619) (lf 5903633718300100444168))) (node (node (node (lf 1597579) (lf 891813890684928012) (lf 1597579) (lf 1597579)) (lf 1400875) (lf 16040714439) (lf 14228185112)) (node (node (lf 1187979) (lf 7305631313796454940698) (lf 1187979) (lf 1187979)) (lf 132503030833297) (lf 15772459235) (lf 1116987276057215004)) (node (node (lf 10256524826167014998022) (lf 936857586492899398) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12953575607) (lf 13503521126143398363182) (lf 126458065109088)) (node (lf 53330676293661) (lf 15503794375) (lf 3195157) (lf 6493974564656153624584))) (node (node (node (lf 11074084997) (lf 7674566191972782178324) (lf 11074084997) (lf 11074084997)) (lf 1417261) (lf 1080978823360086160) (lf 900822189384204346)) (node (node (lf 1140957193) (lf 936849888300892192) (lf 1140957193) (lf 1140957193)) (lf 99517816152213) (lf 1062975421309026468) (lf 125358554054700)) (node (lf 120407060603027) (lf 141300197744825) (lf 16175194321) (lf 114358336749576)) (node (lf 12013838499) (lf 58829979623499) (lf 3309863) (lf 6494019600652427411464))) (node (node (node (lf 1630343) (lf 7305604289999667413014) (lf 1630343) (lf 1630343)) (lf 1062946280693858444) (lf 1827027) (lf 16644735115)) (node (node (lf 11879587985) (lf 7305703377987562766374) (lf 11879587985) (lf 11879587985)) (lf 828762948696850582) (lf 2040037) (lf 16644472928)) (node (lf 88521223397517) (lf 14161584323) (lf 17248936159) (lf 6051162634893771505672)) (node (lf 125906229436579) (lf 8634058124478159274122) (lf 3547567) (lf 7231979435594699227144)))) (node (node (node (node (lf 548899) (lf 7453178237092054122508) (lf 548899) (lf 548899)) (lf 1368229) (lf 5302214727) (lf 3539313)) (node (node (lf 112710479126669) (lf 7674701301061115166742) (lf 112710479126669) (lf 112710479126669)) (lf 11215908654132681342992) (lf 999919527894007962) (lf 136352327270424)) (node (node (lf 117110136283283) (lf 891813893100847152) (lf 117110136283283) (lf 117110136283283)) (lf 102816351084699) (lf 15906726117) (lf 1117012567777820744)) (node (lf 14966595743) (lf 8412670172896167502018) (lf 3383707) (lf 6493929528659879837704))) (node (node (node (lf 7158066364012550996100) (lf 7674728317161321299980) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 102816082665643) (lf 53331750412361) (lf 16644104216)) (node (node (lf 1695889) (lf 7305703371390492999706) (lf 1695889) (lf 1695889)) (lf 8855301943827497320592) (lf 15504007363) (lf 1117004868243521564)) (node (node (lf 819742003734659206) (lf 999913478834339920) (lf 819742003734659206) (lf 819742003734659206)) (lf 12819325111) (lf 16040943847) (lf 16644866260)) (node (lf 106113677893777) (lf 8486430125394151096454) (lf 3277079) (lf 7453205256490795139080))) (node (node (node (lf 13221601413) (lf 7674638249566820237332) (lf 13221601413) (lf 13221601413)) (lf 26941055082509) (lf 14295916739) (lf 136351925231674)) (node (node (lf 2214731785) (lf 7674737335355692335136) (lf 2214731785) (lf 2214731785)) (lf 828761849185206420) (lf 15504007367) (lf 136354744074284)) (node (lf 6862900449933387776138) (lf 141300197695649) (lf 17248952529) (lf 108861583835156)) (node (lf 15235080355) (lf 129206509478091) (lf 3178801) (lf 828759097586614280))) (node (node (node (lf 900799099506311300) (lf 7674566193072293806102) (lf 900799099506311300) (lf 900799099506311300)) (lf 7449485359) (lf 1826967) (lf 16644866183)) (node (node (lf 1812111379) (lf 936849888703545382) (lf 1812111379) (lf 1812111379)) (lf 12416639157) (lf 2040009) (lf 136355146793066)) (node (lf 87971467575444) (lf 15235342531) (lf 17181819070) (lf 828739306377019400)) (node (lf 12148056197) (lf 42336231399437) (lf 3293511) (lf 7674728314962298044424)))) (node (node (node (node (lf 1204357) (lf 7305649320498383061004) (lf 1204357) (lf 1204357)) (lf 12416491657) (lf 7449731143) (lf 3416479)) (node (node (lf 112711552835717) (lf 7453376400973216923670) (lf 112711552835717) (lf 112711552835717)) (lf 132503030849709) (lf 14967070879) (lf 15302557720)) (node (node (lf 117110136283269) (lf 7305793455477668479024) (lf 117110136283269) (lf 117110136283269)) (lf 102816283967642) (lf 16175177933) (lf 1117024662405906504)) (node (lf 12819095703) (lf 8412670172896167501956) (lf 3293449) (lf 7453160220494521352200))) (node (node (node (lf 2483101701) (lf 7305586274501646270484) (lf 2483101701) (lf 2483101701)) (lf 129205167038635) (lf 62128917192781) (lf 918828891043889196)) (node (node (lf 1302663) (lf 7305793443383040573466) (lf 1302663) (lf 1302663)) (lf 12148170899) (lf 8634112179769926238370) (lf 136349911613468)) (node (node (lf 18143619751945) (lf 7674737351848366751806) (lf 18143619751945) (lf 18143619751945)) (lf 12819292319) (lf 16040911023) (lf 128658162139232)) (node (lf 864779649745649808) (lf 44535120453641) (lf 3277083) (lf 828752500516749320))) (node (node (node (lf 1105927) (lf 1071957876316946452) (lf 1105927) (lf 1105927)) (lf 130303739125925) (lf 1728659) (lf 136352864723016)) (node (node (lf 5436088337) (lf 7305676355290286866468) (lf 5436088337) (lf 5436088337)) (lf 105015777091763) (lf 131407143526599) (lf 136352328220736)) (node (lf 8043618172539877081226) (lf 1153027620231119008) (lf 1859795) (lf 114359947362336)) (node (lf 1351717) (lf 120410416439491) (lf 3359035) (lf 7674638242969750470664))) (node (node (node (lf 614411) (lf 7674584207470803320854) (lf 614411) (lf 614411)) (lf 11879702699) (lf 2040021) (lf 136355549110384)) (node (node (lf 12013707411) (lf 7453376409769309945894) (lf 12013707411) (lf 12013707411)) (lf 136902151184565) (lf 199018987479114) (lf 1117004870256787514)) (node (lf 2214846487) (lf 1459208065340948484) (lf 2105593) (lf 7453115184498247565320)) (node (lf 125906229502117) (lf 112713566560397) (lf 3244369) (lf 7674737322161552801800)))) (node (node (node (node (lf 1335431) (lf 7453250294686092181516) (lf 1335431) (lf 1335431)) (lf 1515697) (lf 16040730831) (lf 112159246352395)) (node (node (lf 7527046280383705464964) (lf 8191291199919214952470) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 11879686289) (lf 193520556818512) (lf 131948912312344)) (node (node (lf 954862087049461892) (lf 891820490707484740) (lf 954862087049461892) (lf 954862087049461892)) (lf 96111964126363120197550110) (lf 15906480301) (lf 136354744336460)) (node (lf 1318945) (lf 98531217785703672605851654) (lf 3162383) (lf 7231817306008113594376))) (node (node (node (lf 2483200005) (lf 7674539170375017906196) (lf 2483200005) (lf 2483200005)) (lf 8633859947400709554314) (lf 1080978823360118984) (lf 16644472971)) (node (node (lf 1695903) (lf 7231916398394055458848) (lf 1695903) (lf 1695903)) (lf 12550824099) (lf 15906676933) (lf 1116992774689177644)) (node (lf 87421711769747) (lf 175926223028256) (lf 202317723713616) (lf 136355147186282)) (node (lf 2885984291) (lf 13490495625) (lf 3195173) (lf 7231871349203642138632))) (node (node (node (lf 581639) (lf 7674737328758622568468) (lf 581639) (lf 581639)) (lf 792728653582860428) (lf 14295916693) (lf 14228185184)) (node (node (lf 11879456909) (lf 936849888569327652) (lf 11879456909) (lf 11879456909)) (lf 105015642841239) (lf 2040039) (lf 15302557876)) (node (lf 15944730714125) (lf 5033730115) (lf 2105593) (lf 114362363281476)) (node (lf 12148056227) (lf 8043708269824413548682) (lf 3244351) (lf 909828288926007304))) (node (node (node (lf 1663115) (lf 6494019608349008805910) (lf 1663115) (lf 1663115)) (lf 12819226795) (lf 52232909840411) (lf 136349911056408)) (node (node (lf 12013756563) (lf 891813892698193962) (lf 12013756563) (lf 12013756563)) (lf 1531963) (lf 131407411765419) (lf 125358554218560)) (node (lf 4228112411) (lf 125908377182403) (lf 17248952513) (lf 7231790284410349322248)) (node (lf 10846928735012479320070) (lf 936861435992506508) (lf 3514795) (lf 6051207673089068548108))))) (node (node (node (node (node (lf 286731) (lf 6272586616372495335436) (lf 286731) (lf 286731)) (lf 15503646887) (lf 5436465223) (lf 3309935)) (node (node (lf 81000834017446539126980612) (lf 891813891356016662) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 8781505959783715651750) (lf 122060489244826) (lf 125356808290328)) (node (node (lf 1243006692703223812) (lf 7453376411968333201450) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 105015911276715) (lf 1062978719843958954) (lf 1117021363334103104)) (node (lf 10805829787) (lf 117111747289221) (lf 3293443) (lf 6051207670890045292552))) (node (node (node (lf 1335443) (lf 909828289194442764) (lf 1335443) (lf 1335443)) (lf 58827831877675) (lf 16040845519) (lf 9060483096)) (node (node (lf 1187975) (lf 7674584209669826576410) (lf 1187975) (lf 1187975)) (lf 12953460881) (lf 15369789635) (lf 136351522717724)) (node (node (lf 10256632915856606773254) (lf 999907981276201030) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 12953575599) (lf 16175194347) (lf 126459139752038)) (node (lf 53330676293657) (lf 13893165251) (lf 3162391) (lf 828750301493461000))) (node (node (node (lf 13221568645) (lf 7674584206371291693076) (lf 13221568645) (lf 13221568645)) (lf 26941055131685) (lf 1080978823225868432) (lf 102263910301754)) (node (node (lf 2214731789) (lf 7305793446681575456800) (lf 2214731789) (lf 2214731789)) (lf 101716973625493) (lf 1892455) (lf 1117012565898772524)) (node (lf 120409073885339) (lf 106115691323553) (lf 132507191877809) (lf 81373255860236)) (node (lf 15235063971) (lf 99739700883462732043010058) (lf 3162411) (lf 828755799051681800))) (node (node (node (lf 40133852274697) (lf 7674539171474529533974) (lf 40133852274697) (lf 40133852274697)) (lf 3288719403) (lf 1728711) (lf 136354072715354)) (node (node (lf 14027071633) (lf 882806693175001126) (lf 14027071633) (lf 14027071633)) (lf 855785096552431766) (lf 1876169) (lf 128658162745450)) (node (lf 86322065875085) (lf 15235326147) (lf 17248805055) (lf 6124949611188743929864)) (node (lf 12148121765) (lf 1679437) (lf 3227973) (lf 7305766411889671651336)))) (node (node (node (node (lf 77978150488493595035746308) (lf 828750301761896460) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1450151) (lf 6375989323) (lf 3252619)) (node (node (lf 112711552868493) (lf 7305793441184017317910) (lf 112711552868493) (lf 112711552868493)) (lf 11216124826914795126800) (lf 1826911) (lf 112156629106712)) (node (node (lf 99516339626117) (lf 936849889374634032) (lf 99516339626117) (lf 99516339626117)) (lf 104466155454634) (lf 15906726093) (lf 136352864403528)) (node (lf 10671579287) (lf 7822338331541218279556) (lf 3178761) (lf 828744803935240200))) (node (node (node (lf 1089541) (lf 7674737324360576057356) (lf 1089541) (lf 1089541)) (lf 129204361732267) (lf 62127843434569) (lf 16644136984)) (node (node (lf 1302667) (lf 891813891624452122) (lf 1302667) (lf 1302667)) (lf 12282405043) (lf 15504007331) (lf 125358553923612)) (node (node (lf 18143619768341) (lf 7305793463174249873470) (lf 18143619768341) (lf 18143619768341)) (lf 12819325103) (lf 16040943823) (lf 125358956085338)) (node (lf 864779649745649808) (lf 1646665) (lf 3293463) (lf 7674566185375712411656))) (node (node (node (lf 11074183301) (lf 882806691967041556) (lf 11074183301) (lf 11074183301)) (lf 97318390292645) (lf 14295916691) (lf 136352327884864)) (node (node (lf 3288473609) (lf 8781541979780278698016) (lf 3288473609) (lf 3288473609)) (lf 99517749035156) (lf 15504007335) (lf 1117021361991925804)) (node (lf 8043492070650799079562) (lf 141300197630113) (lf 16174948529) (lf 93468823470106)) (node (lf 12013887651) (lf 120410282221763) (lf 3211569) (lf 7231916385199915925512))) (node (node (node (lf 106507) (lf 6272631657866327261206) (lf 106507) (lf 106507)) (lf 3154468903) (lf 1630359) (lf 16644866187)) (node (node (lf 1812127763) (lf 7305766428382346068006) (lf 1812127763) (lf 1812127763)) (lf 136901614297269) (lf 1117024664420122824) (lf 136355549446256)) (node (lf 87971467575436) (lf 14161633475) (lf 17181687998) (lf 7010393326728413020168)) (node (lf 15369412773) (lf 44535388872717) (lf 3162443) (lf 8191237149027105013768)))) (node (node (node (node (lf 1335429) (lf 7674584201973245181964) (lf 1335429) (lf 1335429)) (lf 1515685) (lf 14027448523) (lf 3383707)) (node (node (lf 112711552966797) (lf 7674737329858134196246) (lf 112711552966797) (lf 112711552966797)) (lf 12953460911) (lf 1827023) (lf 16644735000)) (node (node (lf 810733704834072708) (lf 7674728336952530599984) (lf 810733704834072708) (lf 810733704834072708)) (lf 855786745484361882) (lf 16175177901) (lf 125358554316876)) (node (lf 14966579351) (lf 56629748359235) (lf 3178765) (lf 7674521149379438624776))) (node (node (node (lf 4630585349) (lf 7674521155976508391444) (lf 4630585349) (lf 4630585349)) (lf 129205167055019) (lf 62128917192777) (lf 94567060471852)) (node (node (lf 1433735) (lf 7453376403172240179226) (lf 1433735) (lf 1433735)) (lf 12550856883) (lf 15906676963) (lf 136354743943196)) (node (node (lf 50031738724379) (lf 7674737355146901635140) (lf 50031738724379) (lf 50031738724379)) (lf 7084410014100092207262) (lf 8855513644349823500462) (lf 131956697071712)) (node (lf 105563922088080) (lf 44535120437257) (lf 3293467) (lf 7453223270889304653832))) (node (node (node (lf 73735) (lf 7674701299961603538964) (lf 73735) (lf 73735)) (lf 97318390243469) (lf 14698569923) (lf 116561923891276)) (node (node (lf 5436219409) (lf 7674611236765148987428) (lf 5436219409) (lf 5436219409)) (lf 101717107957927) (lf 1071983720075411622) (lf 136352865091656)) (node (lf 1286173) (lf 1153027620231053472) (lf 1859763) (lf 114360618450986)) (node (lf 1315075282931302404) (lf 129206509461699) (lf 3473723) (lf 855785093397463048))) (node (node (node (lf 1155211) (lf 7231871356900223533078) (lf 1155211) (lf 1155211)) (lf 12819243183) (lf 2040009) (lf 819740897712504856)) (node (node (lf 14161191059) (lf 7674737338654227218470) (lf 14161191059) (lf 14161191059)) (lf 16711622837) (lf 199018987479082) (lf 125358554169402)) (node (lf 4228128799) (lf 117111478853827) (lf 2105585) (lf 7674476113383164837896)) (node (lf 125905692565637) (lf 114912724033677) (lf 3473755) (lf 7674755336560062316552)))) (node (node (node (node (lf 1597575) (lf 7305703363693911605260) (lf 1597575) (lf 1597575)) (lf 1450121) (lf 13893198023) (lf 9060483083)) (node (node (lf 7527046286980976582794) (lf 8781587010278994346006) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 16174686381) (lf 193520556818464) (lf 16643784728)) (node (node (lf 954862087519248516) (lf 909834889216999492) (lf 954862087519248516) (lf 954862087519248516)) (lf 11732417495893935505438) (lf 8855504637150434525356) (lf 1117021364139409484)) (node (lf 35736342749213) (lf 12027736546106338197510) (lf 3244303) (lf 7305604282303086018568))) (node (node (node (lf 4630683653) (lf 828750302298767380) (lf 4630683653) (lf 4630683653)) (lf 8633913991695816810634) (lf 941365585509941392) (lf 100064618610742)) (node (node (lf 1695919) (lf 7453277327278972731424) (lf 1695919) (lf 1695919)) (lf 12550824083) (lf 15906676901) (lf 1116994973712465964)) (node (lf 102815008792731) (lf 1441187619047604256) (lf 202317723467824) (lf 82472499068936)) (node (lf 2886000675) (lf 1712329) (lf 3227941) (lf 7305658325498614562824))) (node (node (node (lf 1122439) (lf 8191246162823429537812) (lf 1122439) (lf 1122439)) (lf 1062946280693907620) (lf 117112149942421) (lf 14228217952)) (node (node (lf 14026940557) (lf 7305793448880598712356) (lf 14026940557) (lf 14026940557)) (lf 100617327796375) (lf 1892553) (lf 16644735156)) (node (lf 18143888187405) (lf 5033746499) (lf 2039993) (lf 114362497499206)) (node (lf 15369281699) (lf 8634004080183119200394) (lf 3375425) (lf 936849886690279432))) (node (node (node (lf 1155085) (lf 7305676347593705472022) (lf 1155085) (lf 1155085)) (lf 16040452267) (lf 190221619118106) (lf 136350984929304)) (node (node (lf 14161240211) (lf 909828291207708714) (lf 14161240211) (lf 14161240211)) (lf 34638576050203) (lf 129207851638955) (lf 1117012567240949824)) (node (lf 6375596059) (lf 117111747322053) (lf 3187075) (lf 7305577260705321746440)) (node (lf 10847144907794593103878) (lf 1062963875027697804) (lf 3539297) (lf 6272568601973985820684))))))
set_option maxRecDepth 524288 in
private def p17249 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb3a2dcc1ef05910a16142856e8b3f167c2dc4a09846a140a4c1c235061d17b614d8352800f016c2f685eb1306267400381fe940f01dc06d80c0940b013404d45e981ce06d21cec39d00d717a40354a0389561402500c0410135124624889ff88a212124fec18f01f205324fdc51d080127e60c7812c938f14344e349f7812e05ba4d9c4b3136527d625a855a93e70d1c4f8c0e5036d27be05d81b693db0db41b5855a93d7184c1c749e988320eb24f3c5290ad5279615782c893c7065c09649e18a1e141a4efc52f0ad5277628585270a09276e05d81ae8aa30f9c042454b8aa2152c2b149d9817e10fa4ebc5790ad927560cc833693a714544e8c5770ac50bfe17f817d0271273e28b8262939b046408f80f50591272e309839293930b742ad49c7894a141a30bc617035127161f780849387270406d8444938315342a48562820b16940824345868a158a4dfc10903ba00b24dec5670ac526ee122809c8b27164c03549b9884a0d841d649af866e0a142b549998a22097a4c6c195130d261628785628c07009c07d82cb03f517be26083928b4f163c2d385ee8457092413380730c06000c115496f932a0492309c36706ca156a12dc04b04b60fe404e461184d2032401d824d0c05183e073843e8c1705a44d74607933607f2115c2670455180e03789988aff01bc2bf45c180b61702002c05d000917f60ba898c81df09c407745ef82ea2612035c05700d501a602b8068827301c409c41fd80b607f2043c06f010d04ee038813a873b01741ce408380de020a1e4c07507910e6e02e839a873f01741cf420180b60802092c05902490f1e03a83c6810b01bc04245bf8c1e16fa2cec6110b39179630885ee8bc717942f145fb8bfa17ea2fcc60b0c0516f62fc8606801f184c00745818c2616f2007c581001d25b603d896c92cb01ec4b7493f809e25921eec07d07b9028603b80a0813b01dc04e43df80fa0f7a1f1c07d07c508260318208848701ec121423b80f608ea11ec07b047908fe03d823e848301ec12043ad80ca0eb2096c061025901b602f806c813701dc04d409980ee026204fc077013d053e03c814e829b01e40a6415380f2054a1dec0470779162e031893e8457162c11549b78a32158a4dac189130f01844c349b3896200b22d5c0cf0b5526c61a685630a320bcc0fd49af81b606c24a3c51d04bd17762a284448b9b06340d845c58a220982190c3210b87170c30785dc8b63165c30885b08b0f003c2c385c48a7701ec4a340a3814614ec2e641ff80b607fa2d0c5a10145160e00785830b3515fe2bf80868c1b08741aa45e98bd2163a1a0c60d0bca178c1a045c18b82028a2f8c6130be10f8603e83e0935b0a9406049ab81ca06c21f2c07d07c903be0be807101dd002e169800a81df03bc16981268b97164c2e545838c1e160a4d4c46108f1261602b8133024916762ce80a28b9b1734148412380ae048a2e8c5930ba1048e01a80688017015c09185f90b8a07f400580031309048e02b85950b5e048a2e0c5c10401179e30785e69327070c130497781e20b6a2bfc57f014525762c9859a845301cc114425780ee037412b89928b0f17e42c345d592ee17522d1c5a30145171e21284708b17171c4ae828c86770cec2c585d4934f082c17049a585c60844174498f81b6263a4bdc0a9015e25ea16dc061032a0b6c09649a38c22171a4cdc60f0b85185e2dd85938c1e164a2d5c05b1335049e02c81268b3f185c2ea458581ce06da093c0a30b3e16142d581269343085c12f499f8086255a4cdc03300d1166630985989327012c04c45c98c2617222e0c9930b85162602d899a8aff16743088596800b17042e2857f0b12163c2f68004933b167c0514005800a01aa2f5c60f0bd5266e0df81fe824701a400081229333020c14685990c26173a4cbc07d082e03024c8c9910145265630785aa9327183c2cf49918b4216b409145d38b12174a002c0050739263e03b816912f5169e30885a6931b016401a80cd026625f60348605814625f42c745b58c0a16d24c5c6110b8117a630885e882a301e40a849898146167c2c285ab0249261e078812c930b048c03485a70c22163a2d2c6130b49260603d898092a301f44a849838b12171230ac96308e1180630a8600930309f411f415580f203e40aa497f851a028c2e6c5cd12fb18442ce497b809202624bcc1ef12c1073603c81548397072c0e6855a8bc302342014161826e05822efc2af059516360e3802c8b1716342ef433d8bf6162c2f0833c92ef16342ef833c92eb0c4418982bd04790aae4b8855a85330aac14c80c092e715042b14971804e00a425a496f84fa08ea4b6c27b0479111e28c838507f510f621e80ad088d25ae00a8029071d07160e281c3062925a6188831500f6070c13e823c92cf0c8c1884965858a03d408b494b86d2252a4b1c07d083e0da41f2496185e60b224afc5c112bb18442e645db8b9a18442ed495b8af2158a4acc0ad017a06c24abc05f01c201b22d6c6050b591336266855a92ab0ac41644953816602e401641c7838a071c2ad495188420f924a7c55f08f10ef6070805f077a01b20dcc0f1023106ce0dc80a90365253620d8444929701f420f83dc929307e40f2802c928f09fc11f49458a3a158a4a1c44d089e00b24a0c31b060124fe0e4827b041124f621984370e35) (ReplayFast.packedGroup 6 0x1e7610e884c8a9315242b14673878e0ebc05c80a70ce629e44294673878e0ebc2ee806508f2118432cca7b0bdf249421cc3b31241002600f80110bdd001e0038009073d0f1e1d785dd00ca017c1e384390fb62a2432c89a910a119661e3805f00ca10e43ed8061110e04c431f45f38be622940ae88128be7057c0ac880a887317cc1db83c7085a10c421c8437075e177403280610c7e1e7432c89a9111e04cc46346598bba02d4053806500c6018400f8011036206dc0b1834d068619642b186730722223c47887ef925e03bc45a46598ac6146428986588f3b18fc2f983b7078e10dc1d785dd016a029c03280610fe21fbc0db834d10be04c4447847908b61e7242fc3c70be618fc03087f10fde02d405381b7069a10dc1d785dd00ca198442f846508f21e763ce8839897a158a3f8c135026620e23f7c06500c221ac09888428f3b177405a80a7003e00440db834d08c6158c1c886738a2a19ca3a1c449144918fe2ee862c8be701941e3805f0e85149628e809708050f1e21b83c70bba19ca1e3c57707620ed42168431087210dc2ee80b500be006c54687d90fde2a441e384490a4a1e740a781cd138a118c2b181130a820bec523856c8a4b017c030879100c61ef402a807102f603bc3f285690fe209cc2648524878f017c3f7844b078e122c2b184118172007c31f43c788f6017c03187bd09061fac1af83c70be617ac20889730fe12a461d78478951f15642384a8d875e158c545c01f0022145425e83908c8302d405381b70ca118fe28a850b07bd187602f806f00ea18743b683f50fb90e7654487da801b190431f4003801a000c1ce488585460d6241fc3b7111d188e313862b08621454311477f80be1f623bec3b702622212330c0650cc20ed41db88588cc3019402f865d8efe0ec43be465180c2017c41f45dd88ea197427685dd0ca210dc27486608c8310dc3204a89876a0edc48e4a87803e004425e8392950b146c4ad462b8c4e10dc3154a838a1e14da41fc831107e1dec030805f10d304bc3c7483f80c220c402f87a6906320fc0998135106120fe41f813110d12a063cb812f0f0129fe28683de94fb04c444445498172029c2a44a7b814e02e453cc9c1088929de2b18011003a146428e81fa8bbb157c2ee4a6b826604d441b4a2f86460d5a4e2c06300c20cb415b82e88bbb13b42ee45f58a3607d451782c88bbb13a405c80a7088a1d6a2d8c0b9014e1772003c269000d001600281fe82ff032c0bf815d08fa27142d88a6a8b27164c2fa4a75808203640364a7392a60eb2212c425075929c6255850893cf15dc4f34a6f817a02b40db4a6d87ea0d8c1ee4a6b81da057409d4a478646291a532c45306e2156a491c0f5002e0acc08b48ff82ce047a3fdc38b009e13122fcc0970a3a0ffa2fbc5f90bed0c1609b83048ccb022c0b7465f8892156a32bc3250e9d194e2288485146611c2325c16f02da012404e4647856a04341674645809a028231ec9230fc60ecc49445d78bae0dfa319c07700f6146c0fa82628baf01dc03d829b09c3079c12e447783ce0b421bfc37f0c9a0dfc17c84e90c66192c32380b3014a13b43228445086e01dc03d882912020924125890f042623721bfc2f900fa01ec23b863909c229a4333837f0cb6175c3fd86708baf11dc03e807b138e19ba1bfc0b3014a01f403b85d70ce2143c200837f07fd175e53486670c7201dc03c82270bae04dc318863d022605c2270c66508ef11d432f82f908ee11d427080b3014a10fc329865708621d6a41dc07d00f21222270c07d00ee13841df83bb07f9138605980a500fa01dc012801309c20e4c1fe84010a93152422244e18166029403e80770a32138453047fb844e0f1447f45bd8a26158a2d1c83f1076056c3fd42f985f229921bfc37f0ac615f422244f780ee01ec15184f68a4b14942de85a294d301f403c8a678896122a532c2f30c791d3e2bc856e8997132c2ad45d780f601e43a744f78a2e0982182c227060a13dc2fc85d69143089c4504a638946156a530c44507fd123603e80790919297e03b807902dd297603b807902e1296e01080af02591236228849309192966026809c839f073c0e8855a882310441af84c9073d26764d683e4830b09c40c2899c94af0324069876294ab06ec0eb4a5383220c2c0a64a5181ca0634060484f90a60edc4274a4f838608ea13bc18b04ee0d1c19b4045808a01b2524ca49018201e418a4a4d884a15aa26ac46b06da15ac26a83ac949711f41e345b3826216ca2f4c277066d154606280310bd210fc0ab8550949301ec13e80c0948f124c0e6479981fa07323cac79909e61e524c4c0591311172e2e5822892df06fc11445b381d605740bd896f0b6604e2522c4ad0ab528ce20f8a32907320e4235883494870644185827d066d29061858964947f096406e809c947b025c0b94a3b83ce0b2251cc57b0ac5047e079814c8237047c00a811a946f0bbc1714a358a16158a519c36907590e5628d8562871b0e3400c839494630bdc1684a2f8aae1312516c2b1062928ae2258462945307d41674a2785620b3a512c38508c5288e0f782d094430abc1664a1f870a131250ec2350629286e1e984849433051c2434a178afa158a50ac11108c5284e25484a7005928462258484941f051c4d6c451090d0a5614a89ac941b14ac0604a0b8226)) (q (ReplayFast.packedGroup 6 0x1fc200dc0d30002204c2af801b02eb04c4316401b80ca018441f88968017002c032875280170004069806500c204d4409800b0352006c0ba8887033f157c316401b81a6000409a806500c6018400d88f7112e2464075849a8037034c0008135019a00cc0df84408017204c0698001026a033405a80a700ca018c030801b0022055c0af8159033e23dc44b882f117205d404c814d048a0bf4005825704a2238c4848123037609bc2e5400b803602d40a682fd00c2019444b806311ee24642d685ab0016163c49a89a314a625bc484419f8002057c0ab80d3026a033403280a700c6018402a8011076e08a4185888710f2200c447809b01320fd4122821d112a22042d68075080a16ac2c785950b3a174c0cf828c8617006c0ab80b50002034c1db8229029a057c03280a700c6004421688e9103223c404d8099043a0fd41fc88e511ea01d4202854908220c2c46888ef04d617f22a4c21d134110b600080eb02ae034c1db822902be04d4032842d104a087440f849b8b4e16aa216c0d3000210b40d4c21d035110b621685ad014e004404d80b50036053c1db806507ea120c49c849b0812187c2a4442d8b5a029c008809b0132147405a801b02ea053409a80cd00ca158c2d78549085a102c202842f1276150c33445af80e601d4483830b001624ca2d6c065003609a4138826f1226294c47d454982ea04d4066803300aa25f2114c15902ae04d40668065014e018c0308055002217cc45488af10ca22d404d817507ea22dc10e8075080a22b42d582690c0906a640980d3000204d4032892501df06fc31340d592ba16aa069c05f00ca01843c980010fb603bc3d5817501d604bc09289950b760ebc53d87f501aa06fc0d4815702be034c3b941bf89360f1a069c0d500be0194030879302ea03ac09781250b5e174c2d680630f7e029c02a8011013209140df87c901a6094421b842f0fa2187c13485a0837f035402f806500c21e4c0ba80eb025e04944ca85bb0b52172403187bf016a006c039826f037e2624114842d05fa06a40a681590f3d034e053801101320914031806500be1efc12887d104d2034c14740c782be031a208c0a70022094c04c412780e606fc00740c7818e0212077c06500be01843c980eb075e1fc41a680ef0a921fd2077c7f100be0194030879306861f9c0c080630f7e0d2c3e8826905a617bc06b8411024e03bc037879f02ca1dca208c05f00ca10b4202842f0fe619a4208879c8bdf02d405381b082ff00fc0bf44138aaa118a004c74508f1000605c80a7075e29e4000800900ca017c20987db0fb20ec43ef44138012000420985ee8c4b1ea43d783b10f55001e13480068c33018402f87910c2f0ec43cb45ef80be19843c0400784de1f12000c813000e0edc000866b091e0ebc0328061124a211c42e44418c2e01a2209c55f0cd60ebc247806500c220da163c24d010d001e00080090cd6019448e88591026019449b840901a2018444780070e9a126c0998626800f019403188f100c2223c05a80a7036e06c41a181630fdd00060008441076a0ecc00483af00c2001c42482c7026629ec44842c7816a029c53d882d119223840db834d058e29da003c3af00ca1962000c3b5076619ac2098009075e02e4053806500c6017c02a8629030618642f788e7088a16c42a7863d1216132406780070001186633583af00120ecc1da86290306104c312861900c601544e088f30002087448b4625875e00241d983b50172029c222885b0cd6123c032806108e2117431246298172029c0308891088a018403188770a8a224c26486730c5111061da83b300120ebc220884994f6216a220c66b091e0ed41d98009075e019403084411242211e2af883788f2117423844418172029c220445b869a158a004c3af001219ac4a7845b00ca0184247847080130024409c3af14f50026032805f001211843bd8851076a214a004c3af0012204c42940098cd6211c1d7801100be123c032806100360ed43bd8009106e0472423c3af00ca2144409c8130aba11e241bca8f0591000606782690b3a26242c7800100d1162613785888aff16042e743998a2e158a0ffc269037609342bf80870732166c4cd81fe8883270422048138ac61184543480b8fee0fb43bb475f918a0ed4461474d918e0ed446446738172029c405466b8ce6177433547458892118a339c3af0172029c3398a79078e017c3a24673878e0ebc2ee806300c219cc3a689a910261d7c1d98837019a29ec4798891037604cc09186190b1e08744c5891704d217f41cc81fe906f17744d48837138220b605a80a700c620b241bc0b9016a029c0318445105b2324479821d0fe206c40b489170672055c308882c8ebf02e405a80a700ca018c3af8837088a23dc466821d0fe206c40b489190672055c308882e906f01944e088cd0fe21e741a683430a8215b23afc837138201943af48378bba02e4053806500c2111444b81330c59204e1d78673078e204c1d982170172029c0328a7911c5204e3a683af0bba26a41e38813042e19ca409c0b9014e29e4470480b89b611123ceca170fe11d363ce80650e991e7633983c7075e29ec3ce8217108d1e763ce88610bba202c179863a9017018c4248269019e06ec03088370fe2211453581750246002c2c78857131615a40ff84c910c51fc605a80a7036d) (ReplayFast.packedGroup 6 0x5d62be8884827303e44fc412785e6288a05ac57901690496158830e824715d42b64121921224141d987ca81df136c27583ac81db0f841ef844b06c6118a001c4c9000503560a380d3890e156418a40cd8ac215aa065c14700c1031e15b82e0816f124c2b540b5864a15b204fc2b10621021e06f809e800b108c13f84fd0a6d000e00180048107124c4d64073837609c40fe406381b22802030c44b090d017e257802c80ab15f42a9403f89a2109201cc1c912d9007607c82da8023143c25883d10a0100360e08208801708d412f4007817202dc28a8a828003018402f800d000e002c1d780b5014e018c00f8011000200e43c4878514f604143f881b1003a0ce41a581570f1a085c3c385630c2212f40df8760807301841d780b9014e007c00883b5007210fc00e886d0722041441c4039875e02e40538a79076a00e4030801d10da0fe4082856280730ebc05c80a714f20ed403080b5014e018c43d886d100a085c3f881b1043a21d419c81570c22220a000c061001a001c0058001075e018c01f8033076a04d401c83e700aa29ec43d8805043a031c06a888280ab00e41d780b9014e29e409a80cd076a01840318055003a21ec1fc83f5043a158c44d888300ea103413485ab0b1e16740bb8179111a159c44e4039875e04d406683b50066018405c80a700c6007c008843f003a21ec1c884c1043a21d444181bb024616442cc8581007207644dd8804807f017c00680610e7d00e60af8082803b018430c83b3076a2242007c16501350036006800700020ebc4a781030e89003600380010abe0034097862c801b00040058007001a0074007819e803b001c2af800102ea0ebc003800d14f6085c02f87b900c61f0c05a80a7003e004408287f10362158c10e833902ae12f43ea861107220fe43bb400f875e02e4053806300be015409887a30f5e01cc10e87630f4a00e452b843f07ce003a006c001001a04bc077400d8016101c1da83af000e003400e800b076a017c3a0401d803e00443f88105003a20e41c8401d86860d2c031805f0ac62a2c1fc83f30a321d9c3b5876f0eea157c27780d704d206041698075098e1702006c00b0002001c01c80870196101c1da83af016a029c031805f00aa007c008801d007e1fc40d881050696055c2b18a8b0c4612f41c883e70a3a02144d8859b0bd6157c27784c705e20e7c006835f02421f043e981ff0f6d00fe1da83af003e004401f8391097a03b201fc05f076a1eb41f5807f08560ebc1ff8a8b043a00fc3d240878002002c0038039075e034c09283e701960ed42b18105043a085c02f87a500c61e8c03f80550f420994043403f876a017c03187a301960154315800f807e003a092c3af01a6002c00383b50ac603b4082c34d0fe103b600883af003e0e4403f805f098208743d082650f4a093431b84310c69034e05c801f00220fcc53f8390810f0934310803f837609a416381ff0b360484303400f842e1e82003c0010c7e017c00583af00c2001c3c783b514f629f2003c0010c7e04c4003805f00160ebc3bf83b114f61f7a003c63f0002040c320806300be18fc00081310f760ebc53d87df000e1ed40dd803f003e00440078391097a021a007c63f000204c41f3861d01d6040c328800b016a029c02f80550362055c04383f907e61db43ee80cb010a0d7c2c140078c7e0004081864100220ebc00f863f000204c4260839107ce017c069876d0196002c203803f00c61eec07580b7003a0ce4043851d0a1e0fcc11e87dd04261f1c003835f001e1f3412485cf0519021e50b806300be18fc00081310f76040c32880610ac60d2404340d380c6017c31f800102621eec0818651075e02d4053806101a500fe031805f0c7e000409887bb020619441d780b5014e018401c803f007a1db43ec87b501a701cc12d85630fbe06dc1a4857d010f0b9c3eb82d30019003e037806300be1eec05b8055003a17c42cc800f024e0f240dd87c709e21ed411e8245049e021c06487cc80e702e405383f7087d006e07581248017034c00d8065075e0004019800b00c2221c09880ed124a0344075806311d2017c02a801d0272249c0c18409030a041448682690b56163c2ce807300de01c447e8825115e088c1298a40820b006c069800100c20194443813101d60ebc019800b01da24940688139124e060c2048185016a029c1a381b502ae0494069801b00ca00040198061110e04c407581050b5106160308065110e018c474805505ce246c13882d30c36264209cc0d300020184032801b110e04c41d78033001603b4492848f078e189a076c065017202d405380ed088a16c441285390a9e24a40628069121a09b42c885950b32174c14883390aa103b605c89c280370ebc00d800101a6002c10e806500c229ec10b819f0262019c44b888110e606a44458185100617bc09c816501da21920c2c06100ca018c09888790066029c02a806f049a04ec0ab85cd14aa22642df8409030904ee12680830b3616fc52a413980c20194031887904d20ebc53d8897014e015400885ef02ca04e443285b70b6a01c40be85d30b4210bc202828f112a09141fa809c82730184032806310f209a405c80b700aa00740ab816510ca01c40be82ff027604e443f847b05fa29b411d8895048a10144bf83390fe106fe1fc83908107093404141a98686))) (q (q (ReplayFast.packedGroup 6 0x1d7e03b807d08011d6651989e907f51d4e09482e482d701e403b80a5015e05aa171c55905c5036606c809c8e9f255c0b94491890a122c24881930181050e2f581428c470e2c3114741832205ba0a1c14300591cfe05589ee8e4f061c0e646d388a60dca320c1f90c811a6e41887a710d21dea201c38508051a2e1be844d08c50f1e1e3823a8cd301f4334419983320c422e5c1450b9519ce13a82790a05070e0e182408cdb0ac4165466b83220732334c3630059198615182648c7b18f435d436f86de0f7209ec13d02da06240804659855e156a32ac7d5122e0ecc48c46078ebe1e9a0a0c141090d050e08581430c0d19064a486370c811946315855a8c830424165463f86c218da31ec6d3044e1bb231dc109005918de15982b50059188e1be86228c570ae4315463585b2156a316c4690ab518ae15d802c8c53106c21f4623822618722f2c5e50821187632382cf056600b230dc11305a1186622a82bb0ab517be07a80f70ab517960c6816c82d706dc0b545cb88b2121a0e0c12b08e1034e2528511046a140c0e0814701a615a418941c18382144411a809703d6098a2cbc51112b5070611a84a50a22141c281842303820f7229fc8910f220ed4447451586820b221b3c20d05c909ee17a835482470cbc2e5830e803f11c41d28478800f007c00386e9000e007c158827b02260b3c091866d0cde0d9a1f9c61107e50a662be829906b111fe2ad805f895a017a1c4c37908c50d9e0f681dd0682250c3098462868307740f6802c857b114c522427b800e007c39641258bca165a091c0270bdd001e00f8007071211d436e400788ea001a08ec3410a7d001e1cf801f0dba047403c86230aea158c28a801f0562048c09282f705920b2c0b3821309ba001c39587290d8a09ec145875884f7148c3934125803e1bf2003c51504f6001c29b8183083a18341b383fc823b188c30d8125057e186415e847f082206dc08e8049015a006402883e501ce0ff215ec2bd060e187209fc4270add049609f85aa82470cbc091827f02490e2619182b105ea04941c481c30591189e0a38a668c47007c310c57509d2187e28f85628c3b048c13f823c8c370ac44b482f712a918660b6816f009204722dcc0bd087d0e2619181250b7208f200fc01f071116e613f89d6803f0ac400f85b90c2b139c23c43a188a60e841b9461188420f822dcc2f70b711836229855a8c0716fc2f8c04d02e104fe00b8027027d0e2627283888ba715841ac45cf8646173a2e1c4510ab5170621083de8b7f05b40b880db0139130e00b802b071d0d0e1e28342873f124c5074389803e1b7a049c5190032024c1c4839e863b170c18e413f823a181a082c07700fa02940598a60819717ac18740a781ce178200fc475003e0e2c1be838501960ac408982cb14ba0b3c26181e50ac6029c08285f08197007c1c5837d089216fc30185f30c7617c200fc475003d00e621084230b59007e00f82b1022607bc167401f8196170401c801f0892118c239843d0dca174c17d86ef0db210d43ad401f80721704306801f027d18363a1810b08e6112428c84470802023422280bd092e10642da413f8a32287c224821309b2170401c89b70af21d0c08582fb0be6258c09f85650dda1aec37786eb0daa148c1458910827f11c409f812d01760cc44ba460788220c44302c18b02d9180e2bc88388bfb0c44189807b0bd517de03c807b062517ce05280af036e297a2f8c5eb005a17be0a185aa814f29740b9816d14b2050c053802c8bd70af415f802c8ba715e419185d302c6173a2e9c60d06ad173e189807b0b9d0fce4b183e107e611c22d0c32306a904fe09f8167025a1854200441182da05c406d81b6873f10442004039856e0cb41878039047a12a42d04039865a0adc187803904fe11b41cf40cb8926032a2e7c579064625d418985cb84fe15b22e4c373005900e615b832d00720ba22e0c51313a116fe15e84a90ab5007e2aa801e8b770adc19683108b5b15d42b5401f870a118c28c801f0aae12a41b885ab07ca03cc05e84170b5a053a2dbc163029d16d609684708b6312bc2ad403980720c3a2d7c387080516b603e8409005a0d8c201816708c516ae18a831104fa08f22d3c515142d168615b865e8b3b01441c845998a2e27422cac44b0b23014c0278462845708ac11e40558a2e0152115c4a90455163e013823c8b0715842b7404b809602822c0c04b013515461b884b48a9f11640a584868a930cb42b744f986d2107c1ef44f1834a1c8a24dc1eb04bd07061b181c088ff061c0c5831288830c3c0c8814e885f105c222442d834a068434d441187ca105c20141a983521aa2204c3871429101e2ba856e8003000432a43f3817a04b21e4c0270052090c05f83e4861702ec05e830a878f009c0e640b98702149200fc01f01710ebe229802c817302e41f2439f865a15ca1a5c1b702dd0d262bc856a868713e42fb847e8617090c01583e485ff0b8c07cc18f01f2053a163c0e708890a3e191874e84f7108c53283e4837f0a6c0df426f805a0afc12dc4550ab5095e22a812908e108ae0e184c484530a6c13241ff871207660fb84c480ab0a8c02a41c9877e11120e0c1eb098906fe0f582648353068c345419f839209ec1214185853a09920c1c1ed137d05e6078860282ef0324115400b8a22002a01dc03b058d) (ReplayFast.packedGroup 6 0x235e05480bd0889205e46b88170492236a187c323061d25060ca812c833315b40cc856e927702ac05d81b0927304b40c488c48caf03a422243558af228ba175c657064a0bac1aa493785da177a499c559089a113c1a08a0a925307ac435477f86661dfa181c1370605054e0a9815101f203fc01480bd075a11c22eac19302a10c0e18d85d50605249e2968a02923b062c0af491b8c5600b4259865e922f14b4277491388460f72488c07704b9018e031825c921b04a4080490b83b607a4016430386360c0a484c20f033e0972136c26d08c5241e329890588da27f44d640b788a2124c05b8083142227f423886530a5a13e247ec527016d23d62ac80d691df125c52648a38bee25d2207c0f1081d07f613881fc84e703a4139443b854610ea3d1c50b0f45198628b8660913b05a444e418f82c6228a0aac18f02a90fde06f83f682470cbc091449188a212420bcc01502f10dae1b0836b08c5003e06d800e8b1b013c2c648e5890625421cec39d12491bb6088810b00bd1b9e37684e50dcd238617888c691a70a9c0d68358918f15e446347ff877200fa17fc5bb056e0cb417f44a38946032224dc51b0536126a2c9c519079e0dec2004273883a09ca1ecc49107b203040a0c495028101fe03f85930ffd234611c81d28b3f088c140c28104110bbe17789e482c304dc0d0831b02c2167c181455d8aba158a440c3251101231e1aa856e91870c8c1aa828e8a8b14342a2476f8af21dba43ec49308a2286a437c2a706b11fb61df843c8b93044423085c88c7f1d9c202877284f715ec13d43558af20d541a981990ad90196032863e8fd71fb41f587ea80ff01fc2c9886f049a21f2460c017004e046245fc0ab13b522ee087810900bd22e602889ca916f093412488d2916b26bc2b7440f92ee057c09643af882e0f72035c3b300d50d7e2078a4a80d701ac1af41b5814a02bc0da40f781ee0eba456c2f7147522a650981f510d52296079814e914703cc0c3814e913b036c44dc04901352266293878e912b141c131842314d9224e015823b048209fc00848918f9a243c1db890a911f144411a82629117043c5134387870e118a444c1e70829221628e826491030abc3d382eb134e0d4a43fc499038121e60148019022d21de444885302621f7a171c2e308e121d60c981cc90e712ac25284ee90e303a44a6486b8a361312434c511046a141a432c3d313c1218e0f98115059d21860d0828b117e230427988ba90bf00b44a183888b6f0fec20080df01310f1e0c383c70cda03cc2db439b81e60e6a039c0eb05a601ca42ec04d0cd118d62a1897281a300dc1db80d08a8b12942624469825a11a431a41c981ce151420e81c890b71444132480f8692290a0fec2d303f9151e188824284e7151c22240d7839e090a001c0d704e60ed40014801811605ca3fec449101d168e28b829f104905660ac85a288cf119c2ad45938b26092c12388008b271ff41248870880b15dc0af40d181a2164c1f484048f671ecc13141498292027a42cc31503220c3a0a6c0fd029920760898a5c900f146442c4649844e01f403b807b00f2020440e8807078a04dc3244859870a1d7a0dfc51b037d1f1603b807b139d1ece00980230f65171603b807b0b891ece14f81fa8baf1ec42eb476b80fa01ec53847698a3204141c0875e8ecb1da43d98765048e1daa3d9c24904961eca2f6c2f90bd91e563ca878a8bdb01dc03d85f706fe0a6c2f6856104c11ec603d807914591da63b487b1049a1f12424ca3313d20ffa423c02b00520b02209c3850826032241fc02d029617f241cc07b00fa271a0ecc51b0716076241bc235001620c613180dd81ba026a416c4a903c60322412c1e704bd171e2e3856a87ef0fdc50248198412088a409c0e504c90c7624b89e68147035c051420184e20b4c18e8200901f11c423984249013195c0cc80b4900b06341474803895614b428147f3811609923b7c32306a515fe26f847883af012405041bd81c206c20ccc4270edd057e24c856e80bb064c0cc405988a20dba02bc05700b201743c94035819e099c0de8035048e0a342bf81d681b3157c1dd89a88083010406c415982be1fcc0ac441585da27920afc15f02b1000e20a8002827f04fc29b47f584fe090a19dc94106360cea0bbc5790ece15ba0acc80f02b220220aec15d02ed1fce0ae88a28fe3009c08b47ef8bde045a3edc1cf04751f5e0e7896484db00543eb40a384da028a3ebc02907211f4e01580290582184a3e4c411031205b23e3c56104bd1f0653a82228877145c12f4405880a10ea3dcc1130bbd1ede09c84708f6b15ac24987ad88420f723d5c1ef0f4d1ea61ed84848f4f0bac4f245a9854615f41ab45a580a619a2206c49313fd08de11b822d000d0e6e0b3814e820f16a42d2810686bf10341af839a847f08fc11d81d10a010fc606f841707e2026c00c83dc8f47149c281479f8a2e256a3cec4ab0b0d0f7e27e83de8f2f114424984708f230eec231478f8aee15b22c3c511141101ce0dd858700e516862bc85a08f13025c4fd41ff8a3a07fa064c519143d00ee064803a850b15d4142413b818a04ea3c3c05112d60462142c2850ad51e16021806c8eff14d42b6438f80a20e3a3bbc2b50595048e2b6827f02460c4c07e814e867f0a2c19f47738a5228323b7c27914a11d9e19483270181)) (q (ReplayFast.packedGroup 6 0x2202037c07100dd0c1e183863e871311341c443d988ba1722039c8950a05016e02d8072827700c409d41238176048a035c45107b100de01b806a8bef17dc41f46b38a2220da100c18104011aa631988a8819717dc06546418c8227f233dc6a90cf6069c359417982f20b92405c0511399026e483829b05e611dc0f384df09c227341798477022a241c14d89470135188e40e8622830b14740478184832f065c23c45d3822a07ca270c04900862424111409b8536202c17981e70c3604542708909033e026c06d85d3104927fe2ab89ff0c6d280613282630526090a4a3c1e7128e067c27047b78ab20b0c3db44e19476079c1118a7500da138405588f488bf156c309845f071d271602f89c493ff0ea426b49b3891a114423f49ad855e0bb410382e502520af41a048db91b60d0245cc1ed00a20b423dbc38907491e3e40e85cb06f225ba3b9c9a706820b423b6c2b1139622e40f68a26874b0acc4d383870c6d0cbe198832f1365065e1d28451032d1cbe4eb86c9892e1d9a0fcc323027d074e10181d283cb044c3b6846303f20792187c41b083a15aa0e9c23103a5065e24987b7135906562aa85570202065c0ca856e860b1acc3648735060a1cba14cc31d061e02a40d6829882bf15dc0af87730f1d27ee4e38493116927762aa89dd1375252615f8948823f0c240c8811f05950e0e1c183770c6d172e4fe81ed03ba27ea2dac9c708a2172c2da49fd85920b44087863693f718ec31b82ca878f0acc1e345818b02097a1fbc3f704c9250e06d826083cb07944a149f986fa0acc4d3414d8892121424589c3092a05324f7c52f07b9194e24986528a570ccc295878e93d307bc20a49e783e2077c01649e5894e12a44d349df81e60c424eec10b08c5186625286188b03160413049db871626ea4e8c9710bdd273e2248470938f11440a0423f847e14124e2c9430ab5066e095819a9387112c2ad49bf8092099216fc55905be11c24d3c115021a00b246dc14511b514ce29a85330181258e204810b00592586085895c91770bcc33682b112c207740f6890701ee258c23f88bb09560434499496381ee156a49bc45308fd24ce158896105e607b44b4866d123f03cc08c490785620bcc51d48278956197a411c81d1265202e17984768faf073c1204749856e064c18845498a9211b44d3450b834a1206040874886df15dc293850b06de2262227c527089222641a487d709010dbe1b78480827f04fc2b641f3889211fa0f0c4630cc6113c22681f303c200b23f0c493120d1dd6149829d01810fbe296857287db02b405e81ae87d7125c06043478af20d1c0cc43e987da0fbc1f583e910450fbe48f83ef104d1dc63b8880b07d20fbc3ba43ed905224ac1f689208fa71f840b8466b8cd6057c0e647118cd60d5a205c7d307210a162ba85ad050a102c45a470b8e2211d438547c9815229623b7c1390f91181608989368b430644302440b817a14da1e3c8c1059d0c3e18e840a82930c8c179830f0ede16840a482a703610c3e191809f061e0ac4179876f0b4228ec14b83c6800300044b1495d80022572406c00110191166000845888af000422b48c38002230a48dc00112351636000858c92670004499419980020662485c00112151bb600086ec87b300041ec48c78002231a2e4c0010b9122a600088a881ef000407b405f8002017a23fc00108fd22ee00088ba8817000420549978002265a42ec00110b9169600085a490bf000442f46518002194241fc001107d26ee0008a1284df00041374809800220220bbc00102ed032e00080ca8ecf00043b3477380021dca248c0010921050e00081428cd3000433446418002190231bc0010c6d188e00086228c3b000430e462b800218aa14cc00105310d0600083408bd700042f545fd800217f24dbc00114a126ce0008a48852b000414a49b18002281a0c1c0010305030600080c0805b000401649438002250a4d7c5770a4e08d4240856a934f0ac41968a3693470ac4198805d080d2686258860c92cb147451c47a38aae0acc44c89650f4509f612187f504fa15b24cdc57512892386000832511c126562bc89448fd7147404b826286df09f411f836f0fad12064ee87eb0f450bae00082ea86df0dbc24089de9323065445a4509895614b428448fd8aee23f23d4c00108ae1ea4016498b92fe156a4c4c2bf0562045a4bfc00113651e76296879c8a2b000428a497d800207741a084b108b11fae25887ac894314442b1433d867a128206ac00101aa28641188456819b12ac29680cd0a051f8639381728c770004087863a8ee31fac3b847dd876623ca3bdc57906b1198e33182ce8edb044c3318a0a82ff1dec3cd876d0fb21f740bf87e092eb0ecc466430f85620c3a4b9c11308c5221610b8a268cc7156423145dd812e2212000c0010bba198a000c4730bba00024b7c11308c61564165496d895614b426b4665835a19924b1c55908ae08e418a45f180a217c2461c3230bee230a406c767118d1f6e280850704fe1f6a31fc27d11e9107e05f8074880b0cd4202440b8c7e1d9c3c740a38816028a02cc41f00b101d61a4833680df01bc03a880c89031204210836e92bb250c23144598ab6115e22c84570059161e43484230b0d25462528928929f144425982330a050f7e21183de9293052c46dc45902010c260c883090299) (q (ReplayFast.packedGroup 6 0xb4423c82a70ab20d1c13d898d00671b24238400385e600d423a80030f4e0abc0194003806a13a401a857b08ea000c01b8069130a251449987e080d300d427282f3006a15ec23a80370006259404d88b910161db40ee821304760a441a98069033a24ec18c85370692123c37b86c501460c042ec85fb093e1c9439b87350a460c12051c2270e51026e1798035006e000c20383270652026c1488069110226c41fe8a330145026e2eb857b054e084c06082d10592125c4778987151d00de26e80358006169c01b803513d213ba04cc50f020a25fa01bc0350f561e9c33789ac806b11e401a80030b4e112417985d70b9a00240868057006e163416289ec80af0ea406840358006169c01a8057006f1724277403580060bcc2eb85cd0012043408a85a7089213642a4847f01a222a415982c506e60f4404d8241006e083c385830f067215e404c80350d9900de2eb8036806706e41b3400380e2000c019814902ba15ec179846b08de11d421e84e509ba084c0f381ed071a28cc1488353009625641d6802913da0464184870b0eb605fc13f877d109d0576179846b08ea0b444e68019007e0d220a4c03308ea000c21e84e5071a028e1798616806711e40198213014600cc15385d705e60b4416481150c6e049e1d3880c814711e4051803300060bcc22482a7052e175c10984ef12aa0b441648895022a155c2a286370da60fcc1ea8905018212544e740a385e6028c2eb83a908f20346454865f056a0acc3b940a38006028c21e82f309b20e3430b40a38066084c1798003087a0b4423084d90c2d015e0f784ee806711e400182f30066049c02b84ee80d325643bd405785a207b42eb820d059600de4638637056a250434e403380060bcc01982b3058a088c01b828106a2082201bc00300660bcc08a85d70c6e10f426c83a90e1611841ce4033821a04542eb897903e613ba001c4e90552000a00dc8b900c9000e2be82f306a60d640c581b1014a0bac001400d91e623e401b88f6800711e42be82f306a60d640c581b1014a2564307893b13620ce432e806911720f242de8399146a285c168866d059603b43858a4f023e019426d8057001a1504051803301a21d6c17a80030ba20ed400d817b115d03463ad83b5110d028e03780d10fc61d6c3cd80a30f9903463bc878d0f2a1d843c1815d0f1501a623c84490afa0bcc1a98069039614fa034c2f30afa0d4c0a4811f08f20d640c5893b0106197422481b1014a256430789b10a720ce427182230e1607b40e381e70726113c1f9839d08d627b4162817f00d20344475406980661d6c448884f04d21df4034417f82fe1d6a32ec9b50eee04b21f9c3f300520f8a27fc9a908f21edc16743c988c21e1a1d8c3f504c213fc1e4412f825e0ec41d983b7126904be49887e5076a24ba083c4f30e1e1894097865c81d7096c49b802c803703ac083801a8e1f04c438787928f030edc1da89148cbb19743c0479390820ecc421470f826a04cc41983b3106900d63b2870f076e0ed448a8903006a237a387c7650caa048401a88168d3b27fc1d48569139d0e9640e811307491a3e200808d088910d638a8709086a1c3a226c559089a269c16743b18fce0ec43f44433917201f41b18392814705ec051427f84fe1a74219868e85eb0bd43dd45d1876a000c09888868a7f136c14040d191ce23b406887ba89e714fc27985d08d231ec41bf4617873a1c2a2e8c6170f250d4649d8350872718dc3ec427f886210dc348400390a2212c001885484770e341c983630a1e004401484b10a0e09fc11d42298a2208a211dc23b023219b2221c57b09ba110a17ac8e9076a23b2148c2f50af60d62067c051072501a606782910ba201a23a3c7470f791f0e014801902311efe4e682d088b31ec415884588833106432b47bd8f861ef41d887be8e8f1d1c1db83b511e11d1e3ee88f6806700cc01887468b3f1f3c1d887d089e70edc1d988968887167c1a944398ff21fdc27987ca8133263c4378098873b0e7422184390fbd173623083a586f20e92203c57b05ea09ec203835301ca1732454c557095a12bc3ecc9a705950c3e2bc830f0fb11c8621887208fb3195c163835888872a241d887d8883f039c22141b985920b2c02781b884f309e429b41c9929a11140e4841e912b13044fc82c89103256416345f58bea118421641f58bea07d4405c80b05a11ca62728728907f26ec41dc62b0cbd1946403838513b9017e522805f0ca120de2ee87eb04ea035a3f9c40d01060f3c0a2802c8f8b0e7c4fd4283850615b2209c413070a20b40fb895c8f6701ec03b82628d170acc18346638a2e01ec03b87b304c10a563e282950fe60302183c7f5060e15b230ec68b0cc60e2c30e442d8c6607d42168a290d160e2c31b4315862a216445243a5874a0b2a411c96f103a0df432047178e2e10d439147c186fa18da3a4c41301921c06088810b13751aa620980c90222042c40389ba8cf7149433485f8854b145c05582a511ea097a31fc9d102310fae24c83ea8b170a7c28b858a8a8f22fc4d843178a8e0c5a311c82312e507960f781e48b17097c132858b0f811726064880713ca104a216c6470d5221ac2ab8862835319ec21681a90e01135647784d4874b15641d2432b86561d222a4c7b1117511762ba854881ab20ec06a41e58c4620740f240718af2) (ReplayFast.packedGroup 6 0x2704179408785ee021c0a0808705ee11e2043c2ed00160b0c00082f7006e044c08681150892156c23984ef010e26ec0578986810f040c277865313760744219400b8002085c513800b0aee021c2d1868b059d021e005808705ee13ac23c4087801613ac1768577042e0b3c15a80ef0ca60bb40058577042e000416782b501de289c110821d05ee00dc33580870c06188a077c9e3080d021e2bb8239063a138c275870b054e021c346831b0349021e0d984e309d61c2c0b080870142041c00c80ee854f15dc11c870b0c8a158c2a0856d063205840d2c68d0d3e19f434981a508620cf20b0c1b302c20c0211cc53b130215b20b0c7330d6e1be437986cd054e05820c9c7330d6e1be418186f280170bdc0058039042e0b3c2ac82f7085a1e44277400b842e0bdc00582cf056a0ddc01c414189ce1cb2068c337027d02c645a818b0add002e17b800b00731854396400b842e289c1b98037036600041768217059e156451387d705ee08741f9800b0c3a0e92005c0b1016618c4317864f0c7219c433a853710c1000610e80010b8a0ab4119800b00720b0c19440398002166417b84348017000410e85c5055a08cc005836f05ee1cb410e8001001617141a3400b8002166410b8001059e00e42ac821d0016171417b80d1089a08e2068c42d070628aa01cc21700020b3c2ab821d10b6144417b80390282034439641418a4e15dc2a983f10a01034617b83a50073000417b84e7085a11e2000c21703260504161830f0f6200e4445810912fe000201cc2ed02820b0c18780d10f62064c10b82f7060a0f1c1b788fd09de114401c436f838a139c1db8786861f05041618193006e0c3c08781090be625fc2e1430f86ce064c17b83b909de11441ea43058c8e0454187430186021b020a0c193042e0bb417b8a27059e156415a87a3060a05041bb812d089a13bc01cc49300710c1610b8a27059e1e8c2ac819305ee0ee411cc3d509dd064e108821703261ec41588a270472222c084897f11a20ca211cc2170326289c15882f7062a08e418287c306de1cb2182ca2705621ec4182436f838a139c1c7419385ee110c1b782c30226043c0c9872c889b0bdc30a426994ba09a21bbc1e506ee13ba221c2ed05ee00dc1dc836f020610cc1a3872c86df0bdc1b78435877213bc3968217059e15643c843b9838a139c25283b9042e139c41c82f70c3a11e2219c6310c5e1934321864f02c2199a180c6ab0df60c04240442f8d821afc33f86bd0d4a0584363440785b615ba0c9c1c509ce27aa0c8c1510322064c2b7431b8d120c6c3424059924e12ac296821109ae252c02c849307de203c24343fd8d66012444743d58926241401c43c98a2206242838503003227ba1e0c9d50ad50e0e1c184ee87730b0c22f43b786fa269a1dac2990cbd05fe02884a51072130c4b580f702fd0d96252850d107219041b183650fb50b86199820505c10e9623984ee861f29a418743a3891a1fca0dcc0370be606e21a3c449058604341a34399809a09020a2c1450ca60dde40e862302260ddc1c18341059d0c2618483ee86e711cc3f043678aee149c47e836686df15dc293836786de15aa1a8c21109ad0d2e2bb8a34868f04544c54001828e00042ad4329934218ea0bdc17b0602069c35a412f81b204ba0e8c31503a20c9e2d5823d11490c3e4bf89c2860b191c08a844d13150c06346817b0d550bd631282f38e9a0edc4ba423d817608f442c421b8e261c241e2870c80c7086c03141d3895e074a101c7b10c7612ac10140cf88c2033a175ca3313721402156c51110490a9e03f81310ec9080e10188d082c7058c33e40cf8f86033a14cc38b0f810a4609c846d00c109fe37c82270d9909ee2178400848309043e94269856a1f4c04d85bf0483027405481cc847f01043a741c989b6072211dc1cd069507260f384eb0b1507160f785448373172c0cec4b1112601c20aec15d025a1f240b941899062097a0c1c93d086905fe2a2850d0cd21f6a0bdc1a303421c0a051c0bb0152028a0b1c69f034a1a320aec1890cb905261f486ad0dea1bc438c81610df500d601a8a7501c602ac00d409b856218dc449809a824f0eb42128a33017e08fa068c139131a0c42051c2ad103100de00184ed006e07bc239872c8137155c31b807187a22782034c34f02dd00de00183c100060bcc16487a70bae0acc01b822309be0a04463403785e61e9c00182d10592175c1538559118e263401b4039877211c201bc80d0746125c2384035808a01b402182d080070bcc00140338a26131200dc25d04ca144406b40038006086400182d1133e087c3bd400380e2175c00d800305e6172c0f3829b0056186c034401b8036139400182f30036208c23c401b85e6000c00d86910531006e01a869100060bcc00d82cb059204240878037000e25fc019810f0522156c0b181c501ed00de00182f300360b2c087811302120b2401a8691006615ec1488353139606ac0d68169039228e40c1845314ca156c1fe84b10a3d00ce27789370b95006e01b8559006a1a4400182f30b9611e42bd829106a606ac0d6865d0072006c01940398af6155c2ac880d007223bc1b94069888611e201bc2b305620ad4348800305e6044c4b78433074a006c3018139139e064c20681cc806b084c17980030d2227f4153812705e6000c16486910c36))))) (q (q (q (ReplayFast.packedGroup 6 0x124c228829108e20eac5158a1108e6020c246821709fe0b3c18480ec80bb000402e82c30afe040c00080370892043408a81130b6210cc4e2405d80ba15fc000405d800200dc02e81e7059e191c057881d0c461dbc3e9808b0122026c0328535010d02be00084d9006e002a051c04d08c5026e0f382cf000208444ff405d842e00dc020847300162074311864709fe1f4c1cc860280831364000403591b60b3a002c04d1401000601b804105ee00142f985cb00020ac430688ad0069000602082f7000a00dc00085f30b96017444481b905de0abc27484e509da1c2c170861313da083410c82e508da16b429b841d0739017602082f7000a00dc00085f30b960064014802b09d2139427685750e160e8c2b18985050a126423580d101562534036810904750016020809b08ba026c02082b10f620bdc4aa81dd0cda07b407b855b014622b427484e5000200dc276857513461c2c10c876d09aa261c02e8471000a123c18c86fd073a10ac391849d0bfe178c0d4872b067e1b12051c4750081026e02082f709ca11d404d80a311120abc05781ed041a05e408c40af882a028e0208475013613942ba8001014607b44c2863e814701042ba8001128a010417b8475013623042ba84e909ca00dc05181490c7d028e02082f708ea026c4608575015e1f0c27284ed019e00dc38584e90002143c09380d90086028c11188b510e20e7206cc04105ee1efa04dc04105ee177c02082f7006e06cc23a84e509d2047c10c809b050a11b434d86948137047c0f6804105ee11dc2ba84ed09d2000401b850f033a21f40c881050682026c22a80d90ab5047e518804082130fe41ce41018caa1e042cf408787d6273a02ec2b10f62040402e81dd068205fc0b0405d8562289c1e387c3010e064a002c2b110fa0c54287809f01e6053c48f805d12f601442b98005080102360468400808301044e9800081cb03041f583350335010607280410e5903961d28041800207bc020408788a227d2020c5c90c2900d625880068003021c0008035056228ec3d885cb1342001a01ac041010e000401b80e51112079c51d81c90ab20acc08484ed0aea00d405782230ac60964149813f066e09dc3a04109810e000407281e70c360504043800101ca079c08440e5808203942728620821f029403640e5810e03944f486050e59039607281ef0e5a03940f681ef010e0004089896f020e180c0ae81450481042630d84788083000402081c906cd010602081e70a221574072c0870002186c01c4041810e00040f281c5023e043c08481f509da1fb41c6870b00820abc20a89a103ba086407240418002021c0e281f509da1c2c0f2838d0fda047c084810f00820774162821913420396539839c808307d42ba8087023e042401b87c50cd60004276810f05920acc05780e50ac601040b740e5923a06dc0728957044507d60f28001010e0714396411f8002021c16582d105660ad40f6811f14ba124c3d441c586ca07120f2c08700021ee4089896f03ca041c08f860302ba05120e4c889039101060208a3f0445047e16582d103da09a2043c001010e25540f6811f03de19b40fa863f092607b415887b10a9e25f20fac11f0002021c4aa81ed03ba0ac43d8839302ff2994206411f8002021c4aa81dd0f6219b40f680f7056228ec193831503de26842ad839309f605fa043c001010e28ec2ac811f07aa1f8208fc001010e28ec159811f03ea15dc18385a283eb047c000808714760acc2ac847703ce222401b820903ea09b42768575015e18fc01a822300260a4c14e813f07d60cdc2d680bd04f109b60438001041207d4396420988ea17d41d2411f810e144444480011476155c0f383c9045e00dc1408283023e05fe2ae872c823f00040fa4087800200dc0438577063a0d9c0bf849308a215bc08f848909f226741b884710cb226420bfc08706ce13a4271826c810f021c2ba84e502fe187a0a4c0430291021e10480870e590826273808708f1052605780a3044622d424b82790bd215b2043c47302fe0dcc1048001010e0abc32f826d03de129c25489a71441021e21e837302fe00041368209089200dc0f7827f021a04544dd83b503ae040c1f98149010d09fe166829908c505fe000828302fe09fc276872c84ff00dc0d98001050605fc21e872b04fe1c5c3aa417f83de139c0e2817f05a10a0e141847507490a0e25281c510720ed2140c5770a4e0f0444c427f8dfa13c4357426d8e3a1cf437c86b70e6609b409b834284db09fc39e423d8aaa12c41c88462810f06cc04342098ce218c432686390cb6192433341d187d6171a0d2c4f90b6906560e8865f032723041934161847a001c4b48101029d041e224847304d9040622a82aa81b30654080846d116902c65358a80815f08241408282810f1a3433f86930cfa142c34f407f944e25241a0400b8e0a06a40c940018016000403f82f70e5a002c000844d00ff16640868115058611242ad807f05ee0e9203fc6331375000600582c3042e0bdc04384eb0002282c23c4001810e0bb418e84e309d61c2c0058577081e000417b82c30206088410e8217006e075c057838d078e1f0c25a83ad0ab611441938239085e1a5c3b2807f0aee04cc4e0846501620bca057c70b0aee103c08184490ca606cc2ad81d1047210bc350876500fe15dc09980d909aa) (ReplayFast.packedGroup 6 0x1294259882700021444224846300a6085443e813d02a606740168663013104f62248463012e05ac51e885f027a16144f8823d07fd09e62398119015a197c25884a5104e144422487b304f2262c0ce87450722067c43e8153147a177409e89f084f302b432f844908c6144423a8473009a09e41324119904e197c252847508e6144450b84ee815b197c00080ad023211cc23a8279853e21ca0bdc02d0be6045a08cc4490b8a262c088817a815b11cc25081190ace197c25888270a22095c0568058823304a44d240ad80f6197c2588257104e11cc1d680ad08ea0464439417b8a22171443c858d137e045a0b1c17b02c5046e0008461023509de25386d284e30004137c39d0dad096e47a82608127063404941fd81f6096a013c027002a25c4137418184e20604169832103f909d610b82e684db00043774269842e15120f0c87b0992225a0c3c81d03c105960c3816507d9096634484e50d0d07ee00082fa82330c7408c4187830e07ea0f2c51103c906be0c581ae81cf039c314423d8a3a0ec203fc51100fd0856252823c82a717540a94063842a018a120c0df0b72265a062c6e508ea0312118c7fd0407211c4d041ff8d9e148c36841fb82ca151a0d0c68109ca1a0a0a4c6b90d620f14356405d80ba1a8a0a3c0010dad03fe25384c480e707ac03940cd809203cc0b381168047008c03d801300fa07ec2888506818b000436d40b988f60f92053c001022d024e21380c080eb02a405580a50bd618ac03a4079818a029c51e89f701e6033403c80970126078c1bd85930f122994186830b0f31024e27180a7147a27dc07980cd00f203fc04989bb10d60dec0168231017103fe2ee8275014e27dc51e80f3019a051c22880d68173073405480bd06160962053c0b9094a029c2f780cd819a12940ff883903c605e401640cd86f60682053c4e3014e025c0b88187017220e425281ff01a603343e9879901fe156a05cc4e304061da453782691336029c1f28241029202e423c41498406139c10540a7812e146c015802900320dec33d80a702920712134c5f901ce09662fc8789070211120f0c11303c104962b0808b10262002062c1eb0fd5021600086ea806300c4062835f024a0212125c0170fe107de41c88e0815f0fa432d40738a36129406982350a8a01cc43280ae821f004c08741e383ee078c016400580a60012121c07700fa0ffa120c0970b26112c209882d12c508ee2a58656845b139438541e5845e098a0b9c17303ca05c2105ca6f058d082605589d8826321143d7813110d9080e14d81eb0bb907d6105826083db07b40f7c51b0a8a28020f6c51b0952078c26241e7928616020f2c18713e10776485825c833b0aec0ce41db843213120e9c24b11f5031e10780c683a3276c08141c98972040a0e2c27b087906e615d8752835f04ac0c682e2835329941f141a38d9619fc0d186a4834b04442f8846283430f443c4418383061cec3908714833f0adc1968982833b1154486419b80f601dc1304197812203aa063c32d018d065603d89108327097c0cf822282ff143c1bc83d107f505e611987ea82c30f44016415d83b607a44b0890a82ab11240e8414b8af21cbc2b5414987760efc292401d92ee00740b6408f8a1e08d44478095011e01c403b85eb019621641978037079a141202ac43b00aa19820a2c029029d026e04d8a008283081c25a4071896201c209fc04f09c1016e08583d8807b00f402d4137857e277a02bc497069101562bc8323045a16a440289b10a52015c02a4127846a1acc05783fd002a006451581270aae110450e412790d2161c1ee41078b861144083411f892e1dd208cc52b080a030204dc0490135045641c8545094a0e2c1be883a82130cb42fb82fe820f0b7423841038aaa1c0423140f78af204fa076c38b06fa20fa075c01502221f4a071c0eb005a15641d4847081b3038c13240d18a360992067c493051d01ce11a8072819b0f4c4328233005a115c24580fd0ab502be359804d111d026e0c4889b0156090a043c08b07d501fe119807280cb0ccc143405d8d320f143494059946610942824057883a106c2b840418df61c1c1e286fe806f14c429780c0806b103424981a4803f145c14a400b839e09f2000c00100161ec401a800109ba002c15887b100020af400f8041006e079c0e9863b144d00de000800b05620af400f8041006e289c1018006806f002c3d882170b95007e041800b0562114424980010f6204e40a580370ba6007a020c00100160ac415e87b10082015c0f381d3134e15fa02bc00b0562000415e87b1032a12ac29685ef0a2a119c1a840418016221433640378016289c0f681dd0f62000422c84ad00fd002e00084dd001600dc2468040806f000400582af006e0bb415e80570be6172a02bc00b05da0abc000820705ca05540958889006e010403d807d014a18c431c864d0c9e18bc3338509035e068409b88a10ce101060008035855e0bb410382e5057a04a428a400b800200d4005857f0926123400080570522273a005c0010afe00dc02c81130082002a02cc0010afe00d40208477006e002c3c78623020e22e41208602806b000402e8451091a00d416182bd0b62269c0cb4035800215fc02e8493091a1144000803714562844148836308e20eac03280350f8a1edc2b080ed00b20332032c00100ba)) (q (ReplayFast.packedGroup 6 0x11c2b382e8808f001400f865f06da273c532802b0046000443c804706560134313839b0b7501361078264808f08143d980871401007e3d98009000a1124094801f00a2184c1c8802d039e1fac08d401f825604a4004800500461124023811108da013400f89c301aa26cc24280610aa223fc0e78262809b14943c485dd082e08ea00fc04702220364236846f003e0874094804702221124237846d01b2007c16d81870f66002423a80050046097c13280cd0622017c02680d6803f04ac09487b3001211d400280230892017c2b181a909de15342a1829f08521f1c0c98237003d011e0048475000a011c43186e8808f04a40534009800a146c32f84a7001207ac3d98047025220fc02d8049043a034202dc1eb0a361ecc023812901da1d12023c00503d600240118449072a084410e82e90f8e0ccc19680d68013139c002865f0952146c011844903d600241c584630092280406380d08013001432f84a70a3607ac3d9883f03720364011820f00110096206805d1255002628d81eb0f66129c254819303920422002c557001224a423a84730009003e0ad8148800b00242248463000a008c00782af056e0ae415d8009004a13e4023813f00920a7c20c83e90db1001615782b90576003c0028557022e297c237846b01c6014e2cc84ee804b14743af80250e8a00b408b83690f11011e10e8217032a0b5400782b70046011c152815e808f13bc268846b0ae5003e00482bb05720adc2ab80230892011c00782d905ae087410b8a8f032a014c28b846309de135c3fa825d009200b436984930c21014e22482d705720adc2ab802304be035c3fa84d7009b14ac27740478012001415d82b9056e0abc2ab8023089214743af80250e8a00b408b86d313ee0f3c0ce400f80120aec15b82af0aae008c224800f0a2e0a7c0238a75032629d4331890b0da6185c1048240808f0a7c28b8046801f002415c82b70aae008c224843d09de081c26b87f5001e013423182b9056e008c2ab84ef040e135c3fa800505760abc224811714be05bc02d819d0906108c4e381070eea160c130404d80120aec15780130032077410f826e801f002421e8a750c2d002600782bb00ee03b41578008808f098429580d6801f0ae415b847500460abc00781eb055e1ba2007ca010a361ba2004c4750dd1001615c82b70046003c009800900a60134002856104fa247412e89f303310026007847508e6002415b800f002611243a2804f022206cc49d8809003500260248008804b112428e8095070e013c500400f808e1cfc007804700f6145c0128a6f0046112404582bb0572155c2b5856f0a6e2724071408b8572009402381b3001e251453782bb056e155c011818d1362124c1f087d308d6016a03dc00f0ac5011e470802580f6011c24d800f128a02cc02384f7083e11d40128473072201a603e807705e202ba007c561001e18ac0cd834f008d003e2b0895b0116158415b8023036601a40078169012602ec095818b11ea07d4173400f8366022c2b082b7004611241c4836b033e06bc0078093836e27c4055825a80d30ae40d98561056e008c22480688117158415d82b9056e008c224834d008e00b410b81b300d3280441b889d02ca0dac0cf40478be606d2011c0010132155c15c82bb0046011c04980eb00fa19a4016836907ae11cc23a80690116267c307821704e1022e034804701320ae415d80eb0002008c03e802d06d2045c288844907b606742ab816f04a6140c04589c90ad211c2045c0990aae1444034844901d6011c15c82bb00fa00b41b483db033a0004011811702de094c281808b015a04ac01b40ad815a01a6224804701320aec0008023057203ac03e802d06d2045c288856307b606741eb855701260494281822f00d20b64238811904a226dc0b741198a220462034c06902330464132406984a205bc03481af13e1049603e851109fa266413186730233227404580e481d7008c230804701320ae415d85110aae141c03d802d0da60ea41d0847501d6254427740eb8132155c28886350a01024e28880930a0e01ec016887906f21e22049c07d02c1011e23a80010132008c28885570ff61ba2011c09905760ae415b85570a2211240118019070e01ac0238093029a28ac2ca885d08d6098c0308a5307be15ca049c0470a2202642ab844900460e1c4a5850100321ffa023c02303d2008c22480a3008d024628189130a0d011e0118099056e01ac11481b300461124231804700020e1c04c82b700d611d404884730dae155c0ec80190a22058c04981530a01024e3d683af151e0b64303409181320adc011806b120a1e5a035c0130a22158c04880eb0b2a04940f2806a8047026415d82b9056e155c288844900461ecc01684730e8a19a41b085010a0e08bc06c81190ac6049424887d304a206740b6819f01260d3416f8222833f17940e08410833b0aec15b88750382073208cc09905720aec28880230f6600b43a2836108ea155c334850108e60454000811903661b5c0b1819c8233008c08c419d8a22067406c86070abe054e4938152833b09cc1fb41538c6a13ba06cca7501b201b208cc5110f662382011c0990aae000401184730231008e41c80228233026415c82bb0aae144423a874501da19a428084a10aee245a056c20d04e902660cf827908e60464056865f0962) (ReplayFast.packedGroup 6 0x1b0c11386f4803b1394370401b8492093446a401582a2053c00a8052802f00040d040138db21a9c04086ba801f02c4098400988e600140098511003a0094007895b002e002409c801b02e601ac04b8251042a200c32980908037002400780130a22256c2f98005003a009400084490222042c066817b0b1a08cc1314009801e004c288895b0be6001400e8025000211240d280830036042c0bd858d02f2002200dc0010045005e00780130a22256c2f98005003a00940008449002e00840d28083003600b408580238ede10442f285a107de08c42b9402180261444007895b000a007401280010892008c01084628047044408580cd004605ea010c017001e004c288895b0be6001400e8025000211cc03582150816197c07e82c103c608cc4cc4017801e004c288895b0be6001400e8025089221f42ee8409012e071c0ae802d08c205c407e813d0ab5003e0028013003a009400b800f0b8a00842968827129e00b407a8745002600844138017000a11cc23a801d004a009c00785c5095614b44a7802d03fa03f4041802b0002144450180f5129611ac1f78075036607ec1fa8265008a1a6c0d0402b8a22200c117852d140625b4547820d0f5a06141f54021803a0dcc009800f0b8a005c002834b004a11d4288800108e621cc32f87ef004200b407d874505d6158c54784970aca14041ee838509dd00860098449006a1d12007c005003a004c1a58475000211cc224802b00620dcc01a88730cbe0b0401080130a2211cc32f82eb01f6003c5474035838e12cc03f40318512005c01380050026007401284750a2211cc29688030ed6209c255894f044a093c128802d03fa03f42f781fb0366036434d815904b219e419d8676805711cc0098475069621cc00b800108921fbc231401788e6001400e8013069611d42248001002e0054160802a804f165c00940258002080a00ec0130a22256c00982350f3a14442398005089200744c2887d011e01c41a581c70b22032c02c81050286159c01289ce803b004c00e84730b3211d43ce80d309dd0076009879d08ea11cc0028449024e00744d78027005721cc2ad40278892071c0098557057e24fc43485a508c5009611a80f9143a0c4c15f8331025900761488652802711d4005c0050892002c0098035073e102441b81c70745004e005859902ae11cc0028449002607ec00e8a6f0416009c0c183f3004a24ac10d802b08c624840c7889d133e0d74458882907d21f7c1ce803108d624b2015c4610ede0ef443b40278a3a025c1ff852506f20f9200ec00b0b3211cc00e843d00f2007a00ec00b000a004c0fd859908e6112400e818307e6011c012892b0082069c39c8731078a1c6a00fc0010dd1007651e84610a49004e009800b00560a6c2bc835706b200744ca8a850af20004239800508920d541ab81970816118c085801f0cca009c3b3402b801611cc2cc8a85002606b40d5814b0a6613ba013c0bf02a9004e00585f3150a19ba007c499023d002e0028449009a15e4013800f002e000400a82c10016004c22480a308920a6c2c8825c8027156c2bc800b0032004c00b8051009e01240f7825d096a0a84265814a804f003c00a8013009a15e44a2833908e6001412282fd11860a3c19180ef0926126424b89d703d20a6c09180c1029e01541aa80c30112038421e818303f21364263870b08d6009c028812f09e608042698746804f134c02d88ab10ce229c45981bb0301003e0268579128a0ce4239800508920914007829b00560bf41aa828f0646039c402893b036206f406d82f9092618444eb80c3037e014c01389670bfa01bc15f898906b604b44ad879f04aa060c0fc84d3007a016e02e805b109a1f5441085b31105016e135805b0bb60a3202ec857111a20ac2d987e880b705f418f403d9156219c41e88a7007a22ca013c14f061a00a4265802680a7032c0a28312805701340078579128a1124005802b042e0622015c00508e600040268579128a003c224800b0936102c36b806305f20a6c19c82450a2e118c21e8183022e03d43f7802b09aa131c26581210202052c267826701861d1c146895f0b11003e0268579128a000423980050892230c00580b703220fcc029843d001e24740de805b0a361c2c20584630fde13541ce400f830610f41ac80dd116224ac023800f1051016e48e89ab03cd014e28b82a303ce05d2026c00503f606cc0b18750808f10f40c188c48057274408b40239326099200fc7270e21006e01580098a2212cc1198090800b11cc004800508ea014a002c01b03d2006c0028207003d0016011851d000a07cc121819b0a960412011c449000a291400d81c7001211d41c88463004616344a980a5087e029c03485f28047002423a810d0dd1007e10b81b8803711cc002800908ea006c16786e88037008c00f851d0a2e00242248005148a10f42ce80470cbe158423a870b0efe21fc02684cb073a15b405a821d065a065400d86ed0c16058c17a404d808601b40878a7508fe0a7400d832d026d008e004801f08ea008a023c449000a002400f8475099a008e28b84ee803f002400280230892197c023801f0396050200fc047003e0134002865f0046002425a84490999013600f80050cbe011c0048475095e0eb418e84ee803f007c00282e9137a273a023c0050cbe007c1b689cf0ac6))) (q (q (ReplayFast.packedGroup 5 0xe2c2a283170aae21ac451401988c200144da80f108e611d42a2813908da261c02080a9017a00642ab80c9006621ac325805b00c6248c16182c0803318b425b800514b603c4224862d137601240f689870176298c254813908da010405e8545094e02e44d381d108e602a43c2898d0802138c23a8473030614dc4eb8018800b01ac272800500d60bc4192857900a20d4a008c027120213e41f48020800b01ac00080050022008c021804f00920444036801908560094022401982c606cc271838b0a8a00bc00c802907ce14642d784a3109210040e28085082e02ac074822b0a6e006c01b803d06ea01842f387a50ec61e842cd803a807b22f44658811116e07fa00dc8cf003607fa014c43d0025008e035801107161d12008c06b0022008c0b5844908c600f40e4855a804701ac002800100da00443a180a10051004600280110216008c050806b00da0004014404589c6060a014c4e3087a060c00940238022042c08d806b01e601b400285190b6e136403585190c3200a43ac8257003b108405c8030802301b40358001000a045c2718023100e14643a483850016194400880530386279c26c820d0426013402282770786007402a80250bc2059c4c780e500ca148427a805d04d90156105844511ae037c02a402780e22482008c01100d5008e035806d09c60014224806f1072016425281150a1a246c07681d50fb609a401383690fda060c01180718fbe0184492406f8002045c002800700d6138c002806d0002112421e81830c7a1f5c3ab406d89ce01aa02ec6010c12031402e853c80ab01540b7406b88ea007a02cc01f0a1a002a01cc00b000e143400f400b801600e2008c4730021002e005800112b6016435d86ef018a1b541458017034e11cc02e811c801700040054063887a060c031892a80d30284469809c80cf20a4487824d11b9018e496847d116100de1cb803680c30ecc01b405f80ce00da02ec437006d016e23d83e080ab11ec0e6401d879e0072013c4a5004d002e36f800b00e61ba2009c0130e95006e02a801b1036091c40f401b8036074a02cc4e909c6007a02ac8d5102a092446c405380021b9a028c4d903ee0aa414b80f6809b0e9c1e586d2808f14641bd80fe808b0e1428c8a33074e1a3c223404180c20072018c083003900461c28807020600d40bf801100e2235c018403d86fa0e2c315401d80021b8c000801c806f08b40a3403581920e140f881df12c2279a018c50f006e13f4046401580120052016c1e1113d00ae03b807d015d009e28681da804b146420140158af20a3c2e78323019e001c0918499029e163c00a40239242130446e40218e3e) (ReplayFast.packedGroup 4 0x87c46281bf00ce068a003c85310ee1f7c316813501f624e2001c4e3000e000c49f84bb0cbd000e0018519100e11d4003804f000a044c328800b006a211c306400388ea11cc0068183087a000c0858113000e0014008802b097612fc10c89e70016009c42384668023085c003400d8982001a001c0070022012c23a8473000a10f40c1801300060032008c1eb000f138c00c8473000e172428c83850946011c2a28759139e00440128447019a0072008c473070a14644a6841b01be100405c88e50061001e008800708e611d4002843d0306004e0fd81b302c62312008c4610a8a0054230854508e611d40c1843d0006001c125800d03ae146c04d400d837e004a003c00708c21512003c6a908ea11cc2718005000e07ec21e84e30d52060c3ad400782160444003847508e6138c089800900320dfc4dd8749087a060c23084c50ac2003411c88d300d21e14008400d898a15842718009000a0dfc3a484d90cbe08e44238475010a11cc10e82110442060c21e8053002e00240ab801b007e1ff421385370b8202ac04e875d001a1dc43b286c2801b005c02f800d00c22464471813b105d006e02b87b502960eb421c81ad005a04cc46480611199001e0048006803311d400c801b001200e200dc005003203c409c898d130e027c05d824b022e)) (q (ReplayFast.packedGroup 2 0x12e41c584730e86138c0c1843d000a002c0048603047e04e4003845b001d002e001844908c612f4005845b08e6000c23a800b0892118c25e874309c610f40c184b904420d142f68017001e18b423680fb08d202a405e8176801711d400180170892118c25c84c108e61d0c2718183087a00140038a75077a) (q (ReplayFast.packedGroup 1 0x11d423980030e86138c0c1843d000a112423184c10972005c00581fb0012001c53a83bd043e019c46286cb034e1b02005c4750006005c2248463097a) (ReplayFast.packedGroup 0 0x280030002139436e400580021b7c001c475003e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17249 : (runProg 6 (evenMask 217) (s17249,get4 s17249 0) p17249).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6141 := (m.poolC false [9, 34] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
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
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h76 h84 h94 h107 h108 h110 h112 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u49 := (R u58 (R u57 Z2935 57) 58)
  have u41 := (R u58 (R u57 Z2936 57) 58)
  have u25 := (R u58 (R u57 Z2937 57) 58)
  have u122 := (R u58 Z2965 58)
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u60 := (R u62 (R u58 (R u57 Z2966 57) 58) 62)
  have u50 := (R u62 (R u58 (R u57 Z2970 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2971 57) 58) 62)
  have u26 := (R u62 (R u58 (R u57 Z2972 57) 58) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s17249 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z6906,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z942 u20 20),(R Z1975 u110 110),Z3803⟩,⟨⟨Z267,Z7241,Z267,Z267⟩,(R u71 Z1172 71),Z2332,(R (R (R Z4793 u26 26) u50 50) u76 76)⟩,⟨⟨Z436,(R Z7647 u28 28),Z436,Z436⟩,(R (R (R Z1469 u25 25) u30 30) u61 61),(R Z2766 u125 125),(R (R Z5632 u50 50) u112 112)⟩,⟨(R u7 Z722 7),Z1750,Z3319,Z6743⟩⟩,⟨⟨⟨(R u65 Z28 65),Z6987,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u116 (R u84 Z1016 84) 116),(R u71 Z2018 71),(R Z3982 u76 76)⟩,⟨⟨Z298,Z7295,Z298,Z298⟩,Z1222,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z4892 u50 50) u60 60) u76 76)⟩,⟨⟨Z499,(R Z7743 u28 28),Z499,Z499⟩,(R Z1579 u63 63),Z2825,(R Z5750 u60 60)⟩,⟨Z770,(R u107 Z1793 107),Z3386,Z6779⟩⟩,⟨⟨⟨(R u65 Z62 65),Z7074,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1074,Z2079,Z4358⟩,⟨⟨(R u71 Z333 71),Z7443,(R u71 Z333 71),(R u71 Z333 71)⟩,Z1282,(R u116 Z2602 116),(R Z5245 u60 60)⟩,⟨Z629,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u116 Z2905 116),(R u58 Z5969 58)⟩,⟨(R u65 Z840 65),(R u116 (R u108 Z1864 108) 116),Z3498,Z6812⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z7164,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1126 u94 94),(R u108 Z2177 108),(R Z4578 u42 42)⟩,⟨⟨(R u71 Z365 71),Z7541,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1389 u123 123),(R u116 Z2703 116),(R (R Z5391 u26 26) u50 50)⟩,⟨(R (R Z675 u30 30) u46 46),(R u65 Z1689 65),(R u126 Z3201 126),Z6714⟩,⟨Z895,Z1921,Z3618,(R Z6845 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z6922 u28 28),(R u1 Z14 1),(R u1 Z14 1)⟩,Z969,(R u7 Z1986 7),Z3827⟩,⟨⟨Z285,(R Z7252 u28 28),Z285,Z285⟩,Z1182,(R (R Z2345 u110 110) u125 125),(R (R Z4824 u60 60) u76 76)⟩,⟨⟨Z472,Z7668,Z472,Z472⟩,Z1485,(R Z2771 u125 125),(R Z5661 u60 60)⟩,⟨(R u71 Z736 71),Z1757,Z3326,Z6751⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z6996 u28 28),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1044,Z2024,(R Z4030 u76 76)⟩,⟨⟨(R u71 Z320 71),Z7325,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u84 Z1226 84),(R u121 Z2542 121),(R Z4985 u50 50)⟩,⟨⟨(R u107 Z535 107),(R Z7753 u28 28),(R u107 Z535 107),(R u107 Z535 107)⟩,(R u127 Z1589 127),(R u127 Z2859 127),(R (R Z5775 u42 42) u50 50)⟩,⟨Z780,(R u107 Z1805 107),Z3424,Z6785⟩⟩,⟨⟨⟨(R u65 Z66 65),Z7102,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1079,(R u121 (R u107 Z2112 107) 121),Z4408⟩,⟨⟨(R u7 Z337 7),Z7463,(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R Z1336 u94 94) u122 122),Z2632,(R (R Z5292 u50 50) u112 112)⟩,⟨Z641,Z1642,(R u116 Z2916 116),(R u58 Z6041 58)⟩,⟨(R u65 Z849 65),Z1894,Z3519,Z6822⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z7192 u28 28),(R Z162 u20 20),(R Z162 u20 20)⟩,(R u7 Z1135 7),(R u108 (R u107 Z2219 107) 108),(R Z4662 u112 112)⟩,⟨⟨(R u71 Z370 71),(R Z7590 u28 28),(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1393 u123 123),(R u116 (R u84 Z2710 84) 116),(R (R (R Z5406 u26 26) u50 50) u60 60)⟩,⟨Z689,(R u65 Z1698 65),(R u127 Z3257 127),Z6719⟩,⟨(R u84 Z902 84),Z1925,Z3642,Z6851⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6938,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u116 (R u84 Z1005 84) 116),(R u7 Z1993 7),Z3866⟩,⟨⟨Z290,Z7267,Z290,Z290⟩,(R Z1207 u20 20),(R u107 Z2438 107),(R Z4856 u76 76)⟩,⟨⟨Z484,(R Z7696 u28 28),Z484,Z484⟩,(R (R Z1496 u94 94) u125 125),(R u126 Z2807 126),(R (R Z5696 u50 50) u60 60)⟩,⟨(R u71 Z745 71),Z1761,Z3352,Z6756⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z7043 u28 28),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1054,Z2041,(R Z4116 u60 60)⟩,⟨⟨(R u71 Z325 71),(R Z7357 u28 28),(R u71 Z325 71),(R u71 Z325 71)⟩,(R u121 Z1268 121),(R u121 Z2550 121),(R Z5034 u60 60)⟩,⟨⟨Z548,Z7771,Z548,Z548⟩,(R u127 Z1595 127),(R u127 Z2866 127),(R (R Z5821 u60 60) u112 112)⟩,⟨(R (R Z806 u76 76) u112 112),Z1819,Z3441,Z6794⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z7130 u28 28),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1105,(R u121 (R u107 Z2121 107) 121),(R Z4474 u42 42)⟩,⟨⟨(R u7 Z341 7),Z7494,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1340 u94 94) u122 122),(R u116 Z2645 116),(R Z5310 u60 60)⟩,⟨Z649,(R Z1653 u94 94),Z2924,(R u58 (R Z6309 u28 28) 58)⟩,⟨(R u65 Z856 65),Z1903,Z3547,Z6832⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z7204,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u7 Z1146 7),(R (R u107 Z2241 107) u123 123),(R Z4716 u60 60)⟩,⟨⟨(R u65 Z415 65),Z7605,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u84 Z1425 84),Z2719,(R Z5462 u60 60)⟩,⟨(R (R Z703 u94 94) u110 110),(R u65 Z1704 65),(R u127 (R Z3261 u125 125) 127),Z6723⟩,⟨(R u84 Z906 84),Z1954,Z3663,Z6862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6964,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u116 (R u84 Z1012 84) 116),(R u71 Z2010 71),(R Z3895 u76 76)⟩,⟨⟨Z294,Z7275,Z294,Z294⟩,Z1217,(R u127 (R u107 Z2446 107) 127),(R (R Z4881 u60 60) u76 76)⟩,⟨⟨(R Z488 u76 76),Z7713,(R Z488 u76 76),(R Z488 u76 76)⟩,Z1553,(R u126 Z2815 126),(R Z5730 u60 60)⟩,⟨(R u71 Z751 71),Z1771,Z3373,Z6763⟩⟩,⟨⟨⟨(R u1 Z40 1),Z7050,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1067,Z2048,(R Z4248 u60 60)⟩,⟨⟨(R u71 Z329 71),Z7378,(R u71 Z329 71),(R u71 Z329 71)⟩,(R u121 Z1276 121),(R u116 Z2589 116),(R Z5052 u60 60)⟩,⟨⟨Z620,Z7800,Z620,Z620⟩,Z1606,Z2878,(R (R Z5848 u60 60) u112 112)⟩,⟨(R (R Z810 u76 76) u112 112),(R u116 (R u108 Z1852 108) 116),Z3451,Z6801⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z7145,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1118,(R u121 Z2128 121),Z4542⟩,⟨⟨(R u71 Z361 71),Z7515,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1370,(R u116 (R u84 Z2696 84) 116),(R (R Z5371 u26 26) u60 60)⟩,⟨Z653,(R Z1658 u94 94),(R u121 Z2963 121),(R u58 Z6529 58)⟩,⟨(R (R Z887 u20 20) u50 50),Z1911,Z3595,(R Z6840 u28 28)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z7220,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u71 Z1165 71),(R (R u108 (R Z2294 u76 76) 108) u112 112),(R Z4738 u76 76)⟩,⟨⟨(R u65 Z424 65),Z7618,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u84 Z1438 84),(R (R (R Z2744 u49 49) u54 54) u61 61),(R (R Z5575 u50 50) u60 60)⟩,⟨(R u7 Z714 7),Z1743,(R u127 (R u126 Z3294 126) 127),Z6731⟩,⟨Z910,Z1969,Z3756,Z6877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6910,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u84 Z947 84),(R Z1976 u110 110),Z3806⟩,⟨⟨Z268,Z7243,Z268,Z268⟩,(R u71 Z1174 71),Z2336,(R (R (R Z4797 u26 26) u60 60) u76 76)⟩,⟨⟨Z440,Z7660,Z440,Z440⟩,(R (R (R Z1470 u25 25) u30 30) u61 61),(R Z2767 u125 125),(R (R Z5636 u60 60) u112 112)⟩,⟨(R u7 Z723 7),Z1753,Z3321,Z6748⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z6993 u28 28),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u84 Z1017 84),(R u71 Z2019 71),(R Z4006 u76 76)⟩,⟨⟨(R u7 Z317 7),(R Z7297 u28 28),(R u7 Z317 7),(R u7 Z317 7)⟩,Z1223,(R u121 Z2535 121),(R (R Z4899 u60 60) u76 76)⟩,⟨⟨Z514,(R Z7747 u28 28),Z514,Z514⟩,(R u127 Z1583 127),Z2826,(R (R (R Z5768 u42 42) u50 50) u112 112)⟩,⟨Z771,(R u107 Z1796 107),Z3388,Z6780⟩⟩,⟨⟨⟨(R u65 Z63 65),Z7075,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1075,(R Z2080 u112 112),(R Z4364 u60 60)⟩,⟨⟨Z334,(R Z7446 u28 28),Z334,Z334⟩,Z1317,Z2605,(R Z5266 u60 60)⟩,⟨Z631,Z1638,(R u116 Z2909 116),(R u58 Z6001 58)⟩,⟨(R u65 Z843 65),Z1871,Z3501,Z6813⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z7166,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1127 u94 94),(R (R Z2187 u110 110) u122 122),(R (R Z4582 u42 42) u60 60)⟩,⟨⟨(R u71 Z366 71),Z7547,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1390 u123 123),(R u116 (R u84 Z2705 84) 116),(R (R Z5395 u26 26) u60 60)⟩,⟨Z679,(R u65 Z1692 65),(R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126),Z6716⟩,⟨Z897,Z1922,Z3619,(R Z6847 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z6925,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u84 Z997 84),(R u7 Z1987 7),Z3830⟩,⟨⟨Z287,Z7258,Z287,Z287⟩,Z1197,(R (R Z2346 u110 110) u125 125),(R (R Z4832 u50 50) u76 76)⟩,⟨⟨Z473,(R Z7689 u28 28),Z473,Z473⟩,Z1487,(R u126 Z2800 126),(R (R Z5666 u42 42) u50 50)⟩,⟨(R u71 Z739 71),Z1758,Z3337,Z6752⟩⟩,⟨⟨⟨(R u65 Z33 65),Z7004,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1046,Z2030,(R Z4038 u76 76)⟩,⟨⟨(R u71 Z321 71),Z7327,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1228,(R u121 Z2544 121),(R Z4989 u60 60)⟩,⟨⟨(R u107 Z538 107),(R Z7754 u28 28),(R u107 Z538 107),(R u107 Z538 107)⟩,Z1591,(R u127 Z2860 127),(R (R Z5776 u42 42) u50 50)⟩,⟨Z787,(R u107 Z1808 107),Z3425,Z6786⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z7118 u28 28),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1082,(R u121 Z2115 121),Z4412⟩,⟨⟨(R u7 Z338 7),Z7467,(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R Z1337 u94 94) u122 122),(R u116 Z2640 116),(R (R Z5296 u60 60) u112 112)⟩,⟨Z644,Z1649,Z2920,(R u58 Z6081 58)⟩,⟨(R u65 Z851 65),Z1898,Z3521,Z6824⟩⟩,⟨⟨⟨(R Z164 u20 20),Z7195,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u7 Z1137 7),(R u108 (R u107 Z2220 107) 108),(R (R Z4666 u60 60) u112 112)⟩,⟨⟨(R u1 Z389 1),(R Z7591 u28 28),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1421,(R u116 (R u84 Z2711 84) 116),(R (R Z5410 u26 26) u60 60)⟩,⟨(R Z699 u94 94),(R u65 Z1700 65),(R u127 (R (R Z3258 u123 123) u125 125) 127),Z6720⟩,⟨(R u84 Z903 84),Z1928,Z3645,Z6857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6939,(R u65 Z20 65),(R u65 Z20 65)⟩,(R u116 (R u84 Z1009 84) 116),(R u7 Z1995 7),Z3868⟩,⟨⟨Z291,Z7271,Z291,Z291⟩,(R u84 Z1209 84),(R u127 (R u107 Z2439 107) 127),(R (R Z4857 u60 60) u76 76)⟩,⟨⟨Z485,Z7698,Z485,Z485⟩,(R (R Z1497 u94 94) u125 125),(R u126 Z2809 126),(R Z5703 u60 60)⟩,⟨(R u71 Z746 71),Z1762,Z3353,Z6757⟩⟩,⟨⟨⟨(R u1 Z37 1),Z7045,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1056,Z2042,Z4200⟩,⟨⟨(R u71 Z326 71),Z7365,(R u71 Z326 71),(R u71 Z326 71)⟩,(R u121 Z1270 121),(R u121 Z2551 121),(R (R Z5036 u50 50) u112 112)⟩,⟨⟨Z551,Z7776,Z551,Z551⟩,(R u127 Z1597 127),(R u127 Z2868 127),(R (R Z5826 u50 50) u60 60)⟩,⟨(R (R Z807 u76 76) u112 112),Z1822,Z3445,Z6795⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z7132 u28 28),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1108,(R u121 (R u107 Z2123 107) 121),(R Z4476 u42 42)⟩,⟨⟨(R u7 Z342 7),Z7504,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1358,(R u116 Z2646 116),(R (R Z5338 u26 26) u60 60)⟩,⟨Z650,(R Z1654 u94 94),Z2928,(R u58 Z6321 58)⟩,⟨Z859,Z1905,Z3550,Z6833⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z7208,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u7 Z1148 7),(R u108 (R u107 Z2270 107) 108),(R Z4722 u60 60)⟩,⟨⟨(R u65 Z418 65),Z7607,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u84 Z1431 84),Z2735,(R (R Z5497 u50 50) u60 60)⟩,⟨(R (R Z704 u94 94) u110 110),Z1706,(R u127 (R (R Z3263 u123 123) u125 125) 127),Z6724⟩,⟨Z907,Z1956,Z3665,Z6863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6975,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u84 Z1013 84),(R u71 Z2012 71),Z3915⟩,⟨⟨Z295,Z7278,Z295,Z295⟩,(R u84 Z1219 84),Z2463,(R (R (R Z4883 u50 50) u76 76) u112 112)⟩,⟨⟨(R Z489 u76 76),(R Z7734 u28 28),(R Z489 u76 76),(R Z489 u76 76)⟩,Z1554,(R u126 Z2816 126),(R (R Z5736 u60 60) u112 112)⟩,⟨Z754,(R Z1787 u43 43),Z3375,(R Z6769 u28 28)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z7058 u28 28),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1070,Z2053,(R (R Z4306 u26 26) u60 60)⟩,⟨⟨(R u71 Z330 71),Z7423,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u121 Z1277 121),(R u116 Z2590 116),(R (R Z5206 u26 26) u60 60)⟩,⟨⟨Z621,Z7822,Z621,Z621⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2888,(R (R Z5850 u60 60) u112 112)⟩,⟨(R u1 Z814 1),(R u116 (R u108 Z1858 108) 116),Z3471,(R Z6808 u28 28)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z7147,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1121,(R u108 Z2164 108),(R Z4548 u60 60)⟩,⟨⟨(R u71 Z362 71),Z7517,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1373,(R u116 (R u84 Z2699 84) 116),(R (R (R Z5375 u26 26) u42 42) u112 112)⟩,⟨Z654,Z1659,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R u58 (R Z6549 u28 28) 58)⟩,⟨(R u84 Z891 84),Z1914,Z3606,(R Z6841 u28 28)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z7222,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u71 Z1167 71),Z2295,(R (R Z4745 u50 50) u76 76)⟩,⟨⟨(R u65 Z427 65),Z7636,(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1443 u76 76),Z2752,(R Z5606 u60 60)⟩,⟨(R u7 Z716 7),Z1744,(R u126 Z3303 126),(R Z6738 u28 28)⟩,⟨Z915,(R Z1971 u110 110),Z3762,(R Z6891 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6912,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u84 Z948 84),(R u7 Z1981 7),Z3823⟩,⟨⟨Z269,(R Z7249 u28 28),Z269,Z269⟩,(R u71 Z1175 71),(R (R Z2342 u110 110) u125 125),(R (R Z4811 u60 60) u76 76)⟩,⟨⟨(R Z461 u26 26),Z7662,(R Z461 u26 26),(R Z461 u26 26)⟩,(R (R (R Z1472 u25 25) u30 30) u61 61),(R Z2769 u125 125),(R (R Z5641 u50 50) u60 60)⟩,⟨(R u7 Z725 7),Z1755,Z3322,Z6749⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z6994 u28 28),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1023,(R u71 Z2022 71),(R (R Z4010 u42 42) u76 76)⟩,⟨⟨(R u71 Z318 71),Z7300,(R u71 Z318 71),(R u71 Z318 71)⟩,Z1224,(R u121 Z2538 121),(R Z4935 u60 60)⟩,⟨⟨(R Z515 u43 43),(R Z7749 u28 28),(R Z515 u43 43),(R Z515 u43 43)⟩,(R u127 Z1586 127),(R Z2850 u63 63),(R (R Z5769 u42 42) u112 112)⟩,⟨Z774,(R u107 Z1799 107),Z3413,Z6782⟩⟩,⟨⟨⟨(R u65 Z64 65),Z7077,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1076,(R Z2081 u112 112),Z4376⟩,⟨⟨(R u7 Z335 7),(R Z7448 u28 28),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1322,(R Z2611 u122 122),(R (R Z5271 u42 42) u50 50)⟩,⟨Z632,Z1639,(R u116 Z2910 116),(R u58 Z6009 58)⟩,⟨(R u65 Z845 65),Z1879,Z3505,Z6818⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z7181,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1128 u94 94),(R u108 (R u107 Z2216 107) 108),(R (R Z4584 u42 42) u60 60)⟩,⟨⟨(R u71 Z368 71),Z7581,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1391 u123 123),(R u116 (R u84 Z2707 84) 116),(R (R (R Z5401 u26 26) u60 60) u112 112)⟩,⟨Z680,(R u65 Z1694 65),(R u127 Z3245 127),Z6717⟩,⟨Z899,Z1923,Z3620,Z6848⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6926,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u116 (R u84 Z1000 84) 116),(R u7 Z1990 7),Z3832⟩,⟨⟨Z288,Z7260,Z288,Z288⟩,(R Z1203 u20 20),(R Z2347 u125 125),(R (R Z4836 u60 60) u76 76)⟩,⟨⟨Z476,(R Z7690 u28 28),Z476,Z476⟩,Z1490,(R u126 Z2803 126),(R Z5685 u60 60)⟩,⟨(R u71 Z740 71),Z1759,Z3341,Z6753⟩⟩,⟨⟨⟨(R u65 Z34 65),Z7011,(R u65 Z34 65),(R u65 Z34 65)⟩,Z1051,Z2035,(R (R Z4042 u60 60) u76 76)⟩,⟨⟨(R u71 Z322 71),Z7346,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1232,(R u121 Z2547 121),(R Z5010 u60 60)⟩,⟨⟨(R Z540 u76 76),(R Z7760 u28 28),(R Z540 u76 76),(R Z540 u76 76)⟩,(R u127 Z1592 127),(R u127 Z2862 127),(R (R (R Z5777 u42 42) u50 50) u60 60)⟩,⟨Z798,Z1814,Z3427,Z6787⟩⟩,⟨⟨⟨(R u65 Z68 65),Z7123,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1088,(R u121 Z2117 121),(R Z4416 u60 60)⟩,⟨⟨(R u7 Z339 7),Z7469,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1338 u122 122),(R u116 Z2642 116),(R (R Z5301 u50 50) u60 60)⟩,⟨Z646,Z1651,(R u116 Z2921 116),(R u58 Z6141 58)⟩,⟨(R u65 Z853 65),Z1900,Z3545,(R Z6829 u28 28)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z7197,(R Z189 u76 76),(R Z189 u76 76)⟩,(R u7 Z1139 7),(R u108 (R u107 Z2222 107) 108),(R (R Z4686 u50 50) u60 60)⟩,⟨⟨(R u1 Z392 1),(R Z7592 u28 28),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u84 Z1422 84),(R u116 (R u84 Z2712 84) 116),(R (R Z5413 u26 26) u60 60)⟩,⟨(R (R Z701 u94 94) u110 110),(R u65 Z1701 65),(R u127 (R (R Z3259 u123 123) u125 125) 127),(R Z6721 u28 28)⟩,⟨(R u84 Z904 84),Z1931,Z3649,Z6858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6952,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u84 Z1010 84),(R u7 Z1996 7),Z3875⟩,⟨⟨Z292,Z7272,Z292,Z292⟩,Z1212,(R u107 Z2440 107),(R (R (R Z4862 u42 42) u50 50) u76 76)⟩,⟨⟨Z486,Z7705,Z486,Z486⟩,(R (R Z1498 u94 94) u125 125),(R u126 Z2812 126),(R Z5705 u60 60)⟩,⟨(R u71 Z748 71),Z1764,Z3357,Z6758⟩⟩,⟨⟨⟨(R u1 Z38 1),Z7046,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1058,Z2044,Z4210⟩,⟨⟨(R u71 Z327 71),Z7370,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u121 Z1271 121),Z2556,(R (R Z5040 u60 60) u112 112)⟩,⟨⟨Z557,Z7777,Z557,Z557⟩,(R u127 Z1598 127),(R u127 Z2869 127),(R (R Z5839 u50 50) u112 112)⟩,⟨(R Z808 u112 112),Z1825,Z3446,(R Z6796 u28 28)⟩⟩,⟨⟨⟨Z88,(R Z7136 u28 28),Z88,Z88⟩,Z1109,(R u121 (R u107 Z2125 107) 121),(R Z4506 u60 60)⟩,⟨⟨(R u7 Z343 7),Z7505,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1368,Z2651,(R (R Z5350 u26 26) u60 60)⟩,⟨Z651,(R Z1655 u94 94),(R u121 Z2961 121),(R u58 Z6329 58)⟩,⟨Z864,Z1908,Z3589,Z6834⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z7210,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u71 Z1158 71),(R u108 (R u107 Z2271 107) 108),(R Z4724 u60 60)⟩,⟨⟨(R u65 Z421 65),Z7612,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1433,(R (R (R Z2740 u49 49) u54 54) u61 61),(R Z5540 u60 60)⟩,⟨(R u7 Z710 7),(R (R Z1737 u42 42) u50 50),(R u127 (R u126 Z3291 126) 127),Z6725⟩,⟨Z908,Z1957,Z3691,Z6864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6976,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u116 (R u84 Z1014 84) 116),(R u71 Z2013 71),Z3931⟩,⟨⟨Z296,Z7284,Z296,Z296⟩,(R u84 Z1220 84),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z4886 u76 76) u112 112)⟩,⟨⟨(R Z490 u76 76),(R Z7741 u28 28),(R Z490 u76 76),(R Z490 u76 76)⟩,Z1574,(R u126 Z2818 126),(R (R Z5741 u50 50) u60 60)⟩,⟨Z758,Z1788,Z3382,Z6771⟩⟩,⟨⟨⟨(R u1 Z43 1),Z7063,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1072,(R Z2077 u112 112),(R (R Z4308 u26 26) u60 60)⟩,⟨⟨(R u71 Z331 71),Z7436,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u121 Z1279 121),(R u116 Z2598 116),(R Z5220 u60 60)⟩,⟨Z626,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z5858 u50 50) u60 60)⟩,⟨(R u1 Z817 1),(R u108 Z1859 108),Z3489,Z6810⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z7153,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1123 u94 94),(R u108 Z2166 108),(R (R Z4562 u42 42) u112 112)⟩,⟨⟨(R u71 Z363 71),(R Z7526 u28 28),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1379,(R u116 (R u84 Z2701 84) 116),(R (R (R Z5376 u26 26) u42 42) u50 50)⟩,⟨Z657,(R u1 Z1666 1),(R u116 (R u108 Z3114 108) 116),(R u58 Z6609 58)⟩,⟨(R u84 Z892 84),Z1919,Z3609,(R Z6842 u28 28)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z7227,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u71 Z1169 71),Z2310,(R (R Z4749 u60 60) u76 76)⟩,⟨⟨(R u65 Z430 65),(R Z7645 u28 28),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1447,Z2761,(R (R Z5611 u42 42) u50 50)⟩,⟨(R u7 Z719 7),Z1746,(R u126 Z3305 126),Z6740⟩,⟨(R Z938 u20 20),(R Z1972 u110 110),Z3763,Z6903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z6920,(R u1 Z13 1),(R u1 Z13 1)⟩,(R u84 Z952 84),(R u7 Z1984 7),Z3824⟩,⟨⟨Z270,(R Z7250 u28 28),Z270,Z270⟩,Z1177,(R (R Z2344 u110 110) u125 125),(R (R Z4820 u50 50) u76 76)⟩,⟨⟨(R (R Z464 u26 26) u42 42),Z7667,(R (R Z464 u26 26) u42 42),(R (R Z464 u26 26) u42 42)⟩,Z1484,(R Z2770 u125 125),(R Z5648 u60 60)⟩,⟨(R u71 Z733 71),Z1756,Z3325,Z6750⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z6995 u28 28),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1032,(R u71 Z2023 71),(R (R Z4022 u76 76) u112 112)⟩,⟨⟨(R u71 Z319 71),Z7315,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u84 Z1225 84),(R u121 Z2541 121),(R (R Z4950 u26 26) u60 60)⟩,⟨⟨(R Z519 u43 43),(R Z7751 u28 28),(R Z519 u43 43),(R Z519 u43 43)⟩,(R u127 Z1588 127),(R u127 Z2853 127),(R (R Z5774 u42 42) u50 50)⟩,⟨Z777,(R u107 Z1802 107),Z3422,(R Z6783 u28 28)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z7090,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1077,(R Z2082 u112 112),(R Z4396 u112 112)⟩,⟨⟨(R u7 Z336 7),Z7461,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1328,Z2613,(R Z5290 u60 60)⟩,⟨Z635,Z1640,Z2914,(R u58 Z6029 58)⟩,⟨(R u65 Z847 65),Z1893,Z3517,(R Z6819 u28 28)⟩⟩,⟨⟨⟨Z159,Z7183,Z159,Z159⟩,(R u7 Z1132 7),(R u108 (R u107 Z2217 107) 108),(R Z4644 u60 60)⟩,⟨⟨(R u71 Z369 71),(R Z7589 u28 28),(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1392 u123 123),(R u116 (R u84 Z2708 84) 116),(R (R Z5404 u26 26) u50 50)⟩,⟨Z683,(R u65 Z1695 65),(R u127 Z3247 127),Z6718⟩,⟨(R u84 Z901 84),Z1924,Z3635,Z6849⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z6936 u28 28),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u116 (R u84 Z1003 84) 116),(R u7 Z1992 7),Z3854⟩,⟨⟨Z289,Z7265,Z289,Z289⟩,(R Z1205 u20 20),Z2401,(R (R Z4852 u76 76) u112 112)⟩,⟨⟨Z483,(R Z7692 u28 28),Z483,Z483⟩,(R (R Z1495 u94 94) u125 125),(R u126 Z2806 126),(R (R Z5691 u60 60) u112 112)⟩,⟨(R u71 Z742 71),Z1760,Z3351,(R Z6754 u28 28)⟩⟩,⟨⟨⟨Z35,Z7017,Z35,Z35⟩,Z1053,Z2036,(R (R Z4044 u60 60) u76 76)⟩,⟨⟨(R u71 Z324 71),(R Z7355 u28 28),(R u71 Z324 71),(R u71 Z324 71)⟩,(R u121 Z1265 121),(R u121 Z2548 121),(R (R Z5015 u42 42) u50 50)⟩,⟨⟨Z547,Z7769,Z547,Z547⟩,(R u127 Z1594 127),(R u127 Z2865 127),(R (R Z5817 u50 50) u112 112)⟩,⟨(R Z805 u76 76),Z1818,Z3428,Z6788⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z7129 u28 28),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1103,(R u121 Z2119 121),(R Z4464 u60 60)⟩,⟨⟨(R u7 Z340 7),Z7473,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z1339 u94 94) u122 122),(R u116 Z2643 116),(R Z5308 u60 60)⟩,⟨Z647,Z1652,(R u116 Z2923 116),(R u58 Z6245 58)⟩,⟨(R u65 Z854 65),Z1902,Z3546,Z6831⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z7203,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u7 Z1141 7),(R u108 (R u107 Z2224 107) 108),(R (R Z4688 u50 50) u60 60)⟩,⟨⟨(R u1 Z398 1),Z7598,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1424,(R u116 Z2713 116),(R (R Z5415 u26 26) u60 60)⟩,⟨(R (R Z702 u94 94) u110 110),(R u65 Z1703 65),(R u127 (R (R Z3260 u123 123) u125 125) 127),Z6722⟩,⟨(R u84 Z905 84),Z1937,Z3661,Z6860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6954,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u116 (R u84 Z1011 84) 116),(R u71 Z2007 71),Z3881⟩,⟨⟨Z293,Z7273,Z293,Z293⟩,(R u84 Z1213 84),(R u127 (R u107 Z2444 107) 127),(R (R (R Z4866 u42 42) u60 60) u76 76)⟩,⟨⟨(R Z487 u76 76),Z7707,(R Z487 u76 76),(R Z487 u76 76)⟩,(R Z1499 u125 125),(R u126 Z2813 126),(R (R Z5711 u42 42) u50 50)⟩,⟨(R u71 Z749 71),Z1768,Z3372,Z6759⟩⟩,⟨⟨⟨(R u1 Z39 1),Z7048,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1064,Z2047,(R Z4226 u112 112)⟩,⟨⟨(R u71 Z328 71),Z7377,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u121 Z1274 121),(R u116 Z2587 116),(R (R Z5045 u50 50) u60 60)⟩,⟨⟨Z609,Z7798,Z609,Z609⟩,Z1600,Z2874,(R (R Z5840 u50 50) u112 112)⟩,⟨(R (R Z809 u76 76) u112 112),Z1831,Z3447,Z6800⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z7140,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1114,(R u121 Z2126 121),(R Z4516 u42 42)⟩,⟨⟨(R u7 Z344 7),Z7507,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1369,(R Z2665 u123 123),(R (R Z5361 u26 26) u60 60)⟩,⟨Z652,(R Z1656 u94 94),(R u121 Z2962 121),(R u58 Z6473 58)⟩,⟨(R (R Z885 u20 20) u26 26),Z1909,Z3594,(R Z6839 u28 28)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z7219,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u71 Z1163 71),(R u108 (R u107 Z2276 107) 108),(R Z4736 u76 76)⟩,⟨⟨(R u65 Z422 65),Z7613,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u84 Z1435 84),(R (R (R Z2741 u49 49) u54 54) u61 61),(R (R Z5545 u42 42) u50 50)⟩,⟨(R u7 Z713 7),Z1740,(R u127 (R u126 Z3292 126) 127),Z6726⟩,⟨Z909,Z1963,Z3738,Z6869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6985,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u116 (R u84 Z1015 84) 116),(R u71 Z2016 71),(R Z3947 u112 112)⟩,⟨⟨Z297,Z7286,Z297,Z297⟩,(R u84 Z1221 84),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z4887 u60 60) u76 76) u112 112)⟩,⟨⟨(R Z492 u76 76),(R Z7742 u28 28),(R Z492 u76 76),(R Z492 u76 76)⟩,(R Z1577 u63 63),Z2821,(R Z5748 u60 60)⟩,⟨Z761,(R Z1791 u43 43),Z3385,Z6772⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z7072 u28 28),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1073,(R Z2078 u112 112),(R Z4342 u112 112)⟩,⟨⟨(R u71 Z332 71),Z7438,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u121 Z1280 121),(R u116 Z2599 116),(R Z5233 u60 60)⟩,⟨Z628,(R (R Z1630 u30 30) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64),(R u58 Z5961 58)⟩,⟨(R u1 Z823 1),(R u116 (R u108 Z1861 108) 116),Z3491,Z6811⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z7155,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1124 u94 94),Z2171,(R (R Z4564 u42 42) u112 112)⟩,⟨⟨(R u71 Z364 71),Z7539,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1381,(R u116 (R u84 Z2702 84) 116),(R (R (R Z5380 u26 26) u42 42) u60 60)⟩,⟨Z663,(R u1 Z1672 1),(R u116 (R u108 Z3117 108) 116),(R u58 Z6633 58)⟩,⟨(R u84 Z894 84),Z1920,Z3614,(R Z6843 u28 28)⟩⟩,⟨⟨⟨Z247,Z7231,Z247,Z247⟩,(R u71 Z1171 71),(R (R (R Z2320 u41 41) u46 46) u61 61),(R (R Z4782 u60 60) u76 76)⟩,⟨⟨(R u65 Z431 65),(R Z7646 u28 28),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1461,Z2764,(R Z5630 u60 60)⟩,⟨(R u7 Z720 7),Z1749,Z3318,Z6741⟩,⟨(R Z940 u20 20),(R Z1974 u110 110),Z3764,Z6905⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17249 ok17249)
