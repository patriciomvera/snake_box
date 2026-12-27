import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s11079 : Store4 := (node (node (node (node (node (lf 155653) (lf 127007083520195) (lf 3440993) (lf 155653)) (node (lf 1695903) (lf 14698569923) (lf 1035940073810214988) (lf 1695903)) (node (lf 2214764557) (lf 1153045214430625952) (lf 8412670162993851039802) (lf 2214764557)) (node (lf 16040452267) (lf 17114783959) (lf 81373255860236) (lf 16040452267))) (node (node (lf 9463472261) (lf 13758980291) (lf 3506559) (lf 9463472261)) (node (lf 14027202705) (lf 999917328870719638) (lf 1035947770391609434) (lf 14027202705)) (node (lf 1318945) (lf 1071983720075411622) (lf 1144039658134208576) (lf 1318945)) (node (lf 16510337190) (lf 1153061708850118878) (lf 1310752) (lf 16510337190))) (node (node (lf 9740205143287027277830) (lf 14027448523) (lf 1026915282369413164) (lf 9740205143287027277830)) (node (lf 14295408773) (lf 14832853197) (lf 8412490000317058220056) (lf 14295408773)) (node (lf 11611185315) (lf 1957999) (lf 9371972922318135263308) (lf 11611185315)) (node (lf 69823350956063) (lf 3162391) (lf 69823350956063) (lf 69823350956063))) (node (node (lf 918813498284261508) (lf 14027432081) (lf 126452897726528) (lf 918813498284261508)) (node (lf 1261025489527685128) (lf 122610245099679) (lf 7527172396562072010796) (lf 1261025489527685128)) (node (lf 12550774955) (lf 974931) (lf 8412724223781565628506) (lf 12550774955)) (node (lf 1613893) (lf 3547567) (lf 1613893) (lf 1613893)))) (node (node (node (lf 1335429) (lf 8486466157489704943750) (lf 3375481) (lf 1335429)) (node (lf 3288473609) (lf 1531270608053633044) (lf 1035944469373550603) (lf 3288473609)) (node (lf 156132396138508) (lf 15504007363) (lf 8412724206189379584058) (lf 156132396138508)) (node (lf 35737416622125) (lf 2039929) (lf 87970325725196) (lf 35737416622125))) (node (node (lf 11074183301) (lf 5436448837) (lf 900803497686532120) (lf 11074183301)) (node (lf 14161191059) (lf 9076798001593970114710) (lf 1035951066443415563) (lf 14161191059)) (node (lf 53330676293657) (lf 8121016393) (lf 8412679177889687191624) (lf 53330676293657)) (node (lf 1414164371814563866) (lf 17249067257) (lf 1818718) (lf 1414164371814563866))) (node (node (lf 106507) (lf 14966972619) (lf 900822189384204346) (lf 106507)) (node (lf 10256777031044682629126) (lf 1826911) (lf 8412616101106624823320) (lf 10256777031044682629126)) (node (lf 1876133) (lf 2089199) (lf 8486529211176512684116) (lf 1876133)) (node (lf 140200551866543) (lf 3440925) (lf 140200551866543) (lf 140200551866543))) (node (node (lf 81605370723245044590002182) (lf 15101206673) (lf 954873081494143048) (lf 81605370723245044590002182)) (node (lf 84122707067016) (lf 9371954918370892693662) (lf 9150503889449974857772) (lf 84122707067016)) (node (lf 3020251149) (lf 1859795) (lf 9371972930014716657754) (lf 3020251149)) (node (lf 117111747322053) (lf 3375445) (lf 117111747322053) (lf 117111747322053)))) (node (node (node (lf 1597575) (lf 5436416009) (lf 3506553) (lf 1597575)) (node (lf 9731940489) (lf 117112082825364) (lf 1026938371845161046) (lf 9731940489)) (node (lf 12819112095) (lf 6778560549) (lf 1026930672914726976) (lf 12819112095)) (node (lf 1450157) (lf 2097401) (lf 87970996813846) (lf 1450157))) (node (node (lf 73735) (lf 936861435992506508) (lf 1026904286984699928) (lf 73735)) (node (lf 1220629) (lf 12765570287405265141786) (lf 1035953267949748324) (lf 1220629)) (node (lf 88521290481808) (lf 16040681643) (lf 8412724213885960978504) (lf 88521290481808)) (node (lf 103366643761306) (lf 2105569) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 1155211) (lf 1712209) (lf 109960223064128) (lf 1155211)) (node (lf 14429659287) (lf 69825498701903) (lf 8412679151501408124952) (lf 14429659287)) (node (lf 1892519) (lf 17114718415) (lf 9150566962934502342742) (lf 1892519)) (node (lf 175926222913568) (lf 3326257) (lf 175926222913568) (lf 175926222913568))) (node (node (lf 1433745) (lf 6107619411) (lf 1008916277022687304) (lf 1433745)) (node (lf 120407194820755) (lf 193520556818464) (lf 8486511174787770613804) (lf 120407194820755)) (node (lf 3288719399) (lf 8121147495) (lf 9371972933313251541088) (lf 3288719399)) (node (lf 125908377247941) (lf 3539285) (lf 125908377247941) (lf 125908377247941)))) (node (node (node (lf 1597587) (lf 936859236700815496) (lf 3359103) (lf 1597587)) (node (lf 11879456905) (lf 12618104422856248672326) (lf 1035945568885194763) (lf 11879456905)) (node (lf 14966579355) (lf 15369535652) (lf 1026938369496236096) (lf 14966579355)) (node (lf 1540260) (lf 17181671612) (lf 87971265249306) (lf 1540260))) (node (node (lf 1368199) (lf 6376005711) (lf 900814492802809900) (lf 1368199)) (node (lf 14295408787) (lf 990912328639266970) (lf 1144039659006836836) (lf 14295408787)) (node (lf 123156108083344) (lf 15168258218) (lf 8412679180088710447180) (lf 123156108083344)) (node (lf 1564735) (lf 3178761) (lf 1564735) (lf 1564735))) (node (node (lf 1155085) (lf 123709085573321) (lf 125351036977159) (lf 1155085)) (node (lf 7895918115861830975622) (lf 140202833862875) (lf 9371972893730832941080) (lf 7895918115861830975622)) (node (lf 11141415048) (lf 17181819056) (lf 9150611998930776129622) (lf 11141415048)) (node (lf 15235326147) (lf 3408193) (lf 15235326147) (lf 15235326147))) (node (node (lf 1695883) (lf 14295916691) (lf 1117002667811340360) (lf 1695883)) (node (lf 981886983751221386) (lf 123710025113761) (lf 9371981911925203976236) (lf 981886983751221386)) (node (lf 12819243183) (lf 17114800375) (lf 9372063008604333998182) (lf 12819243183)) (node (lf 8412670170696942895236) (lf 3440987) (lf 8412670170696942895236) (lf 8412670170696942895236))))) (node (node (node (node (lf 1106053) (lf 118211393167559) (lf 3490145) (lf 1106053)) (node (lf 1695919) (lf 14698569875) (lf 963886877550231636) (lf 1695919)) (node (lf 1279039888104259596) (lf 15504023779) (lf 8486457139288823463994) (lf 1279039888104259596)) (node (lf 12819226791) (lf 2089207) (lf 5903651734897633214476) (lf 12819226791))) (node (node (lf 10000343173) (lf 14698520779) (lf 117656804573195) (lf 10000343173)) (node (lf 1204243) (lf 1108007568553951382) (lf 1117012563415990362) (lf 1204243)) (node (lf 4362346521) (lf 1108012517094375590) (lf 1144040757645852736) (lf 4362346521)) (node (lf 16510337174) (lf 1153061708850118846) (lf 122056797306916) (lf 16510337174))) (node (node (lf 13490135177) (lf 14027448519) (lf 1035922479140667403) (lf 13490135177)) (node (lf 954846693886673028) (lf 15101305045) (lf 8486276976612030644248) (lf 954846693886673028)) (node (lf 1351843) (lf 69826438291535) (lf 9371981929517390020684) (lf 1351843)) (node (lf 69823216705567) (lf 3227927) (lf 69823216705567) (lf 69823216705567))) (node (node (lf 7527046280383705464964) (lf 15101206729) (lf 126450682822667) (lf 7527046280383705464964)) (node (lf 1261025489527668744) (lf 9371954918371161194702) (lf 8412616112101741101100) (lf 1261025489527668744)) (node (lf 11745452195) (lf 679987) (lf 9150593986731289870426) (lf 11745452195)) (node (lf 55531042086981) (lf 3391821) (lf 55531042086981) (lf 55531042086981)))) (node (node (node (lf 1597573) (lf 4899528713) (lf 3408249) (lf 1597573)) (node (lf 5435957257) (lf 186922681532436) (lf 1035944471856726100) (lf 5435957257)) (node (lf 156132798791692) (lf 1859779) (lf 8486529196882861523002) (lf 156132798791692)) (node (lf 35737416605713) (lf 25233924214) (lf 1146892) (lf 35737416605713))) (node (node (lf 13221666949) (lf 12248998395249496195084) (lf 918817895927611416) (lf 13221666949)) (node (lf 10403111059) (lf 1558297154224275482) (lf 1035951068926492768) (lf 10403111059)) (node (lf 53330676293649) (lf 8121000009) (lf 8486466154184659615816) (lf 53330676293649)) (node (lf 105016045559963) (lf 2105599) (lf 122058944790596) (lf 105016045559963))) (node (node (lf 221195) (lf 14966972615) (lf 1026922976333217803) (lf 221195)) (node (lf 10268893331) (lf 53332690034775) (lf 8486403077401597247512) (lf 10268893331)) (node (lf 15369347237) (lf 1958095) (lf 9371972926716181774420) (lf 15369347237)) (node (lf 1144019321196232862) (lf 3490077) (lf 1144019321196232862) (lf 1144019321196232862))) (node (node (lf 1187979) (lf 1728595) (lf 963880280480464968) (lf 1187979)) (node (lf 87971199107208) (lf 9371950412022486253726) (lf 8412679162496524402732) (lf 87971199107208)) (node (lf 103915728511147) (lf 16510632146) (lf 9372063002007264231514) (lf 103915728511147)) (node (lf 125907840344261) (lf 3391829) (lf 125907840344261) (lf 125907840344261)))) (node (node (node (lf 1204363) (lf 114912455614661) (lf 3539321) (lf 1204363)) (node (lf 10805715085) (lf 990909030104334484) (lf 1026938369496236043) (lf 10805715085)) (node (lf 14966595743) (lf 15369781444) (lf 1035937872303685696) (lf 14966595743)) (node (lf 11879686289) (lf 2105565) (lf 107762206408726) (lf 11879686289))) (node (node (lf 188423) (lf 990906280989769868) (lf 1116976279532273688) (lf 188423)) (node (lf 5704458261) (lf 999920078253867210) (lf 1117018061242564708) (lf 5704458261)) (node (lf 123156108132504) (lf 15973761226) (lf 8486511190180933402696) (lf 123156108132504)) (node (lf 1548475) (lf 3187075) (lf 1548475) (lf 1548475))) (node (node (lf 1269899) (lf 53331750395977) (lf 112159246352448) (lf 1269899)) (node (lf 10671546515) (lf 69825498701855) (lf 8412697165899917639704) (lf 10671546515)) (node (lf 11879637157) (lf 17114718383) (lf 8412724221582542372950) (lf 11879637157)) (node (lf 13356277955) (lf 3391803) (lf 13356277955) (lf 13356277955))) (node (node (lf 1695889) (lf 14430150867) (lf 1026930675532202056) (lf 1695889)) (node (lf 120409073901723) (lf 1585320401457250336) (lf 8486529189186280128556) (lf 120409073901723)) (node (lf 4228259887) (lf 8121147479) (lf 9371981940512506298464) (lf 4228259887)) (node (lf 117111747289221) (lf 3359063) (lf 117111747289221) (lf 117111747289221)))) (node (node (node (lf 1597603) (lf 110514207752328) (lf 3383707) (lf 1597603)) (node (lf 14026940553) (lf 12618104422856248672278) (lf 1117010364392734806) (lf 14026940553)) (node (lf 12819095703) (lf 7449927751) (lf 1026940568519524416) (lf 12819095703)) (node (lf 1540244) (lf 1720444884563640414) (lf 91270202834976) (lf 1540244))) (node (node (lf 1630343) (lf 7449747535) (lf 918828891043889196) (lf 1630343)) (node (lf 10268876933) (lf 999919527894007962) (lf 1117019159478976523) (lf 10268876933)) (node (lf 11476983971) (lf 827469) (lf 8412724216084984234060) (lf 11476983971)) (node (lf 35738356244511) (lf 3227913) (lf 35738356244511) (lf 35738356244511))) (node (node (lf 5167751181) (lf 14027448521) (lf 125353386082368) (lf 5167751181)) (node (lf 1253401) (lf 140202833862871) (lf 8412553061706957799468) (lf 1253401)) (node (lf 11812520072) (lf 15973613744) (lf 9371972927815693402198) (lf 11812520072)) (node (lf 13624729795) (lf 3440961) (lf 13624729795) (lf 13624729795))) (node (node (lf 1302663) (lf 14698602707) (lf 963882479503720524) (lf 1302663)) (node (lf 2214813717) (lf 1153045214564942032) (lf 1026922976333267002) (lf 2214813717)) (node (lf 16040468655) (lf 16712130775) (lf 87970057289736) (lf 16040468655)) (node (lf 8412670172895966150788) (lf 3539291) (lf 8412670172895966150788) (lf 8412670172895966150788))))) (node (node (node (node (lf 1138821) (lf 7896134315035445444742) (lf 3514795) (lf 1138821)) (node (lf 7600842271574581133446) (lf 186922681647172) (lf 1008922873824018516) (lf 7600842271574581133446)) (node (lf 156132798840852) (lf 1876195) (lf 8412679170193105797178) (lf 156132798840852)) (node (lf 16040583343) (lf 2023655) (lf 84671790792716) (lf 16040583343))) (node (node (lf 10000375941) (lf 14698537163) (lf 126452897726475) (lf 10000375941)) (node (lf 10134659219) (lf 1108003719927611542) (lf 1026943869403299936) (lf 10134659219)) (node (lf 6509830169) (lf 1108016365720617126) (lf 8412634141893413404744) (lf 6509830169)) (node (lf 16510140566) (lf 1153061708849987774) (lf 122057602613296) (lf 16510140566))) (node (node (lf 7379382255801213173892) (lf 14966989007) (lf 1035922481624170540) (lf 7379382255801213173892)) (node (lf 1237015) (lf 15101305037) (lf 8412553050711841521688) (lf 1237015)) (node (lf 1417381) (lf 69826438291503) (lf 8412679184486756958292) (lf 1417381)) (node (lf 12819325087) (lf 3490073) (lf 12819325087) (lf 12819325087))) (node (node (lf 918828891648401546) (lf 123709085524113) (lf 136348502523968) (lf 918828891648401546)) (node (lf 84122774184073) (lf 9371954918371161194654) (lf 8412634126500250615852) (lf 84122774184073)) (node (lf 12550758563) (lf 2023651) (lf 8486529214475047567450) (lf 12550758563)) (node (lf 117111478853827) (lf 3178833) (lf 117111478853827) (lf 117111478853827)))) (node (node (node (lf 1138823) (lf 44535120437257) (lf 3424633) (lf 1138823)) (node (lf 5436088337) (lf 120960574963908) (lf 1008923973335646294) (lf 5436088337)) (node (lf 6375596055) (lf 1859747) (lf 9150611983537613340730) (lf 6375596055)) (node (lf 1369121227842879504) (lf 17181909238) (lf 84672327663636) (lf 1369121227842879504))) (node (node (lf 13221798021) (lf 114912724033677) (lf 954846692946640920) (lf 13221798021)) (node (lf 14161207443) (lf 1558297154224209946) (lf 1035953265466703879) (lf 14161207443)) (node (lf 123705863954585) (lf 16040878283) (lf 8412697192288196706376) (lf 123705863954585)) (node (lf 105015911211163) (lf 2105593) (lf 105015911211163) (lf 105015911211163))) (node (node (lf 352267) (lf 16040714439) (lf 1026922978950807610) (lf 352267)) (node (lf 118207768879251) (lf 69825498701915) (lf 8412634115505134338072) (lf 118207768879251)) (node (lf 1368227) (lf 1958063) (lf 9371981933915436531796) (lf 1368227)) (node (lf 175926223028272) (lf 3522845) (lf 175926223028272) (lf 175926223028272))) (node (node (lf 1187975) (lf 5839167571) (lf 981894679258415176) (lf 1187975)) (node (lf 1269787) (lf 1843297) (lf 8486466138791496826924) (lf 1269787)) (node (lf 846773498580123788) (lf 2023543) (lf 8486529217773582450784) (lf 846773498580123788)) (node (lf 125908377215173) (lf 3424597) (lf 125908377215173) (lf 125908377215173)))) (node (node (node (lf 1597579) (lf 114362699792580) (lf 3187075) (lf 1597579)) (node (lf 11879456909) (lf 1761367) (lf 1026938372113596502) (lf 11879456909)) (node (lf 10671579287) (lf 15369781412) (lf 1026932871938015296) (lf 10671579287)) (node (lf 1450129) (lf 2105533) (lf 1228822) (lf 1450129))) (node (node (lf 1122439) (lf 990904631520952460) (lf 1143997877296545816) (lf 1122439)) (node (lf 10268876947) (lf 999920078253867162) (lf 1144039658134208519) (lf 10268876947)) (node (lf 123156108132496) (lf 15973761194) (lf 9371972920119112007752) (lf 123156108132496)) (node (lf 12685107373) (lf 3514795) (lf 12685107373) (lf 12685107373))) (node (node (lf 1400971) (lf 12396576851988690042896) (lf 117656804573248) (lf 1400971)) (node (lf 14429642899) (lf 69825364451415) (lf 8412724187497681911832) (lf 14429642899)) (node (lf 96768164659336) (lf 16040730801) (lf 9150593984532266614870) (lf 96768164659336)) (node (lf 13624713411) (lf 3522875) (lf 13624713411) (lf 13624713411))) (node (node (lf 1302667) (lf 14698586323) (lf 1035937872303685643) (lf 1302667)) (node (lf 120409073868947) (lf 193520556703776) (lf 9150611975841031946284) (lf 120409073868947)) (node (lf 7449600047) (lf 8523800663) (lf 9372063005305799114848) (lf 7449600047)) (node (lf 125907840311429) (lf 3490135) (lf 125907840311429) (lf 125907840311429)))) (node (node (node (lf 7158066364012550996100) (lf 114362699792520) (lf 3408255) (lf 7158066364012550996100)) (node (lf 11879587985) (lf 135804653068487) (lf 1026940571136852058) (lf 11879587985)) (node (lf 14966579351) (lf 1108016365720846534) (lf 1026943867054456896) (lf 14966579351)) (node (lf 1343636) (lf 1720444884563640382) (lf 107762877497376) (lf 1343636))) (node (node (lf 9739988966106397196292) (lf 6375989319) (lf 918828891312324652) (lf 9739988966106397196292)) (node (lf 117108257235077) (lf 15101305051) (lf 1144040757645852679) (lf 117108257235077)) (node (lf 15235113123) (lf 827437) (lf 8486529206778466173004) (lf 15235113123)) (node (lf 69823350956091) (lf 3162383) (lf 69823350956091) (lf 69823350956091))) (node (node (lf 112709673787525) (lf 14027432137) (lf 125351036977163) (lf 112709673787525)) (node (lf 18143619768329) (lf 140202833862863) (lf 1026915279751872556) (lf 18143619768329)) (node (lf 11812503688) (lf 140753461969072) (lf 9371981935014948159574) (lf 11812503688)) (node (lf 14161600707) (lf 3506497) (lf 14161600707) (lf 14161600707))) (node (node (lf 1695879) (lf 14430134467) (lf 1026932874555457612) (lf 1695879)) (node (lf 2214813709) (lf 1153045214564941984) (lf 8412616119798322495546) (lf 2214813709)) (node (lf 11745452199) (lf 2040055) (lf 1114120) (lf 11745452199)) (node (lf 8412670172896167501956) (lf 3375457) (lf 8412670172896167501956) (lf 8412670172896167501956))))) (node (node (node (node (lf 1204357) (lf 8486430125394151096454) (lf 3252619) (lf 1204357)) (node (lf 2214731785) (lf 186922681647124) (lf 1026937269984591883) (lf 2214731785)) (node (lf 156132798840844) (lf 1892579) (lf 8412697184591615311930) (lf 156132798840844)) (node (lf 1450033) (lf 2023639) (lf 87970325725196) (lf 1450033))) (node (node (lf 13221601413) (lf 14698504387) (lf 900803497418096664) (lf 13221601413)) (node (lf 10403094675) (lf 1108007568553853078) (lf 1026943869671735392) (lf 10403094675)) (node (lf 6510092321) (lf 8121016421) (lf 8486421118188385828936) (lf 6510092321)) (node (lf 1414164371814629402) (lf 1153061708313116862) (lf 1622086) (lf 1414164371814629402))) (node (node (lf 1138699) (lf 13893198023) (lf 1116987274916986924) (lf 1138699)) (node (lf 84023517438318590189256710) (lf 14832804045) (lf 1026904284635594776) (lf 84023517438318590189256710)) (node (lf 1351813) (lf 1958119) (lf 8412724220483030745172) (lf 1351813)) (node (lf 17114325179) (lf 3391773) (lf 17114325179) (lf 17114325179))) (node (node (lf 918828891447050372) (lf 14027399313) (lf 139647037456448) (lf 918828891447050372)) (node (lf 720660063086346376) (lf 9371954918371161129118) (lf 8486421102795223040044) (lf 720660063086346376)) (node (lf 6862972516324592599178) (lf 2023635) (lf 9150612001129799385178) (lf 6862972516324592599178)) (node (lf 117111747289283) (lf 3342673) (lf 117111747289283) (lf 117111747289283)))) (node (node (node (lf 1335431) (lf 4899512329) (lf 3449251) (lf 1335431)) (node (lf 5436219409) (lf 120960574963860) (lf 1026938369496236039) (lf 5436219409)) (node (lf 6375858207) (lf 827461) (lf 9371972912422530613306) (lf 6375858207)) (node (lf 1450159) (lf 17181909238) (lf 87970862596116) (lf 1450159))) (node (node (lf 1105927) (lf 990906280989769924) (lf 963853892201398296) (lf 1105927)) (node (lf 945840594210685075) (lf 1558295504352788506) (lf 1035953265466703883) (lf 945840594210685075)) (node (lf 123705863905425) (lf 16040878251) (lf 8486484168583169130568) (lf 123705863905425)) (node (lf 104466222637210) (lf 17249018081) (lf 104466222637210) (lf 104466222637210))) (node (node (lf 614411) (lf 16040845519) (lf 1035930175722176523) (lf 614411)) (node (lf 10671562903) (lf 69825498701911) (lf 8412670144302153367576) (lf 10671562903)) (node (lf 1433767) (lf 17114718439) (lf 8412697199984778100822) (lf 1433767)) (node (lf 175926223028256) (lf 3178801) (lf 175926223028256) (lf 175926223028256))) (node (node (lf 1302673) (lf 6107603027) (lf 1008916276754251848) (lf 1302673)) (node (lf 6107389979) (lf 193520556818512) (lf 8412724198492798189612) (lf 6107389979)) (node (lf 846771849111306380) (lf 8523817079) (lf 9150612004428334268512) (lf 846771849111306380)) (node (lf 117111478853765) (lf 3490133) (lf 117111478853765) (lf 117111478853765)))) (node (node (node (lf 1335443) (lf 936859236700815496) (lf 3416479) (lf 1335443)) (node (lf 14026940557) (lf 52232641372183) (lf 1035945568885194759) (lf 14026940557)) (node (lf 12819095707) (lf 125909249589412) (lf 1026937269984591936) (lf 12819095707)) (node (lf 12684927125) (lf 1810621) (lf 6272613645666841002010) (lf 12684927125))) (node (node (lf 1237127) (lf 990906280989720716) (lf 94567060209708) (lf 1237127)) (node (lf 117108257235091) (lf 999920078253801626) (lf 1144039658134208523) (lf 117108257235091)) (node (lf 1008894837821472912) (lf 15973564586) (lf 9371981927318366765128) (lf 1008894837821472912)) (node (lf 1548461) (lf 3383707) (lf 1548461) (lf 1548461))) (node (node (lf 1663115) (lf 14027448525) (lf 123154362794048) (lf 1663115)) (node (lf 14429708439) (lf 123710025195735) (lf 8486529178191163850776) (lf 14429708439)) (node (lf 11812520100) (lf 17181819088) (lf 8486529212276024311894) (lf 11812520100)) (node (lf 14161584323) (lf 3350935) (lf 14161584323) (lf 14161584323))) (node (node (lf 1433739) (lf 14295916739) (lf 1035937874786959432) (lf 1433739)) (node (lf 837756402512576650) (lf 123710025212113) (lf 9371972904725949218860) (lf 837756402512576650)) (node (lf 11879702699) (lf 7986798679) (lf 9371981942711529554020) (lf 11879702699)) (node (lf 8412670172896167502018) (lf 3391835) (lf 8412670172896167502018) (lf 8412670172896167502018)))) (node (node (node (lf 4630585349) (lf 114362699776136) (lf 3441023) (lf 4630585349)) (node (lf 14027071633) (lf 1108007568553951430) (lf 1035947767908483083) (lf 14027071633)) (node (lf 14966841503) (lf 1108016365720846502) (lf 1035953265466703936) (lf 14966841503)) (node (lf 12752044182) (lf 1720444884563509310) (lf 108862389141536) (lf 12752044182))) (node (node (lf 9740205138888510980100) (lf 7449862223) (lf 1008900883591462956) (lf 9740205138888510980100)) (node (lf 14295441557) (lf 14832853205) (lf 1144040757645852683) (lf 14295441557)) (node (lf 1017906985415508131) (lf 630829) (lf 9150611993433217990732) (lf 1017906985415508131)) (node (lf 69823350956079) (lf 3244303) (lf 69823350956079) (lf 69823350956079))) (node (node (lf 774698310208405636) (lf 15101206733) (lf 125353654517824) (lf 774698310208405636)) (node (lf 1261025489527685140) (lf 140202833862815) (lf 1035922479140831276) (lf 1261025489527685140)) (node (lf 11745468587) (lf 17181573296) (lf 9372062999808240975958) (lf 11745468587)) (node (lf 15235342531) (lf 3522881) (lf 15235342531) (lf 15235342531))) (node (node (lf 1433759) (lf 14430134419) (lf 1035940071326973963) (lf 1433759)) (node (lf 1812111373) (lf 9445746397716005126304) (lf 8412634134196832010298) (lf 1812111373)) (node (lf 12819226795) (lf 17114783975) (lf 122054918258696) (lf 12819226795)) (node (lf 118210990497987) (lf 3408225) (lf 118210990497987) (lf 118210990497987))))))
set_option maxRecDepth 524288 in
private def p11079 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x5be02b80550bc505160a2816e85570b3415540ff81fe1622158c3f707fe0bc204ec09d0226021214ec4070811077e13e829d03be0daa156c1ff0039094e20782aa818f00cc063402d805a0072084c247021107de13681f684570b3c20c81fd85e20f9c21041f788320a1c1f6841e835305140cc419385860a320bcc36f0b69057e13d82b48097029c07b4047808e12ec1d6804a82970da4189410983b6081a027c1f7001607f2025c0470b9a12ea024c2bf04ea0a3a023c047097e012420585ca80930fdc02484af008e12fc025804f067611fc08483dd058206a42544109809212bc19e8443036e0f1c1cc83b10bea12a2083c26d07d60a12024c10909520ec40af840b07ee042425483dd0732057c20583f7021212a40a5847f07ba10242d883c7008e12fc1b7804b009e01240db8443020e048412f82ff05920e6c1568341093e088c15e414b82be102c0a583f7021212a41ee82d8829706dc1584109821207841724109809e057c20583f7009604241f18179091217ac24f84090b620fac02384bf050a09ac0a5847f05820dbc182822305660bf4199414b867e110c182814b062905e602384bf0096013c02481790326127c15f829303c207b40f8847508fe094c115435381a20aa61c382a886a30e1c0d143178762098c18042fd86820b241cd42f784e60a3a16fc1f1062d0b761c380d103450b661d88398857b0cf4257830506650abe16082230565084e1ff82ee83c70e1c06882a283930e541ab41a9893e064e16682ac82f3012c027826b04ea0aba0b5c043043d0426058804b0092057c20583c70211057e02385cb097d01361ff840107d6103414383610715011e1d583cb0952011c24f82bd05b2084c1fd83d5009601341a883a706920ad40dc83a103520d9422781ad0669011e1a483cb0952011c23f825f06ad011e1e584a903c60b7c212804702f2064c1b28399067e110c19a815f02d617b41ae4193874606e41e584a905ba0b7c10983fb07aa1094023804b009a06a422781c90bda02140c9835c82f30f2c25482dd05be109402382f706ba0e0c1d18179010a064e0c982b1867e110a0f1c21307f20f2c25482b1058a0b0c23f848904de0d241d0836503c50ac610983fb079a0f2c254804b0092041c09082fc855f0abc24f4213879612a4158821306a30d9c1a483a084270f2c25482b107ba084c17d426986e60e2c1ed81ce84270f2c25482b107060e841a88353074a0f74212804704d2021408b82b50426127a16dc25f05f50ac6025804f05920b6416d849f093209c41584213879612a41ee804b009e17ac15682af09120b24135827109320e0414f82fb04260a321eec04b009e0af4161849f0bd612221e5c4630be20f2c1ee81270bf206e40e745f9870617de1a483a28beb17c423145f3860a0c522f8c04b0092049c08341e387da0a140f081e3062612ba2f7c40d071517b61228269010917ae13782ae826b0e5c117411585820ae2030c02700c1027e04f81348157045405580f68bcf0c342f345e9813a04c20eec1df03ba0daa2ebc2c5045d025604a85d68bc70d2419b4417858e0e62050c179023e02820c2c11f0309105613983ee880b0d2c042431983ae07e20c2c1850631090e1828338840b090c1024403872a0d7a17cc1d3041104d617c813483b309741af41d783b2075c1b5403f806200fa01ec0310079032601980c887c7105c1f143c7882e0f1a1f0c4150bc50f7e1f083de87ab0f841ea43cd87c20f321f3c40508050f2e20283ca87af0f5c1f345bb80aa16ea033c05100cd018e028806282cf01540b3413b80aa04ea103c03b040d011601a804480c30144030405f80a2017a032c05100c9036601b80d881ef014c07b40f980a603e2102c03b0409179e185801c871b0dec1c64209807608222f2c2e705d209ec15c43a786920eac1d343e584ba08ba050c0a1048a02121dec26306bd01a603483e507790f0e0c78084818f01a41e180c68bc70ef40344041806201022f0c11b0341177e1ed81d08bbb09c416582aa8bb7045c2ecc17903950f4e20b83d287b710341ed45b584de0ed220dc5b505e1103e20e83f7882e0fda206c40f08190fd61fa840508410fae20b83ea88330dd4167839e8127024c2eb4407883610642e943bf81220efa1ddc40707750f3e028809700bd0efe028802100bd0bae1df80688493092417543b380d20ef41d983cf0319090602b824101090f0e1e18407077d175e02885d68307060c0d243c1878210541dc45d7804a017a1f7c1e9058e0a321dac28707de0e2c1da8410876f0edc20c4363824a0bc20d3c1a706c60aaa2eac0d10349041607781048ba70dbc1cf43b7876e10241c543e587660f9412a45d184da0a1a2e7c3ad0b9b0df41c645cb86de0e2a2e4c2f104da10041f682868b8f09bc15545c585de170e1f5841707fd170609381ce8b7f010c10e45bd87920fb620783ec878b0ed41e243f388360fca2ddc17f02cd16e61608223045d16de17785b5881a103c20043af84da0a121c8c3af072116ce0d981988633093c04242a7858a08da09cc06d00f604d2099c13900de04ca03fc07f02690a86153836705410b960a483188427090c01d821303a6081a171c2e501020b8a09dc13b02cd0996162839884b309641328084873b0e7420485b1883610622d7c373071516b613b82790039) (ReplayFast.packedGroup 6 0x14400a82ff00f200bc12e8205050e08c41948469050a11c2143c36906ce0bca118c48b050a12aa0f5c49d064e091c25041698676120207ec26f01660a1a002c34f000a08c40b44005800a03f20a2c05100aa051207ec05100aa051415e40fb84ba07aa002c05700a203f4002801304660b1c061834f01f505a602880fb80a603ea07ec34f063a09740b4846d065603f424e416985fe09741ae82bb069e014402a805306b210a4224812501de165c2c18169028a10e21acc31d069e0154194832b01fa091c25840fd80a2004c002805306b2030c07dc0fb01f90d7618e847106520cac2558303094d0d6616381f10ac50d3e03a806b02610af615e835c863f0c74195832708ed08c616c8013000a030a0f5c05700a207ac11842fd86d20bba03cc07900ea015c0298578850b015c02882330ac609440f082848437064410d82fc863b06a412185cf060f0e0422342bb80aa014c0d981b0845b09ec15d421b872a0dda066c0b7019a03a2048c01d01ea06ba030c21b043a0244116806085df015402b8338849b09341ab418f831e053c0ad409782f60d5a048c0970122087208dc1a1034a046c25f83dd01b1012e08a804b0565093e1db801c82f7093c0bd429b84e611f2031c26d06ea1064167829a8043008403141e384e6078a123c3070b01082612f85d681bb15f406e859483b7091c0ed8208847f08fc11d82ee862b088c08a431381a203aa179c34f0639080600e80b5033504ee131844e815b02b42e784e8815b02b417984e6815b10ec21e838502a206840d2811b0606139419584e1040204ec18480ad060e0daa09dc5b302ae063c09d81ca85e70c9c2728255829217ca0f6c307063d07461cb828e820f041c2e5418d811e063412a83d707a104f60b3813d066507361a48358801f07a4007400d87de003203ec00308ca01f41bc837b08ce0b3c22a412b88260f7c20883e702560bcc04781d0801f10ac0f6833b086100360f6847b06761242001c1cd091a00ec01c8037000600340078325062907362428039006e067c0dc803502b6061c14a8191087e073419e84a4839b115c21181cd0625121601c803706ca0692189c48d062607840f683af0909041e083840a87cb0b1c1f245558366066a18ac387097e069413e8554836f008c02241a9836e06a2082c26f01660a1c2de810482f705ec04e430386060c522c2c04301a203a22b1c05100ae08d2259c05300ae0ae2152c0d5054a092c15142978b520a5c2d340638122018a0d1c365034511f61c380d10549047e08f81ca881f11f4259856284fb0e1c13e40e581ca103a2c0c3470669091612282e88af3179415b417782ee059a2aac0370039092e12582068aa306f40e744bf834a02b41b544bb86720d340b3439d86de0e72080c36f020105fe0d2817f034112ce167855082ff05fc08d81ca876f0e1c1db44af870e1752154c0d7055112a6054836a822304440e5440f86e215721fac26304390e6e184819884a70dd416a827104a60e6a1f2c1e907c90a6e1fa829a811b0234034429d86de0a72191c419081e107a184c143028e0072100c38502a20c24100832282770eac1a7813b06b202841ab439f86ea09c416a8253073d127e16481fd83fa0e7a178c2cb05e10b9e15182a504960b9a1fcc07305d10e761ce838a84fb09f41b542ab859a0dbc2f783f9083e0aac2e980ed037203fa24cc12905e112262db838a855709bc15544278416109a1dfc035006e03aa109c5dd0596084a10cc3bf043111fe09382f088430b34210447d85aa0b342aa447985aa154a23ac41b071511be13a82bf0519118e012823688a306440b8444f87620d5a221c2cf07350f0e0ca83c286830d041ab415f872e057a220c15306b5109616785c88847082c237440d858e1032210c2cf0a9d0ac609382b0881f0dbc2f7440d83e20a32203c20b08f10fee1058450822f045c0e5421387ee084a1f8c27d00390f2e2ef838a85b70b141d882da877b07140d143b784fe0daa0e6c3f107be07321dac26d07690a7614e838a876b0dcc1da437f84ba07ac10c437783220d7a11ec27b03c505f616083ca82e30ec41de409f8226027a09dc3ab06fd04360be813a81ff06cc0d74065812e019207dc0fb01fe1662072c37706e60dd42bc40a58046029407280c280970464025405f861608841994027804e017a080c3b7073503ee08080fb0b09031e03d806d026100f601b8594805f0b041194001847a00bc0868297084602240b883e1018e0ee4000803c8417082c01a857c864b0da41b282a486430c941b28320841700ec10543a98b2603742ce420b8416169a1c6c36f0735039e09080e680fb16a403e807b007600dc1c683a905d20b9c1bd827b05490e3603e807b071e0e341bc82e886fb00e401b837d03490a162e2828487db00e401b81a48023002c0088015003616b414843e3849a081a1d1c38307450dfe1a7837f07410f7613983d5870e0daa1e6c38705450f2e1118234853f0e1c14f43a7808603a21d2c02700cd0e6605985d087030cf425942ff858a0bfa15ec33f0579090e02b805504850c560a4831481fb163c2c680fd0b010d7621e805700aa0d721b0c04d05e10d7619d824308810bfe02b805104be08ca15ec05700aa0cf415e42d980ae014c15f82d885fb014402a816c85b309d415c4145836e051215ec24308f9)) (q (ReplayFast.packedGroup 6 0x144c047852b059e11fa047c055064e0cac29982dd03720a7416482cd047a14ba019c36f0796061c0b8400f8252172c20883c50066104c1ef83e706de11fc17a83cb039e0b4c168808f037e003a0b9c5cb08260f7c20883e702520dbc23f833d05ea0f2c0e782d1067606fc0c6415b824e10920a8c33d098504f609e8336814f09d415f8017802e029c15c412f84f60b84154412d89ee016c2a0406f80de0fe2011c1ef043e008c148412184b6099c042408d8182023204bc3b1000a097c16d809700fd033626c80b30a95027613b84d080ab05441c2805480e309cc00280430536078c06682310626080c0ff801d00e202740a6815a820f16bc20583eb061e0eba006c2cf0019022e0218313025e04b4045814f095d022e002808b010a080c2df410185aa0dcc2d883f3071a0c6c13840cb808605640b780050196007405a83a6811b02e400e408786e2040414e848908ea041c1a28343038608a4046403f824e0f2c1c5857d0822104c043804107ce0f7c1dc82f508fe17040b9803e81970014021816f02b2032c00e411983d20462074c369024208c407480cb007105660a6814302b10176077805c82df051c0db4165859e04020abc12702630b3c11a4099814e030a040c22102dd01fe1d8825f058a0c02038c07100fd01ce0398081026101160ac815701320112000c001050104e60008214826f0004127412180020a3a05bc001016d038600080e0812f000404b410f80020f0a028c00100a103e6000820481d7000407c40dd8002071a063c001048100b6000802c8123000404840a1800205ea04fc00106110276000809c810b0004042408b8002096200ec001003901f600085ac80f70dcc2f7406d867e138a02ec2cb050900f60e6835700020e0c1d180a1074100be000831501ea0abc11181ad034e0cdc0c2826100ba00ba01dc00102ca07cc0be40398002179a01bc0b500020e6a01ac1cf0472023c0b9810f001f0ecc19f8068801b04a411a40038776022a000c20b007600040da80c7001a082c036800f08590006063806d001a10b401d8037000209cc19283d480030df4063800d0866000c21785af08220f9c1b9807d024e000423f400d81ba082c01d8039006e00d401e8247053600340c9403d806a01b41588482806b00d401b820b01d600ec03d8297007901ee01d8035013e0872036c0c704160df403e803b006e00d4036843300f604dc14180eb0162048409c826f04da128c24d82d7054104e60e7803b006a0f641f5828903c2098c10b413786fa01b4063843301bb04e41df407b807200dc0dc819e80db00d4105806d000600ec1fa406d818e01b409083bf006e00e40cf81b9090a091c1ea83ed085e0e0c191843480db0bb403d806d01ba04dc2d040dd85da03741f6836d08ea0006063807d007600e401b8035027216442cf859b0af600041e540dd807600dc1508283059202c41b04087810e02241e540c7806e00d406e80db018d082e15b807b00da04c401b8039033e06e4090807d06fa101c10582b104d211aa15bc037006a03ac06e84268567049c11542b1807212ba03ec3fb00fa118401c803b05620c8203ec039006a056c0c8843707f601f401d8035064e116c1bf82b2856300d415842b3867e114a158c15b06aa087203ec465075a0e4403e838e855b06cc0f542a385860c5a14cc0ef04250a0e01a803701d109f603a82bb0395093e13e824e85030dac10ac28305020072089c30102260bea0dac263042905b60da816102d90a4e23c8570851f0c2c18680b6851b09ec151422f85fa12ca0e6c3ab0399009e1198027045d03ce079853f067e13d2079c33d01e502b619e833b01590a1e206836905bd0416092810483a709cc146829b03c6074c12542858562171a07bc2cd01de03da0c1c38703060d4213cc0ab062908461e283e701c6084417a4017802e0ae2138c27105aa0a6205ec40f0ad502de05b80bd003909de094823a84d70dd4221426581120102072c38906de0392123c367034906ae0d585da848702fc17b423b8aa20f6c2e54235883616ba118c0bd03de0a42059c0b30769086e09185af07b61542100c0ef037a03da070c2010176066a025c22300960a0c061802b004a05f204bc09706bd00ce019803101c108360de8418834f179c19c411984ea088c025829281f30f3414f80d5055903de2e9841d07a60fdc0d3401781ee03e408c82b28013002400b80c2840b02a41f84051858602fc147827704f201420c0c40f0ae9059e00d81670302017a0f6c31b053107ae1d8826483af033c1de41c7869a10120dbc0bb0339037606e85a082cb05f40f3801d061a0594111833882df0e4c11783cf046900fe11c810f07c1007e00f820d007d022e11d817505d500b60eb802c807f022c01f409b832a0d7c04d815c82d30e0c1d581c70bed00a60cc819b0052030a0a2c4c1067e133207dc517037a1402079c33b09d101e607980fe80ab0d1c0f64053813606da028c30903390016121831d000a0c9c0288055067a091c222405180aa014418e8005064e015410d825d048e05a2028c24700a50016002805105761134077816f08be113403b8075039612e416e81bd073e1252028c145057a0c7402a805103d6014418e80fb08da0ca418184a080a70c7418f8473065212c2028c05300ae0b0415b82c9022a09ec13582d9063a) (ReplayFast.packedGroup 6 0xca429a837101b6007a001c041007e000c006802d065200c428884c70266049402181310a31010e20a8515035216cc26e814700b6019c2c4403f807e01060018133024e168201fc003001a00b419480310a22131c01f8519059e0ca4288836307fa06a408084dd0a360cfc15f81190a2900fe20a851503520cfc26e400380aa00340708003005a00c41b8832902ae036c249848f0a52007e021803e80070034016832900621444038800306521444020851500860154002833f09ba06440b6816101d201840ed83388007144402085150a320b3c021845908ba036c00284fb067e13740c8815d0282007c171851b0afe169407b80ef04ca02240e182530006084a00fc049014e11bc0ea80b6801b00c400f800d0a8e154c02380b309a9011e023802d065200c400685310086151c00f85530ae200140d4816f02b2155427780b10ba20fa419f810100b9011e018800d0a3a14242b8802d065214c4021801f000a06a40b7815909de011c100833f00bb1584037853a808f0b24149856102720abc19f853a801b007c0188047001a003e066855a801b011c018801f00ba003c267800d0a89003e018802d003e011c02e8371065201a40318493001e1342034c069059e17bc200841f093208342624069813a141202ec4c70a2e146416783990b860d8a023c01f00ba01a4018802d065214d4021855b0a4200140938555035205bc0ac807b01620f24200810b05e20bd4096856904a2011a034c05d0062007c0168069010e055c2a24087805a018c0168329006200142948043035205bc0ac818f055613ac2a78091038a021a048c4eb00f2021e090833f008e14e2034c5170a32018e13682cf06e21554058807b0ba2107c1f4826b07e607b202ec031003e00b4194806900c614d4287854b0ab6010c0d4816f02b2021c02e8568810f13dc002833f00de1502031c031005a007c034837100c603ec0be854480c700b41b8803100c6108404382010a0a04041fe847e810f141c0de80ca80c706a40b7802d06e20ca40188005010e06f4048804302b204e405181f700c608ac05880c501cd028e0de84eb024e07f416482af067e14e2048c2b30a51021e0b781a9005a0ca4018800509fa136c021833f02b213fc037c25d008d01a600f802d065200c422e852109f6116428b8519059e021a023c139055e0b04111802f80de009a00fc02d065200c40028047003e15c42988547005e16cc2aa81b3028e050c0588029026e05e40488560803f01a4023802d06e20ca40188005003e14d426c854b0716102c2d981b307d6051c0a1802901fa04dc0488568803f02ac0348047005a0dc4194803101ca0a5407a8129071611d4205841105a60fac1e283e705ea15540d980b10052037c071828b014603241e0801e81eb001426485b303660aac0a381430052134c048813681cb121c00784ce815701a4023802d065200c400285110a42145c2d981b3028e050c15581370a3600a4048c387000a006407a80d50122060c0d881a5038a0484197844080d3011c00284af029a15540b780b5009b00e409b4047805a0ca4018804d0a1215c428e8531008e1354091823a809b00b41b883290062013405584d90a1e148425b84b5025211d40d4838b079613dc2088413067e062c0c483e707be0bd40e78239037601a2055c3710652039405582770896003a055c4c5037a049c07b81fd09a60b2405540e586e213ec0d484dd0a2e131c08281250a3609ec05582c903fa0cfc0dc851504f20d42055c387051a0354055815f00510136016832900620154023853509fa14440de82dd095e053c07b81170396047c296822d021204ba023c043031e0442016c03100aa15dc2b6802d0aae0b3c07c851e805b0134018805501ca142c2bb856d0a3e011c002838701c2135c09485cb082216cc2aa83c5028602c405c813301be038c016800f018a083c1d440e180e2078c14d81df04950136018805501ca142c2bb836f0ada147c00285490b6615540d981a9028e050c05882ab09e6159409c804d01c2056c2ab404d8a3e0dbc256804709ae04a42e5804d079611d419f841105ea062c0c482d305a2084403440e1870e038416e81dd0372049c24f835281cb00c402a851f0aee15b413b84d7037a0dbc09380f703fa08ac2b282c9047a155a047c33f0a7900c602a8327030e0c9c02a818500620cac193805502e6011c00781a902a1008e01180668063023c193805501ca00bc018855d020e1534020833b0a8500c602a832700620612020c25d03d205aa018c08f01ca05cc1b78055005e010c06d832b064e05ec16780db008e16bc0b2857d053a10440958175006201040e083e7077208fc1f0417b808e125c01f40f9824e08d2017c043031e00141c380d100e2161425782dd03ae053409085bf02d607fc01581fb01f200bc17340e5811e010c0c7832700aa04440bd857300aa0c9c25e852301ca010c06d8047065600fa0c3c1a9067a13e20bdc173011e010c0c78111064e01540bd818583520cf4278417b802205ea0bec2cf0197049c0fe4011817e032c0f2801082f70c9c02a817b059e0dbc193812708fe07f41ff830f037a0fac1d7850282f706a419e84ec82e70c9c02a833d0352137a088c0430626044416e408f80aa0c9c19585130a6614dc04781730995023e2e5841107ce0154193832b0a66))) (q (q (ReplayFast.packedGroup 5 0x14e0a78335066e0724130825d018e012c06b8324808b05340224025872e0e541198135012a00940ec8318808f09740298058802706942f08012804f0e5c1ca81c90662026c0134015802a015c0358563004e09740fc401d8072011c00e404d82de0b742578031029a013202cc35502b9005e08685bb02ee01640cf4001845e00e40008367002e089c112801d029a04fc0b18061033e0294067810f02a9018608b811f0569017603a803105de03640d1402183a2066a009c1a1033a16cc2ec805c800f004c00380a901aa008407583510306047a000c001029a05fc09f405d834a01660528154805304e4014405183660aec06080510119012e08480590036012a027c1490339002e005803e805f0c6402781f906ca011a014c223055e00a4122802e808f059c023404b8616012a02dc36905de01f202cc20707c60424041813c80a3079c0408416809712ec199404385c6010a024c2ef026d011e1108338808716a4020c40f030202f4165855e805700ac011403f805607e2005c0190016030a01ec26307620c5c08985e880770b141d882db04be08240898248806f0b1c121403580fe024c12f82a680670b04025403180ee09f2016c1b3006e1552008c25d082a0b1c0f4801107c900a609c80f10229008e25480c2800709540014021870e0a9200fc1f102961032007c26104ae0212001c00d0052007c001800f00aa008c04b81a9004100a60078003000a0142010c021065201b42924021811e13ca00fc32b064e003c0018055012e008400f802385860ec400282630546044c039810f02e1008602a8003001e025c1958327004200c400f40218586022c0e9400f805a000c011845100aa00840188097006a003c0a281230065008601680030046098c2288097004200a40dc83b10b1604b41a0839c8053022c13183b1000a0d4406a813b00520e5c201831701420bea01ac4dd067e1452010c3a50042087a018c263076216fc0b5824d05f100b6001802308a2025c05640238046000c01683290352138c04b833f0a4900b602a8023000606a42798097011d008e1958055064e000c04b801f8676149a008c1db043208da001c003001b0eac00283490079000e01880030ae200b419485310a3a0034002801109aa04cc091801f0aa616bc10d840b0812104c28483c702020f7c2b081cf037206a42aa80ff09de02c405c80ed067e040c29d80590075007e26a812304e6105429d81a909de016c2c38065004500460188003005a0ca429880110019000e0168371065200c40018521096e12d400f84d90716104c1ef841107ce04a41b182f5006a0f2a00fc031000612d425b8521005a) (ReplayFast.packedGroup 4 0x6a401d80170046001c0044001802200340d4803b000600640008143028e065c0f5800b016a001400e400b8066010a000c019002200ec00681a9000606642f98397001602d405d8001002a007401c801b029a04fc013825104ba097c01f82e3008216ac02483110b45002e00885f3001a06641cb8395003206a401d80030066010c005803d03b1002e00580348033004401d800d0352000c0cd819d009e0e5c0a18147004a00bc00a801d005600a402140118032030405c803b002200dc1c3801f0352000c1838046802300340d4803b0022006405c80c1017e00c40a18044803306740a181470031012628685670ab20a642b7402382920a1c172830503ea008c0ce403b8b9e06a401d40478072046c1b5814d00b500ee001825501e5001e0a381430076065c00380c2807700840a9814f028e050c0248369033600941cb840300960a7c00a800f023a0c92018c05d003900ae12f85b90075009612e81470286066c1cb8403039200540ca8153003a03740698247033e06ac0574021828e050c1c38049034a068418580d50062027a003c19b00920c2c003401980b6008200bc2dd095e03440268031029e006405a827f015e00b408b4013838a01e2004c3870b6606640ce80090026005c029804700120e1c1cb802500ae0cb409b802b08c5)) (q (ReplayFast.packedGroup 2 0xec02880390042005c04c80d50306054c0d881af065e0714007835a800700040b4803b055a06cc0cc814702860aec002802d00be0d2c001801302720ba415740038076000415681690006010a002c03b00020ab40d481b30332050c0cd8051000605a40a380c3013202a418a80428003003400083870022) (ReplayFast.packedGroup 0 0xaa173c0008169057606cc0cc81470286000c09b819b0352))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11079 : (runProg 5 (evenMask 217) (s11079,get4 s11079 0) p11079).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1.H4 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  intro h14 h28 h30 h44 h46 h54 h64 h78 h84 h90 h91 h96 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u91 (R u90 (R u84 Z1422 84) 90) 91)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u122 := (R (R (R (R Z6554 u28 28) u44 44) u92 92) u108 108)
  have u125 := (R (R (R (R Z6556 u28 28) u44 44) u92 92) u108 108)
  have u52 := (R (R (R (R (R Z7764 u28 28) u44 44) u92 92) u108 108) u116 116)
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s11079 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1794,Z3760,(R u1 Z5 1)⟩,⟨(R u71 Z331 71),(R u121 Z2126 121),Z4536,(R u71 Z331 71)⟩,⟨(R u14 Z663 14),(R Z2506 u108 108),Z5545,(R u14 Z663 14)⟩,⟨(R u71 Z1171 71),(R u121 Z3056 121),(R (R Z6891 u28 28) u92 92),(R u71 Z1171 71)⟩⟩,⟨⟨(R u65 Z62 65),(R u117 Z1903 117),Z3885,(R u65 Z62 65)⟩,⟨(R u71 Z370 71),(R Z2237 u108 108),Z4632,(R u71 Z370 71)⟩,⟨Z758,(R Z2662 u116 116),(R Z5642 u96 96),Z758⟩,⟨(R (R u91 (R Z1389 u89 89) 91) u92 92),(R Z3258 u125 125),(R (R (R (R Z7449 u28 28) u44 44) u92 92) u108 108),(R (R u91 (R Z1389 u89 89) 91) u92 92)⟩⟩,⟨⟨(R Z166 u20 20),(R u71 Z2007 71),Z4232,(R Z166 u20 20)⟩,⟨(R u90 Z486 90),(R u126 Z2382 126),Z4778,(R u90 Z486 90)⟩,⟨(R u84 Z891 84),Z2825,Z5742,(R u84 Z891 84)⟩,⟨Z1563,Z3422,Z1563,Z1563⟩⟩,⟨⟨(R Z295 u78 78),(R u120 Z2072 120),(R Z4450 u96 96),(R Z295 u78 78)⟩,⟨(R (R Z571 u28 28) u44 44),Z2440,Z5247,(R (R Z571 u28 28) u44 44)⟩,⟨(R u117 Z1058 117),(R u57 Z2940 57),Z5817,(R u117 Z1058 117)⟩,⟨Z1712,Z3620,Z1712,Z1712⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1817,Z3858,(R u65 Z22 65)⟩,⟨(R u7 Z340 7),(R (R Z2161 u46 46) u58 58),Z4571,(R u7 Z340 7)⟩,⟨(R (R (R u14 Z677 14) u30 30) u46 46),(R u121 Z2547 121),Z5566,(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨Z1184,Z3071,(R (R Z6942 u44 44) u108 108),Z1184⟩⟩,⟨⟨(R u65 Z69 65),(R u54 Z1936 54),Z4004,(R u65 Z69 65)⟩,⟨(R u65 Z422 65),Z2241,Z4655,(R u65 Z422 65)⟩,⟨Z777,(R u52 Z2674 52),Z5674,Z777⟩,⟨(R (R Z1471 u30 30) u61 61),(R u126 Z3291 126),(R (R (R (R Z7763 u28 28) u44 44) u92 92) u108 108),(R (R Z1471 u30 30) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R u71 Z2018 71),Z4376,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z519 u27 27),Z2401,Z4843,(R Z519 u27 27)⟩,⟨(R u90 (R u84 Z905 84) 90),(R u120 (R u117 Z2853 117) 120),Z5774,(R u90 (R u84 Z905 84) 90)⟩,⟨Z1594,Z3454,Z1594,Z1594⟩⟩,⟨⟨(R u7 Z317 7),(R u120 Z2076 120),Z4476,(R u7 Z317 7)⟩,⟨(R (R Z596 u92 92) u108 108),Z2452,Z5266,(R (R Z596 u92 92) u108 108)⟩,⟨(R u54 Z1086 54),(R u121 Z2961 121),Z5827,(R u54 Z1086 54)⟩,⟨Z1749,Z3707,Z1749,Z1749⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u52 Z1837 52),Z3863,(R u65 Z27 65)⟩,⟨(R u71 Z361 71),(R (R Z2186 u108 108) u122 122),Z4598,(R u71 Z361 71)⟩,⟨(R u71 Z739 71),(R u54 Z2579 54),(R Z5592 u96 96),(R u71 Z739 71)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R (R (R (R Z3123 u92 92) u108 108) u116 116) u122 122),(R (R Z7192 u28 28) u92 92),(R u120 (R u84 Z1221 84) 120)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1973 u118 118),Z4026,(R u7 (R u1 Z89 1) 7)⟩,⟨Z440,(R Z2321 u61 61),Z4676,Z440⟩,⟨(R (R Z805 u78 78) u96 96),(R u117 Z2761 117),Z5687,(R (R Z805 u78 78) u96 96)⟩,⟨(R (R Z1498 u89 89) u125 125),(R u126 (R u120 Z3304 120) 126),(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z2030,(R Z4422 u96 96),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u91 Z529 91),Z2409,Z4870,(R u91 Z529 91)⟩,⟨(R u91 (R u84 Z952 84) 91),(R u120 Z2859 120),Z5794,(R u91 (R u84 Z952 84) 91)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z3551,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R u57 Z2095 57),Z4488,(R u71 Z321 71)⟩,⟨Z638,(R (R (R Z2477 u44 44) u46 46) u64 64),Z5293,Z638⟩,⟨(R u7 Z1135 7),(R u57 Z3020 57),Z5842,(R u7 Z1135 7)⟩,⟨Z1755,Z3715,Z1755,Z1755⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1867 u116 116),Z3880,(R u65 Z32 65)⟩,⟨(R u71 Z366 71),(R Z2210 u44 44),Z4603,(R u71 Z366 71)⟩,⟨(R u71 Z746 71),(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z5619 u96 96),(R u71 Z746 71)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R (R Z7303 u44 44) u108 108),(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u7 Z1986 7),Z4208,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u90 Z476 90),(R Z2346 u125 125),Z4692,(R u90 Z476 90)⟩,⟨(R (R Z810 u78 78) u96 96),(R (R (R u117 Z2770 117) u118 118) u125 125),Z5719,(R (R Z810 u78 78) u96 96)⟩,⟨Z1553,Z3351,Z1553,Z1553⟩⟩,⟨⟨Z247,Z2061,(R Z4445 u96 96),Z247⟩,⟨Z541,Z2430,Z4893,Z541⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),(R u120 (R (R Z2926 u116 116) u118 118) 120),Z5805,(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨(R u65 Z1695 65),Z3615,(R u65 Z1695 65),(R u65 Z1695 65)⟩⟩,⟨⟨(R u71 Z326 71),(R u121 Z2119 121),Z4506,(R u71 Z326 71)⟩,⟨(R Z650 u78 78),Z2489,Z5306,(R Z650 u78 78)⟩,⟨(R u71 Z1163 71),(R u121 Z3045 121),Z5868,(R u71 Z1163 71)⟩,⟨Z1762,Z3737,Z1762,Z1762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1796,Z3762,(R u65 Z19 65)⟩,⟨(R u71 Z332 71),(R u121 Z2128 121),Z4554,(R u71 Z332 71)⟩,⟨(R (R u14 Z673 14) u30 30),(R u121 Z2535 121),Z5546,(R (R u14 Z673 14) u30 30)⟩,⟨(R u71 Z1172 71),(R u121 (R u91 Z3057 91) 121),Z6917,(R u71 Z1172 71)⟩⟩,⟨⟨(R u65 Z63 65),(R u117 Z1905 117),Z3939,(R u65 Z63 65)⟩,⟨Z387,(R Z2238 u108 108),Z4642,Z387⟩,⟨(R u14 Z770 14),(R Z2663 u116 116),(R Z5646 u96 96),(R u14 Z770 14)⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u92 92),(R Z3259 u125 125),(R (R Z7561 u44 44) u108 108),(R (R u91 (R Z1390 u89 89) 91) u92 92)⟩⟩,⟨⟨(R u84 Z187 84),(R u71 Z2010 71),Z4235,(R u84 Z187 84)⟩,⟨(R Z488 u78 78),(R u126 Z2386 126),Z4779,(R Z488 u78 78)⟩,⟨(R u90 (R u84 Z892 84) 90),Z2842,Z5746,(R u90 (R u84 Z892 84) 90)⟩,⟨Z1569,Z3425,Z1569,Z1569⟩⟩,⟨⟨Z296,(R u120 Z2073 120),(R Z4451 u96 96),Z296⟩,⟨(R (R Z572 u28 28) u44 44),Z2448,Z5252,(R (R Z572 u28 28) u44 44)⟩,⟨(R u117 Z1062 117),(R u57 Z2947 57),Z5821,(R u117 Z1062 117)⟩,⟨Z1729,Z3672,Z1729,Z1729⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u52 Z1828 52),Z3859,(R u65 Z23 65)⟩,⟨(R u7 Z341 7),(R (R (R Z2162 u44 44) u46 46) u58 58),Z4572,(R u7 Z341 7)⟩,⟨(R (R (R u14 Z678 14) u30 30) u46 46),(R u121 (R u117 Z2550 117) 121),Z5572,(R (R (R u14 Z678 14) u30 30) u46 46)⟩,⟨Z1196,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z6997 u28 28) u44 44) u92 92) u108 108),Z1196⟩⟩,⟨⟨(R u65 Z70 65),(R Z1946 u46 46),Z4006,(R u65 Z70 65)⟩,⟨(R u65 Z424 65),(R (R Z2318 u46 46) u61 61),Z4656,(R u65 Z424 65)⟩,⟨Z778,(R u52 Z2680 52),Z5675,Z778⟩,⟨Z1476,(R u126 (R u120 Z3292 120) 126),(R (R Z7812 u44 44) u108 108),Z1476⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u71 Z2021 71),Z4399,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u91 Z522 91),Z2402,Z4844,(R u91 Z522 91)⟩,⟨(R u90 Z908 90),(R u120 (R u117 Z2854 117) 120),Z5778,(R u90 Z908 90)⟩,⟨(R Z1603 u96 96),Z3456,(R Z1603 u96 96),(R Z1603 u96 96)⟩⟩,⟨⟨(R u71 Z318 71),Z2083,Z4478,(R u71 Z318 71)⟩,⟨(R (R Z597 u92 92) u108 108),Z2453,Z5279,(R (R Z597 u92 92) u108 108)⟩,⟨Z1104,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),Z5837,Z1104⟩,⟨Z1750,Z3708,Z1750,Z1750⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1845,Z3864,(R u65 Z28 65)⟩,⟨(R u71 Z362 71),(R Z2187 u122 122),Z4599,(R u71 Z362 71)⟩,⟨(R u71 Z740 71),(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z5593 u96 96),(R u71 Z740 71)⟩,⟨(R u120 Z1224 120),(R u126 Z3202 126),(R (R Z7249 u28 28) u92 92),(R u120 Z1224 120)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1974 u118 118),Z4042,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u14 Z453 14),(R Z2342 u125 125),Z4688,(R u14 Z453 14)⟩,⟨(R (R Z807 u78 78) u96 96),(R (R (R u117 Z2766 117) u118 118) u125 125),Z5688,(R (R Z807 u78 78) u96 96)⟩,⟨(R u126 (R u90 Z1533 90) 126),Z3318,(R u126 (R u90 Z1533 90) 126),(R u126 (R u90 Z1533 90) 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z2041,(R Z4426 u96 96),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u91 Z531 91),Z2411,Z4877,(R u91 Z531 91)⟩,⟨(R u84 Z997 84),(R u120 Z2860 120),Z5796,(R u84 Z997 84)⟩,⟨(R u65 Z1689 65),Z3591,(R u65 Z1689 65),(R u65 Z1689 65)⟩⟩,⟨⟨(R u71 Z322 71),(R u121 Z2112 121),Z4492,(R u71 Z322 71)⟩,⟨Z641,(R (R Z2479 u44 44) u64 64),Z5298,Z641⟩,⟨(R u7 Z1137 7),(R u57 Z3021 57),Z5846,(R u7 Z1137 7)⟩,⟨Z1756,Z3716,Z1756,Z1756⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z1868 u108 108) u116 116),Z3881,(R u65 Z33 65)⟩,⟨(R u71 Z367 71),(R Z2212 u44 44),Z4614,(R u71 Z367 71)⟩,⟨(R u71 Z748 71),(R u52 Z2619 52),(R Z5626 u96 96),(R u71 Z748 71)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),(R (R Z3232 u61 61) u64 64),(R (R Z7413 u28 28) u92 92),(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u7 Z1987 7),Z4210,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u90 Z480 90),(R Z2347 u125 125),Z4703,(R u90 Z480 90)⟩,⟨(R u65 Z849 65),(R u62 (R u54 Z2789 54) 62),Z5732,(R u65 Z849 65)⟩,⟨Z1556,Z3353,Z1556,Z1556⟩⟩,⟨⟨(R u14 Z267 14),(R u120 Z2062 120),(R Z4446 u96 96),(R u14 Z267 14)⟩,⟨Z546,Z2433,Z5229,Z546⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),(R u120 (R (R Z2927 u116 116) u118 118) 120),Z5806,(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨(R u65 Z1698 65),Z3616,(R u65 Z1698 65),(R u65 Z1698 65)⟩⟩,⟨⟨(R u71 Z327 71),(R u121 Z2121 121),Z4518,(R u71 Z327 71)⟩,⟨(R u14 Z653 14),(R Z2501 u108 108),(R Z5515 u96 96),(R u14 Z653 14)⟩,⟨(R u71 Z1165 71),(R u121 Z3047 121),(R (R Z6783 u28 28) u92 92),(R u71 Z1165 71)⟩,⟨Z1763,Z3741,Z1763,Z1763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z1813,Z3763,(R u65 Z20 65)⟩,⟨(R u71 Z333 71),(R (R (R Z2157 u44 44) u46 46) u58 58),Z4562,(R u71 Z333 71)⟩,⟨(R (R (R u14 Z675 14) u30 30) u46 46),(R u121 (R u117 Z2538 117) 121),Z5553,(R (R (R u14 Z675 14) u30 30) u46 46)⟩,⟨(R u71 Z1175 71),(R u121 (R u91 Z3059 91) 121),(R (R Z6928 u44 44) u108 108),(R u71 Z1175 71)⟩⟩,⟨⟨(R u65 Z66 65),(R u117 Z1911 117),Z3955,(R u65 Z66 65)⟩,⟨(R u65 Z415 65),(R Z2239 u108 108),Z4650,(R u65 Z415 65)⟩,⟨(R u14 Z771 14),(R Z2664 u116 116),Z5657,(R u14 Z771 14)⟩,⟨(R (R u91 (R Z1391 u89 89) 91) u92 92),(R Z3260 u125 125),(R (R Z7727 u44 44) u108 108),(R (R u91 (R Z1391 u89 89) 91) u92 92)⟩⟩,⟨⟨Z189,(R u71 Z2012 71),Z4236,Z189⟩,⟨Z493,(R u126 Z2388 126),Z4820,Z493⟩,⟨(R u90 (R u84 Z901 84) 90),Z2843,Z5755,(R u90 (R u84 Z901 84) 90)⟩,⟨(R u91 Z1591 91),Z3437,(R u91 Z1591 91),(R u91 Z1591 91)⟩⟩,⟨⟨(R Z297 u78 78),Z2074,(R Z4462 u96 96),(R Z297 u78 78)⟩,⟨Z574,Z2450,Z5262,Z574⟩,⟨(R u117 Z1067 117),(R u121 Z2955 121),Z5823,(R u117 Z1067 117)⟩,⟨Z1740,Z3689,Z1740,Z1740⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1831,Z3860,(R u65 Z24 65)⟩,⟨(R u7 Z343 7),(R (R Z2183 u108 108) u122 122),Z4594,(R u7 Z343 7)⟩,⟨(R u7 Z723 7),(R u121 (R u117 Z2551 117) 121),Z5575,(R u7 Z723 7)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R Z7058 u28 28) u92 92),(R (R Z1205 u20 20) u56 56)⟩⟩,⟨⟨(R u65 Z71 65),Z1963,Z4010,(R u65 Z71 65)⟩,⟨(R u65 Z428 65),(R (R Z2319 u46 46) u61 61),Z4673,(R u65 Z428 65)⟩,⟨Z791,(R u117 Z2757 117),Z5681,Z791⟩,⟨Z1487,(R u126 (R u120 Z3301 120) 126),Z1487,Z1487⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u71 Z2022 71),Z4400,(R u7 (R u1 Z206 1) 7)⟩,⟨Z523,Z2404,Z4853,Z523⟩,⟨(R u91 (R u84 Z945 84) 91),(R u120 (R u117 Z2855 117) 120),Z5782,(R u91 (R u84 Z945 84) 91)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z3458,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R u57 Z2086 57),Z4484,(R u71 Z319 71)⟩,⟨Z599,Z2454,Z5280,Z599⟩,⟨(R Z1126 u118 118),Z3018,Z5838,(R Z1126 u118 118)⟩,⟨Z1752,Z3710,Z1752,Z1752⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1865 u108 108) u116 116),Z3866,(R u65 Z30 65)⟩,⟨(R u71 Z363 71),Z2189,Z4600,(R u71 Z363 71)⟩,⟨(R u71 Z742 71),(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z5602 u96 96),(R u71 Z742 71)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R u126 Z3203 126),(R (R (R (R Z7253 u28 28) u44 44) u92 92) u108 108),(R u120 (R u84 Z1227 84) 120)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1975 u118 118),Z4046,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u90 Z469 90),(R Z2344 u125 125),Z4689,(R u90 Z469 90)⟩,⟨(R (R Z808 u78 78) u96 96),(R (R (R u117 Z2767 117) u118 118) u125 125),Z5697,(R (R Z808 u78 78) u96 96)⟩,⟨(R u126 Z1535 126),Z3337,(R u126 Z1535 126),(R u126 Z1535 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z2053 u56 56),(R Z4434 u96 96),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u91 Z535 91),Z2413,Z4883,(R u91 Z535 91)⟩,⟨(R (R u84 Z1017 84) u92 92),(R u120 Z2914 120),Z5800,(R (R u84 Z1017 84) u92 92)⟩,⟨(R u65 Z1692 65),Z3596,(R u65 Z1692 65),(R u65 Z1692 65)⟩⟩,⟨⟨(R u71 Z324 71),(R u121 Z2115 121),Z4495,(R u71 Z324 71)⟩,⟨Z644,(R (R (R Z2480 u44 44) u46 46) u64 64),Z5301,Z644⟩,⟨(R u7 Z1149 7),(R u57 Z3030 57),Z5852,(R u7 Z1149 7)⟩,⟨Z1757,Z3722,Z1757,Z1757⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z1869 u108 108) u116 116),Z3882,(R u65 Z34 65)⟩,⟨(R u71 Z368 71),Z2232,Z4628,(R u71 Z368 71)⟩,⟨(R u71 Z749 71),(R Z2660 u116 116),(R Z5632 u96 96),(R u71 Z749 71)⟩,⟨(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),(R (R Z3233 u61 61) u64 64),(R (R Z7445 u28 28) u92 92),(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122)⟩⟩,⟨⟨(R Z162 u20 20),(R u7 Z1995 7),Z4212,(R Z162 u20 20)⟩,⟨Z481,(R u126 Z2377 126),Z4705,Z481⟩,⟨(R u65 Z856 65),(R u62 (R u54 Z2790 54) 62),Z5738,(R u65 Z856 65)⟩,⟨Z1557,Z3382,Z1557,Z1557⟩⟩,⟨⟨Z286,(R u120 Z2068 120),(R Z4447 u96 96),Z286⟩,⟨Z551,Z2435,(R Z5241 u96 96),Z551⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),(R u120 (R Z2928 u118 118) 120),Z5810,(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨(R u65 Z1700 65),Z3618,(R u65 Z1700 65),(R u65 Z1700 65)⟩⟩,⟨⟨(R u71 Z329 71),(R u121 Z2123 121),Z4532,(R u71 Z329 71)⟩,⟨(R u14 Z654 14),(R Z2503 u108 108),Z5526,(R u14 Z654 14)⟩,⟨(R u71 Z1167 71),(R u121 (R u91 Z3048 91) 121),(R (R (R (R Z6844 u28 28) u44 44) u92 92) u108 108),(R u71 Z1167 71)⟩,⟨Z1764,Z3758,Z1764,Z1764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1814,Z3854,(R u65 Z21 65)⟩,⟨(R u7 Z339 7),(R (R (R Z2159 u44 44) u46 46) u58 58),Z4567,(R u7 Z339 7)⟩,⟨(R (R (R u14 Z676 14) u30 30) u46 46),(R u121 (R u117 Z2544 117) 121),Z5560,(R (R (R u14 Z676 14) u30 30) u46 46)⟩,⟨Z1182,(R u121 (R u91 Z3060 91) 121),(R (R Z6936 u28 28) u92 92),Z1182⟩⟩,⟨⟨(R u65 Z68 65),(R u117 Z1914 117),Z4002,(R u65 Z68 65)⟩,⟨(R u65 Z418 65),(R Z2240 u108 108),Z4652,(R u65 Z418 65)⟩,⟨(R u14 Z774 14),(R u52 Z2668 52),Z5658,(R u14 Z774 14)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z3261 u125 125),(R (R (R (R Z7750 u28 28) u44 44) u92 92) u108 108),(R (R Z1470 u30 30) u61 61)⟩⟩,⟨⟨Z194,(R u71 Z2016 71),Z4248,Z194⟩,⟨Z515,(R u126 Z2391 126),(R Z4832 u96 96),Z515⟩,⟨(R u90 (R u84 Z904 84) 90),(R u120 (R u117 Z2852 117) 120),Z5768,(R u90 (R u84 Z904 84) 90)⟩,⟨(R u91 Z1592 91),Z3452,(R u91 Z1592 91),(R u91 Z1592 91)⟩⟩,⟨⟨(R Z298 u78 78),(R u120 Z2075 120),(R Z4466 u96 96),(R Z298 u78 78)⟩,⟨(R Z593 u92 92),Z2451,Z5263,(R Z593 u92 92)⟩,⟨Z1070,(R u121 Z2956 121),Z5826,Z1070⟩,⟨Z1743,Z3696,Z1743,Z1743⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u52 Z1834 52),Z3861,(R u65 Z26 65)⟩,⟨(R u7 Z344 7),(R (R Z2185 u108 108) u122 122),Z4597,(R u7 Z344 7)⟩,⟨(R u7 Z725 7),(R u54 (R u52 Z2572 52) 54),Z5576,(R u7 Z725 7)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R (R (R Z3120 u92 92) u108 108) u122 122),(R (R Z7072 u28 28) u92 92),(R u120 (R u84 Z1215 84) 120)⟩⟩,⟨⟨Z88,(R Z1971 u118 118),Z4014,Z88⟩,⟨(R Z436 u89 89),(R (R Z2320 u46 46) u61 61),Z4675,(R Z436 u89 89)⟩,⟨Z802,(R u117 Z2758 117),Z5682,Z802⟩,⟨(R (R Z1496 u89 89) u125 125),(R u126 Z3302 126),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u71 Z2023 71),Z4403,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u91 Z525 91),Z2407,Z4862,(R u91 Z525 91)⟩,⟨(R u91 (R u84 Z948 84) 91),(R u120 Z2856 120),Z5790,(R u91 (R u84 Z948 84) 91)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z3545,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R u57 Z2089 57),Z4486,(R u71 Z320 71)⟩,⟨(R u14 Z609 14),(R (R (R Z2475 u44 44) u46 46) u64 64),Z5292,(R u14 Z609 14)⟩,⟨(R Z1127 u118 118),(R u57 Z3019 57),Z5841,(R Z1127 u118 118)⟩,⟨Z1753,Z3713,Z1753,Z1753⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1866 u108 108),Z3875,(R u65 Z31 65)⟩,⟨(R u71 Z364 71),Z2207,Z4601,(R u71 Z364 71)⟩,⟨(R u71 Z745 71),(R (R Z2611 u118 118) u122 122),(R Z5611 u96 96),(R u71 Z745 71)⟩,⟨(R u90 Z1331 90),(R u126 Z3209 126),Z7295,(R u90 Z1331 90)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1976 u118 118),(R Z4202 u96 96),(R u71 (R u65 Z125 65) 71)⟩,⟨Z470,(R Z2345 u125 125),Z4691,Z470⟩,⟨(R Z809 u96 96),(R (R (R u117 Z2769 117) u118 118) u125 125),Z5701,(R Z809 u96 96)⟩,⟨(R u126 (R u90 Z1544 90) 126),Z3341,(R u126 (R u90 Z1544 90) 126),(R u126 (R u90 Z1544 90) 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R u120 Z2059 120),(R Z4442 u96 96),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u91 Z538 91),Z2428,Z4889,(R u91 Z538 91)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),(R u120 (R (R Z2925 u116 116) u118 118) 120),Z5802,(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨(R u65 Z1694 65),Z3613,(R u65 Z1694 65),(R u65 Z1694 65)⟩⟩,⟨⟨(R u71 Z325 71),(R u121 Z2117 121),Z4496,(R u71 Z325 71)⟩,⟨(R Z646 u78 78),Z2482,Z5302,(R Z646 u78 78)⟩,⟨(R u71 Z1158 71),(R u57 Z3032 57),Z5856,(R u71 Z1158 71)⟩,⟨Z1759,Z3735,Z1759,Z1759⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1870 u108 108) u116 116),Z3883,(R u1 Z39 1)⟩,⟨(R u71 Z369 71),(R Z2236 u108 108),Z4631,(R u71 Z369 71)⟩,⟨(R u71 Z751 71),(R Z2661 u116 116),(R Z5638 u96 96),(R u71 Z751 71)⟩,⟨(R (R u91 (R Z1388 u89 89) 91) u92 92),(R (R Z3234 u61 61) u64 64),(R (R Z7446 u28 28) u92 92),(R (R u91 (R Z1388 u89 89) 91) u92 92)⟩⟩,⟨⟨(R Z164 u20 20),(R u7 Z1997 7),Z4226,(R Z164 u20 20)⟩,⟨(R u90 Z482 90),(R u126 Z2380 126),Z4707,(R u90 Z482 90)⟩,⟨(R Z859 u89 89),(R u62 (R u54 Z2792 54) 62),Z5741,(R Z859 u89 89)⟩,⟨Z1562,Z3385,Z1562,Z1562⟩⟩,⟨⟨(R Z294 u78 78),(R u120 Z2070 120),(R Z4448 u96 96),(R Z294 u78 78)⟩,⟨(R (R Z569 u28 28) u44 44),Z2437,(R Z5242 u96 96),(R (R Z569 u28 28) u44 44)⟩,⟨(R u117 Z1053 117),(R u120 (R (R Z2930 u116 116) u118 118) 120),Z5816,(R u117 Z1053 117)⟩,⟨(R u65 Z1701 65),Z3619,(R u65 Z1701 65),(R u65 Z1701 65)⟩⟩,⟨⟨(R u71 Z330 71),(R u121 Z2125 121),Z4535,(R u71 Z330 71)⟩,⟨(R u14 Z657 14),Z2504,Z5536,(R u14 Z657 14)⟩,⟨(R u71 Z1169 71),(R u121 Z3055 121),(R (R Z6878 u44 44) u108 108),(R u71 Z1169 71)⟩,⟨Z1793,Z3759,Z1793,Z1793⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11079 ok11079)
