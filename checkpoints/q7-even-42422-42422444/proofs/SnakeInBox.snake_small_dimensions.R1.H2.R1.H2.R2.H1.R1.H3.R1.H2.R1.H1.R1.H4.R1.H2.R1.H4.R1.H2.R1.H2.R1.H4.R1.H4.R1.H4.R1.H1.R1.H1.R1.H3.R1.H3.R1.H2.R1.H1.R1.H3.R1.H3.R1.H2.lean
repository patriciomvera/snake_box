import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s27183 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8456192011) (lf 891795194289356822) (lf 90117)) (node (lf 7449468971) (lf 85770363158556) (lf 7449468971) (lf 7449468971)) (node (lf 1108007568553853078) (lf 8486529194683838267446) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3277083) (lf 1117019159881777254) (lf 3277083) (lf 3277083))) (node (node (lf 6346382602072256233604) (lf 125353654517850) (lf 114355115524144) (lf 6346382602072256233604)) (node (lf 2040001) (lf 810742496027377708) (lf 2040001) (lf 2040001)) (node (lf 7181459523) (lf 1117019159478976570) (lf 7181459523) (lf 7181459523)) (node (lf 3162443) (lf 1130525562596212762) (lf 3162443) (lf 3162443))) (node (node (lf 30238247673875) (lf 774702707247513624) (lf 30238247673875) (lf 30238247673875)) (node (lf 15369576645) (lf 9150611975841031946284) (lf 15369576645) (lf 15369576645)) (node (lf 69826572574823) (lf 1080973869248512072) (lf 69826572574823) (lf 69826572574823)) (node (lf 774702701744422923) (lf 765688905285599240) (lf 774702701744422923) (lf 774702701744422923))) (node (node (lf 105563586494608) (lf 963853891597418520) (lf 105563586494608) (lf 105563586494608)) (node (lf 6375989323) (lf 1116991671688183860) (lf 6375989323) (lf 6375989323)) (node (lf 2105593) (lf 136347898544204) (lf 2105593) (lf 2105593)) (node (lf 94567328858156) (lf 6272559594774731063308) (lf 94567328858156) (lf 94567328858156)))) (node (node (node (lf 1597575) (lf 105561572507655) (lf 7674737329858134196246) (lf 1597575)) (node (lf 91882494649641645491191824) (lf 8486403079600620503068) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 6107586635) (lf 105559156588602) (lf 6107586635) (lf 6107586635)) (node (lf 3244331) (lf 138002668584968) (lf 3244331) (lf 3244331))) (node (node (lf 1433739) (lf 123154631311456) (lf 999906875724726340) (lf 1433739)) (node (lf 1564735) (lf 900814488306401324) (lf 1564735) (lf 1564735)) (node (lf 61029808365607) (lf 9150485886046581620800) (lf 61029808365607) (lf 61029808365607)) (node (lf 3514795) (lf 138002265882662) (lf 3514795) (lf 3514795))) (node (node (lf 1253401) (lf 819738702179123224) (lf 1253401) (lf 1253401)) (node (lf 7896134315035445444742) (lf 8264961099116549947444) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1080995317645164718) (lf 1117002666804461640) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 1035911486239457304) (lf 82465788182536) (lf 1035911486239457304) (lf 1035911486239457304))) (node (node (lf 55528357404677) (lf 1116976278525526040) (lf 55528357404677) (lf 55528357404677)) (node (lf 1712209) (lf 1035927976698921014) (lf 1712209) (lf 1712209)) (node (lf 17248952545) (lf 1035945569153761366) (lf 17248952545) (lf 17248952545)) (node (lf 98961147199499) (lf 7453178237092054122508) (lf 98961147199499) (lf 98961147199499)))) (node (node (node (lf 4630683653) (lf 6040420363) (lf 7453250302382673575962) (lf 4630683653)) (node (lf 29140480991253) (lf 8412679153700431380508) (lf 29140480991253) (lf 29140480991253)) (node (lf 69825498701911) (lf 109959619084346) (lf 69825498701911) (lf 69825498701911)) (node (lf 3522869) (lf 137998641709076) (lf 3522869) (lf 3522869))) (node (node (lf 1204243) (lf 1080990363466727526) (lf 1204243) (lf 1204243)) (node (lf 12886466742) (lf 7896107278036934131756) (lf 12886466742) (lf 12886466742)) (node (lf 15504023753) (lf 8855401031261475225664) (lf 15504023753) (lf 15504023753)) (node (lf 3285391) (lf 138001997414448) (lf 3285391) (lf 3285391))) (node (node (lf 85231410240267290920763402) (lf 864774697379168280) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12101460473106039095364) (lf 8412580087702768582708) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1666396739890462770) (lf 117653784674380) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 900805696441352220) (lf 108856349065224) (lf 900805696441352220) (lf 900805696441352220))) (node (node (lf 58827831877675) (lf 810733699934355484) (lf 58827831877675) (lf 58827831877675)) (node (lf 1728595) (lf 7896107283534492270646) (lf 1728595) (lf 1728595)) (node (lf 3449251) (lf 125351439925338) (lf 3449251) (lf 3449251)) (node (lf 100064618561590) (lf 7010438369321756573716) (lf 100064618561590) (lf 100064618561590)))) (node (node (node (lf 9740205143287027277830) (lf 136348770959436) (lf 107758045659174) (lf 9740205143287027277830)) (node (lf 12282388631) (lf 1008892086894460956) (lf 12282388631) (lf 12282388631)) (node (lf 14967029966) (lf 125351037190202) (lf 14967029966) (lf 14967029966)) (node (lf 3408193) (lf 1130512368188047382) (lf 3408193) (lf 3408193))) (node (node (lf 29138736029715) (lf 6641530511643681980440) (lf 29138736029715) (lf 29138736029715)) (node (lf 5033746499) (lf 8412679162496524402732) (lf 5033746499) (lf 5033746499)) (node (lf 1974473) (lf 1026926276613275712) (lf 1974473) (lf 1974473)) (node (lf 3473785) (lf 1130514570432561222) (lf 3473785) (lf 3473785))) (node (node (lf 103914386186381) (lf 963853888912982040) (lf 103914386186381) (lf 103914386186381)) (node (lf 13826089154) (lf 1026919677798481972) (lf 13826089154) (lf 13826089154)) (node (lf 8523800679) (lf 1035951066443415628) (lf 8523800679) (lf 8523800679)) (node (lf 85770362912779) (lf 999903577189629960) (lf 85770362912779) (lf 85770362912779))) (node (node (lf 1351104630041640972) (lf 8486322014807327686684) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 52232775721031) (lf 8265105215404137693238) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260687) (lf 9150612004428334268512) (lf 3260687) (lf 3260687)) (node (lf 109955995090955) (lf 936830091722620948) (lf 109955995090955) (lf 109955995090955))))) (node (node (node (node (lf 286731) (lf 963875882433953856) (lf 82469277974550) (lf 286731)) (node (lf 12819226795) (lf 864776896402423836) (lf 12819226795) (lf 12819226795)) (node (lf 53332287348761) (lf 1035927976967716918) (lf 53332287348761) (lf 53332287348761)) (node (lf 3178789) (lf 1117024657439916144) (lf 3178789) (lf 3178789))) (node (node (lf 253969) (lf 131948912263175) (lf 882809986475393086) (lf 253969)) (node (lf 34638576050203) (lf 810742499382820908) (lf 34638576050203) (lf 34638576050203)) (node (lf 15504007363) (lf 8456585274) (lf 15504007363) (lf 15504007363)) (node (lf 3277139) (lf 16844718116) (lf 3277139) (lf 3277139))) (node (node (lf 84022336846697872777953286) (lf 7896017195049270280216) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1630279) (lf 1035922480751755308) (lf 1630279) (lf 1630279)) (node (lf 69826438324327) (lf 8265105225299742343240) (lf 69826438324327) (lf 69826438324327)) (node (lf 83566776221707) (lf 76971719622664) (lf 83566776221707) (lf 83566776221707))) (node (node (lf 123158188458128) (lf 1080947480969560088) (lf 123158188458128) (lf 123158188458128)) (node (lf 7449862223) (lf 8855446060660679245876) (lf 7449862223) (lf 7449862223)) (node (lf 2105581) (lf 117654858448982) (lf 2105581) (lf 2105581)) (node (lf 1080958476085461003) (lf 675616912335618060) (lf 1080958476085461003) (lf 1080958476085461003)))) (node (node (node (lf 1335443) (lf 963880280480464968) (lf 909809594007109654) (lf 1335443)) (node (lf 3691421747) (lf 900805695837372444) (lf 3691421747) (lf 3691421747)) (node (lf 52232909840411) (lf 105560230330426) (lf 52232909840411) (lf 52232909840411)) (node (lf 3391789) (lf 1130485979237498892) (lf 3391789) (lf 3391789))) (node (node (lf 1695919) (lf 123154363039840) (lf 8781587036667273412678) (lf 1695919)) (node (lf 69823350956091) (lf 1035922479140782124) (lf 69823350956091) (lf 69823350956091)) (node (lf 65427854647335) (lf 1008911876090331200) (lf 65427854647335) (lf 65427854647335)) (node (lf 3424613) (lf 138004682096678) (lf 3424613) (lf 3424613))) (node (node (lf 48929945329673) (lf 900803493190123544) (lf 48929945329673) (lf 48929945329673)) (node (lf 8486466157489704943750) (lf 864790088797077556) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 202317723713616) (lf 1008916274808094792) (lf 202317723713616) (lf 202317723713616)) (node (lf 83571944439832) (lf 882787994900283400) (lf 83571944439832) (lf 83571944439832))) (node (node (lf 10773348923200854310916) (lf 774704902915325980) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 62127843418185) (lf 7379562420672666271798) (lf 62127843418185) (lf 62127843418185)) (node (lf 3162371) (lf 1117010363385987158) (lf 3162371) (lf 3162371)) (node (lf 1008905281637974068) (lf 765688905688498188) (lf 1008905281637974068) (lf 1008905281637974068)))) (node (node (node (lf 13221666949) (lf 123151745384459) (lf 999883785980543002) (lf 13221666949)) (node (lf 169328347742228) (lf 963856090620674076) (lf 169328347742228) (lf 169328347742228)) (node (lf 69825364451407) (lf 125351037075514) (lf 69825364451407) (lf 69825364451407)) (node (lf 3522871) (lf 1130512368053829652) (lf 3522871) (lf 3522871))) (node (node (lf 1812127763) (lf 126452293746699) (lf 1812127763) (lf 1812127763)) (node (lf 1581121) (lf 900814490588217388) (lf 1581121) (lf 1581121)) (node (lf 1974503) (lf 1026926274868363328) (lf 1974503) (lf 1974503)) (node (lf 3441009) (lf 138003608223792) (lf 3441009) (lf 3441009))) (node (node (lf 10470252682) (lf 8855301930079440338968) (lf 10470252682) (lf 10470252682)) (node (lf 14027399365) (lf 864790092957876276) (lf 14027399365) (lf 14027399365)) (node (lf 2023603) (lf 117654858416204) (lf 2023603) (lf 2023603)) (node (lf 85767946993675) (lf 5905891336) (lf 85767946993675) (lf 85767946993675))) (node (node (lf 90068884532267570048622602) (lf 8412526031313100505116) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12470404365078690807826) (lf 900819988146356278) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 3383707) (lf 126450951569498) (lf 3383707) (lf 3383707)) (node (lf 1026920777309929479) (lf 8191029990041315360788) (lf 1026920777309929479) (lf 1026920777309929479)))) (node (node (node (lf 614411) (lf 117656804606038) (lf 114355115524134) (lf 614411)) (node (lf 1499317) (lf 1035913683316555804) (lf 1499317) (lf 1499317)) (node (lf 53332690018385) (lf 136347495645242) (lf 53332690018385) (lf 53332690018385)) (node (lf 3547567) (lf 1130525562327777302) (lf 3547567) (lf 3547567))) (node (node (lf 10182728842672787832836) (lf 7895909108658213191704) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 15235326147) (lf 963864886713696300) (lf 15235326147) (lf 15235326147)) (node (lf 58830516477995) (lf 1080969471202246720) (lf 58830516477995) (lf 58830516477995)) (node (lf 3219847) (lf 1130517869235929162) (lf 3219847) (lf 3219847))) (node (node (lf 846763051944411276) (lf 1035911484024651800) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 113263322349706) (lf 1116991671688069172) (lf 113263322349706) (lf 113263322349706)) (node (lf 7986798647) (lf 123153758814284) (lf 7986798647) (lf 7986798647)) (node (lf 819749693805658123) (lf 107758045659144) (lf 819749693805658123) (lf 819749693805658123))) (node (node (lf 129754989961386) (lf 819740902544556060) (lf 129754989961386) (lf 129754989961386)) (node (lf 47834326425623) (lf 963870384271835190) (lf 47834326425623) (lf 47834326425623)) (node (lf 3195157) (lf 1035953265735155812) (lf 3195157) (lf 3195157)) (node (lf 9328869434) (lf 7674728321559367811092) (lf 9328869434) (lf 9328869434))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035933474257108999) (lf 82469278056470) (lf 77978150488493595035746308)) (node (lf 35737416622125) (lf 864776897476165660) (lf 35737416622125) (lf 35737416622125)) (node (lf 66526963769417) (lf 1116992771199942710) (lf 66526963769417) (lf 66526963769417)) (node (lf 3309861) (lf 137999044263944) (lf 3309861) (lf 3309861))) (node (node (lf 385055) (lf 136347495645195) (lf 909831584239665214) (lf 385055)) (node (lf 1414162721943142426) (lf 819749695282135084) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 195719848542276) (lf 900825483691229248) (lf 195719848542276) (lf 195719848542276)) (node (lf 3490139) (lf 138002265882660) (lf 3490139) (lf 3490139))) (node (node (lf 84023517546408279781031942) (lf 819738698957897752) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 56630687948871) (lf 1080958477025542188) (lf 56630687948871) (lf 56630687948871)) (node (lf 69826438291503) (lf 8855401035659521736776) (lf 69826438291503) (lf 69826438291503)) (node (lf 900803497418096664) (lf 855765297221763080) (lf 900803497418096664) (lf 900803497418096664))) (node (node (lf 2886000675) (lf 1008889886529028120) (lf 2886000675) (lf 2886000675)) (node (lf 16040730831) (lf 1026919679543509044) (lf 16040730831) (lf 16040730831)) (node (lf 69826438225983) (lf 8486511197877514797142) (lf 69826438225983) (lf 69826438225983)) (node (lf 94566456066059) (lf 675616915825278988) (lf 94566456066059) (lf 94566456066059)))) (node (node (node (lf 1089541) (lf 1026930675263766600) (lf 8781587010278994346006) (lf 1089541)) (node (lf 3959873587) (lf 1026906483658948636) (lf 3959873587) (lf 3959873587)) (node (lf 745501) (lf 109956263641146) (lf 745501) (lf 745501)) (node (lf 3178801) (lf 1130496974353940492) (lf 3178801) (lf 3178801))) (node (node (lf 3288473613) (lf 1080989262411497483) (lf 999913472794493008) (lf 3288473613)) (node (lf 69823350956079) (lf 94566456180780) (lf 69823350956079) (lf 69823350956079)) (node (lf 16040911075) (lf 1080969471202000960) (lf 16040911075) (lf 16040911075)) (node (lf 3408231) (lf 1130512369530224682) (lf 3408231) (lf 3408231))) (node (node (lf 10268893333) (lf 1008889885857628184) (lf 10268893333) (lf 10268893333)) (node (lf 40136939708425) (lf 1008905279020417076) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175177937) (lf 1026930674659786824) (lf 16175177937) (lf 16175177937)) (node (lf 810733698323546123) (lf 82469277843464) (lf 810733698323546123) (lf 810733698323546123))) (node (node (lf 10846928735012479320070) (lf 8412490002516081475612) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 101553901283135817486237712) (lf 8265006136212335362102) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3227907) (lf 1117010363788755030) (lf 3227907) (lf 3227907)) (node (lf 1080962874132037643) (lf 7674737324360576057356) (lf 1080962874132037643) (lf 1080962874132037643)))) (node (node (node (lf 319495) (lf 126452897726540) (lf 936857579513495588) (lf 319495)) (node (lf 1499191) (lf 85769021243420) (lf 1499191) (lf 1499191)) (node (lf 105785658228184424664121374) (lf 136347495530554) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3473723) (lf 1130534358286712852) (lf 3473723) (lf 3473723))) (node (node (lf 5570256915) (lf 8456585227) (lf 5570256915) (lf 5570256915)) (node (lf 21475369008) (lf 1008900880974053420) (lf 21475369008) (lf 21475369008)) (node (lf 16712081637) (lf 1116998268757950528) (lf 16712081637) (lf 16712081637)) (node (lf 3359091) (lf 1130514569895690302) (lf 3359091) (lf 3359091))) (node (node (lf 15944730714125) (lf 7896107267041817853976) (lf 15944730714125) (lf 15944730714125)) (node (lf 58829174317131) (lf 8265042163909842763828) (lf 58829174317131) (lf 58829174317131)) (node (lf 1859795) (lf 123151745499212) (lf 1859795) (lf 1859795)) (node (lf 1026906483658555403) (lf 891806189405683720) (lf 1026906483658555403) (lf 1026906483658555403))) (node (node (lf 94569476931722) (lf 819740897981153308) (lf 94569476931722) (lf 94569476931722)) (node (lf 14430134419) (lf 100061598548022) (lf 14430134419) (lf 14430134419)) (node (lf 3293449) (lf 131948912394330) (lf 3293449) (lf 3293449)) (node (lf 100062672109579) (lf 936830091722522644) (lf 100062672109579) (lf 100062672109579)))) (node (node (node (lf 1663115) (lf 1035945568885194763) (lf 7453340383171314171946) (lf 1663115)) (node (lf 1499289) (lf 1116978477548781596) (lf 1499289) (lf 1499289)) (node (lf 17248821471) (lf 123153758814266) (lf 17248821471) (lf 17248821471)) (node (lf 3342661) (lf 1130496975293464602) (lf 3342661) (lf 3342661))) (node (node (lf 10537345173) (lf 702645111867277336) (lf 10537345173) (lf 10537345173)) (node (lf 1613893) (lf 94565114265644) (lf 1613893) (lf 1613893)) (node (lf 1630361895557480490) (lf 1080969472141819968) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3408255) (lf 138002668650576) (lf 3408255) (lf 3408255))) (node (node (lf 4228112407) (lf 83571340050456) (lf 4228112407) (lf 4228112407)) (node (lf 5167996997) (lf 8412679166894570913844) (lf 5167996997) (lf 5167996997)) (node (lf 16577650871) (lf 126450951569484) (lf 16577650871) (lf 16577650871)) (node (lf 94567328596012) (lf 1071965570347876360) (lf 94567328596012) (lf 94567328596012))) (node (node (lf 129754989961356) (lf 963856087936090140) (lf 129754989961356) (lf 129754989961356)) (node (lf 103367511432038939215151126) (lf 100062672404534) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227927) (lf 125352782151780) (lf 3227927) (lf 3227927)) (node (lf 125351036928011) (lf 8191246162823429537812) (lf 125351036928011) (lf 125351036928011))))) (node (node (node (node (lf 1335429) (lf 105562445267008) (lf 8191210135125922136086) (lf 1335429)) (node (lf 62125695672337) (lf 7896107269240841109532) (lf 62125695672337) (lf 62125695672337)) (node (lf 12691900407449987498008) (lf 1116992771602710582) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3260711) (lf 16844718088) (lf 3260711) (lf 3260711))) (node (node (lf 1187979) (lf 8456454155) (lf 7674737355146901635140) (lf 1187979)) (node (lf 12685058221) (lf 819749697295401004) (lf 12685058221) (lf 12685058221)) (node (lf 15369789637) (lf 8412616123096857378880) (lf 15369789637) (lf 15369789637)) (node (lf 3277151) (lf 138000118136870) (lf 3277151) (lf 3277151))) (node (node (lf 963853893275631750) (lf 7896026202248525037592) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 98531217821735768159698950) (lf 7379517383576880857140) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131957436235982) (lf 1026930672914874440) (lf 131957436235982) (lf 131957436235982)) (node (lf 83572212580376) (lf 81369766199304) (lf 83572212580376) (lf 83572212580376))) (node (node (lf 15235113123) (lf 8855464059666025971736) (lf 15235113123) (lf 15235113123)) (node (lf 14966972615) (lf 963870381587251254) (lf 14966972615) (lf 14966972615)) (node (lf 1720444884026638398) (lf 8486529212276024311894) (lf 1720444884026638398) (lf 1720444884026638398)) (node (lf 864790088797028363) (lf 6272586616372495335436) (lf 864790088797028363) (lf 864790088797028363)))) (node (node (node (lf 4630585349) (lf 1117002667811340360) (lf 84665616859162) (lf 4630585349)) (node (lf 12282388643) (lf 1116978477548535836) (lf 12282388643) (lf 12282388643)) (node (lf 1567305452923486236) (lf 1035937872303685690) (lf 1567305452923486236) (lf 1567305452923486236)) (node (lf 3375413) (lf 1130525561656688652) (lf 3375413) (lf 3375413))) (node (node (lf 5436219409) (lf 125352782102539) (lf 5436219409) (lf 5436219409)) (node (lf 69823216705567) (lf 8486367059599694495788) (lf 69823216705567) (lf 69823216705567)) (node (lf 16577781959) (lf 8265105220901695832128) (lf 16577781959) (lf 16577781959)) (node (lf 3391851) (lf 1130525563669954602) (lf 3391851) (lf 3391851))) (node (node (lf 1269787) (lf 83571339903000) (lf 1269787) (lf 1269787)) (node (lf 48933703852101) (lf 7379562419573154644020) (lf 48933703852101) (lf 48933703852101)) (node (lf 974899) (lf 1080973869248757832) (lf 974899) (lf 974899)) (node (lf 85765799510027) (lf 936833390257324040) (lf 85765799510027) (lf 85765799510027))) (node (node (lf 88859811120685952352403462) (lf 774704906270769180) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1008921229322158224) (lf 8855301946572114755638) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3293443) (lf 1080987063388209242) (lf 3293443) (lf 3293443)) (node (lf 900819990092513334) (lf 1071933684510818316) (lf 900819990092513334) (lf 900819990092513334)))) (node (node (node (lf 40133852209157) (lf 131948912148491) (lf 130849266401316) (lf 40133852209157)) (node (lf 65424633159703) (lf 8486511165991677591580) (lf 65424633159703) (lf 65424633159703)) (node (lf 123160269340878) (lf 117654858416186) (lf 123160269340878) (lf 123160269340878)) (node (lf 3277119) (lf 1130496975025029142) (lf 3277119) (lf 3277119))) (node (node (lf 14161207443) (lf 136347898544135) (lf 14161207443) (lf 14161207443)) (node (lf 1597507) (lf 1116987273641558060) (lf 1597507) (lf 1597507)) (node (lf 2040037) (lf 8486529200181396406336) (lf 2040037) (lf 2040037)) (node (lf 3375481) (lf 1130534361105285182) (lf 3375481) (lf 3375481))) (node (node (lf 10537361557) (lf 900803495471939608) (lf 10537361557) (lf 10537361557)) (node (lf 58829979607107) (lf 900818889976905780) (lf 58829979607107) (lf 58829979607107)) (node (lf 8523817079) (lf 131948912263244) (lf 8523817079) (lf 8523817079)) (node (lf 1116978477548142599) (lf 882809985133166600) (lf 1116978477548142599) (lf 1116978477548142599))) (node (node (lf 26941055131661) (lf 7896026204447548293148) (lf 26941055131661) (lf 26941055131661)) (node (lf 14094467220) (lf 100062672289846) (lf 14094467220) (lf 14094467220)) (node (lf 3244301) (lf 131949851967578) (lf 3244301) (lf 3244301)) (node (lf 1116992772206690358) (lf 81369766346772) (lf 1116992772206690358) (lf 1116992772206690358)))) (node (node (node (lf 81000833945388945089052676) (lf 117656200593419) (lf 107758045659184) (lf 81000833945388945089052676)) (node (lf 12953493657) (lf 6715425585324827770924) (lf 12953493657) (lf 12953493657)) (node (lf 6913040483) (lf 1117018059967332410) (lf 6913040483) (lf 6913040483)) (node (lf 3293511) (lf 1130512368456482842) (lf 3293511) (lf 3293511))) (node (node (lf 12147990677) (lf 774702704831594520) (lf 12147990677) (lf 12147990677)) (node (lf 55530236715013) (lf 9150593961442522431532) (lf 55530236715013) (lf 55530236715013)) (node (lf 1957999) (lf 1008916274136842312) (lf 1957999) (lf 1957999)) (node (lf 83571943604235) (lf 138004682096728) (lf 83571943604235) (lf 83571943604235))) (node (node (lf 15100780697) (lf 8486466127796380549144) (lf 15100780697) (lf 15100780697)) (node (lf 5436465223) (lf 1026919677798596660) (lf 5436465223) (lf 5436465223)) (node (lf 25233924214) (lf 131948912394316) (lf 25233924214) (lf 25233924214)) (node (lf 963864887317676076) (lf 1071971067906097160) (lf 963864887317676076) (lf 963864887317676076))) (node (node (lf 4228259887) (lf 1035913683047759900) (lf 4228259887) (lf 4228259887)) (node (lf 1108007568553951430) (lf 8412724203990356328502) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3408153) (lf 1117019159479009382) (lf 3408153) (lf 3408153)) (node (lf 9329000506) (lf 6272586621870053474326) (lf 9329000506) (lf 9329000506)))))) (node (node (node (node (node (lf 155653) (lf 900825487650652224) (lf 82469277958166) (lf 155653)) (node (lf 4228243495) (lf 7379562406379015110684) (lf 4228243495) (lf 4228243495)) (node (lf 9076798001593970114710) (lf 1026920777712959542) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293467) (lf 1117024657037197418) (lf 3293467) (lf 3293467))) (node (node (lf 702640716170477700) (lf 126452897726554) (lf 122052099637296) (lf 702640716170477700)) (node (lf 2039961) (lf 810742496966901804) (lf 2039961) (lf 2039961)) (node (lf 15504023779) (lf 126452293746746) (lf 15504023779) (lf 15504023779)) (node (lf 3195211) (lf 1130534358689366042) (lf 3195211) (lf 3195211))) (node (node (lf 47830433718291) (lf 7084360455804573614104) (lf 47830433718291) (lf 47830433718291)) (node (lf 13490495621) (lf 1026915281496997932) (lf 13490495621) (lf 13490495621)) (node (lf 62129856897103) (lf 1117002666804346952) (lf 62129856897103) (lf 62129856897103)) (node (lf 774702708119928856) (lf 76969035268104) (lf 774702708119928856) (lf 774702708119928856))) (node (node (lf 123155772539024) (lf 1008889885857890328) (lf 123155772539024) (lf 123155772539024)) (node (lf 7449731147) (lf 98964502954036) (lf 7449731147) (lf 7449731147)) (node (lf 2105595) (lf 1008923970718351446) (lf 2105595) (lf 2105595)) (node (lf 1008900883859898412) (lf 7010429357724455305228) (lf 1008900883859898412) (lf 1008900883859898412)))) (node (node (node (lf 1204363) (lf 105562176995392) (lf 891795195497594902) (lf 1204363)) (node (lf 11216124835161333678096) (lf 900805694495195164) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6107586587) (lf 1008911876090232890) (lf 6107586587) (lf 6107586587)) (node (lf 3260715) (lf 16845045768) (lf 3260715) (lf 3260715))) (node (node (lf 1695883) (lf 1080987064931844192) (lf 909835982286176326) (lf 1695883)) (node (lf 35738356244535) (lf 94563100737580) (lf 35738356244535) (lf 35738356244535)) (node (lf 56631493189671) (lf 900825487046672448) (lf 56631493189671) (lf 56631493189671)) (node (lf 3539297) (lf 138002668584998) (lf 3539297) (lf 3539297))) (node (node (lf 13745439023113) (lf 9150404799263056248856) (lf 13745439023113) (lf 13745439023113)) (node (lf 8486430125394151096454) (lf 8412535051706494795828) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407076245678) (lf 109959619231816) (lf 131407076245678) (lf 131407076245678)) (node (lf 83572212711448) (lf 82465922400264) (lf 83572212711448) (lf 83572212711448))) (node (node (lf 55528894275589) (lf 9150666008041444212760) (lf 55528894275589) (lf 55528894275589)) (node (lf 62127843434573) (lf 100062672142390) (lf 62127843434573) (lf 62127843434573)) (node (lf 17248952513) (lf 8855473100950141190230) (lf 17248952513) (lf 17248952513)) (node (lf 963869285364187188) (lf 693631314334793740) (lf 963869285364187188) (lf 963869285364187188)))) (node (node (node (lf 4630814725) (lf 9328869452) (lf 855768597501820954) (lf 4630814725)) (node (lf 169328347856932) (lf 8486466129995403804700) (lf 169328347856932) (lf 169328347856932)) (node (lf 69825498701903) (lf 117653516156986) (lf 69825498701903) (lf 69825498701903)) (node (lf 3359031) (lf 1130496974890811412) (lf 3359031) (lf 3359031))) (node (node (lf 1543675923) (lf 1117019160485757030) (lf 1543675923) (lf 1543675923)) (node (lf 12886466734) (lf 900814489514475564) (lf 12886466734) (lf 12886466734)) (node (lf 1892581) (lf 9150548936441364922432) (lf 1892581) (lf 1892581)) (node (lf 3309935) (lf 138002265882672) (lf 3309935) (lf 3309935))) (node (node (lf 85232590831888008332066826) (lf 8412580072309605793816) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 114912455614661) (lf 8486367063997741006900) (lf 114912455614661) (lf 114912455614661)) (node (lf 2056439) (lf 1008923970718318668) (lf 2056439) (lf 2056439)) (node (lf 85771235721244) (lf 5905874952) (lf 85771235721244) (lf 85771235721244))) (node (node (lf 58827831894059) (lf 7896017197248293535772) (lf 58827831894059) (lf 58827831894059)) (node (lf 6107619411) (lf 900819987072614454) (lf 6107619411) (lf 6107619411)) (node (lf 3482023) (lf 1080989262411497562) (lf 3482023) (lf 3482023)) (node (lf 100064886997046) (lf 7305586274501646270484) (lf 100064886997046) (lf 100064886997046)))) (node (node (node (lf 106507) (lf 9060728908) (lf 936857579513495590) (lf 106507)) (node (lf 12819292311) (lf 8486529180390187106332) (lf 12819292311) (lf 12819292311)) (node (lf 1843297) (lf 126450683035706) (lf 1843297) (lf 1843297)) (node (lf 3440961) (lf 1130514567211335702) (lf 3440961) (lf 3440961))) (node (node (lf 29139004465171) (lf 702645108646051864) (lf 29139004465171) (lf 29139004465171)) (node (lf 13356277955) (lf 8486466138791496826924) (lf 13356277955) (lf 13356277955)) (node (lf 2040009) (lf 1035933474525855808) (lf 2040009) (lf 2040009)) (node (lf 3506553) (lf 1130517868967493702) (lf 3506553) (lf 3506553))) (node (node (lf 10537312397) (lf 83568924131352) (lf 10537312397) (lf 10537312397)) (node (lf 113263322349706) (lf 1035926877187440692) (lf 113263322349706) (lf 113263322349706)) (node (lf 8523800663) (lf 123152416637004) (lf 8523800663) (lf 8523800663)) (node (lf 85771236130844) (lf 1071961172301299720) (lf 85771236130844) (lf 85771236130844))) (node (node (lf 103915460059277) (lf 819740901202378780) (lf 103915460059277) (lf 103915460059277)) (node (lf 52232775720983) (lf 8412679167994082541622) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293455) (lf 1026943868799320160) (lf 3293455) (lf 3293455)) (node (lf 117653516009483) (lf 81369766428692) (lf 117653516009483) (lf 117653516009483))))) (node (node (node (node (lf 286739) (lf 105562176700480) (lf 999881586956877846) (lf 286739)) (node (lf 16040452267) (lf 8265006121918684200988) (lf 16040452267) (lf 16040452267)) (node (lf 66526426882121) (lf 9150620988537844842550) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195173) (lf 137998104625160) (lf 3195173) (lf 3195173))) (node (node (lf 385041) (lf 131950455947354) (lf 7674737351848366751806) (lf 385041)) (node (lf 1414164371814629418) (lf 819749694074175532) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15504007331) (lf 1117024657037197370) (lf 15504007331) (lf 15504007331)) (node (lf 3359063) (lf 138001460477988) (lf 3359063) (lf 3359063))) (node (node (lf 84023517438318590189256710) (lf 810731501850624024) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 56629748359235) (lf 1116987273641803820) (lf 56629748359235) (lf 56629748359235)) (node (lf 61030076833871) (lf 8412679177889687191624) (lf 61030076833871) (lf 61030076833871)) (node (lf 83572212318232) (lf 1071933684510195720) (lf 83572212318232) (lf 83572212318232))) (node (node (lf 1335331) (lf 1116976278525394968) (lf 1335331) (lf 1335331)) (node (lf 14027448523) (lf 1008905281033994292) (lf 14027448523) (lf 14027448523)) (node (lf 2105533) (lf 1080981565830021206) (lf 2105533) (lf 2105533)) (node (lf 1116987274648551468) (lf 6272568601973985820684) (lf 1116987274648551468) (lf 1116987274648551468)))) (node (node (node (lf 1597587) (lf 109960223211592) (lf 8781559988681230073878) (lf 1597587)) (node (lf 3959857203) (lf 963856087936237596) (lf 3959857203) (lf 3959857203)) (node (lf 12765570287405265141786) (lf 1080969471201902650) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3440941) (lf 1130488178260787212) (lf 3440941) (lf 3440941))) (node (node (lf 927837190414745734) (lf 1035953267681312868) (lf 999907975236354118) (lf 927837190414745734)) (node (lf 35738356211759) (lf 94565114003500) (lf 35738356211759) (lf 35738356211759)) (node (lf 13208400242012121219142) (lf 1026926274868248640) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3457381) (lf 138000118186026) (lf 3457381) (lf 3457381))) (node (node (lf 1261056275853262868) (lf 83567984459800) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1646665) (lf 900818886352912436) (lf 1646665) (lf 1646665)) (node (lf 202317723713584) (lf 9150593976835685220424) (lf 202317723713584) (lf 202317723713584)) (node (lf 83571339624459) (lf 891795194289242120) (lf 83571339624459) (lf 83571339624459))) (node (node (lf 10773348927599370608644) (lf 7895981168451274506268) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 62128917192781) (lf 864791189114060854) (lf 62128917192781) (lf 62128917192781)) (node (lf 3187075) (lf 117656200757334) (lf 3187075) (lf 3187075)) (node (lf 1008905279020367883) (lf 7010528436916257636364) (lf 1008905279020367883) (lf 1008905279020367883)))) (node (node (node (lf 1105927) (lf 125353386082380) (lf 93461307244580) (lf 1105927)) (node (lf 12148170901) (lf 1008892084881145884) (lf 12148170901) (lf 12148170901)) (node (lf 69825364451359) (lf 126450682921018) (lf 69825364451359) (lf 69825364451359)) (node (lf 3359035) (lf 1130514567077117972) (lf 3359035) (lf 3359035))) (node (node (lf 3422740499) (lf 136348502524010) (lf 3422740499) (lf 3422740499)) (node (lf 175926223028272) (lf 9150485875051465343020) (lf 175926223028272) (lf 175926223028272)) (node (lf 16711999689) (lf 1035933474257322048) (lf 16711999689) (lf 16711999689)) (node (lf 3457393) (lf 138004682096688) (lf 3457393) (lf 3457393))) (node (node (lf 85772310036618) (lf 9150449835259330035736) (lf 85772310036618) (lf 85772310036618)) (node (lf 114362699792580) (lf 900818886621462580) (lf 114362699792580) (lf 114362699792580)) (node (lf 2056419) (lf 1080981565829988428) (lf 2056419) (lf 2056419)) (node (lf 85771235835932) (lf 122052099227656) (lf 85771235835932) (lf 85771235835932))) (node (node (lf 90068884532267569981440010) (lf 8855247889082935050268) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1761491) (lf 9150485880549023481910) (lf 1761491) (lf 1761491)) (node (lf 3178761) (lf 1080990361923141722) (lf 3178761) (lf 3178761)) (node (lf 1026920779659116598) (lf 8781325800401094754324) (lf 1026920779659116598) (lf 1026920779659116598)))) (node (node (node (lf 1155211) (lf 1008923973335646294) (lf 122052099637286) (lf 1155211)) (node (lf 1581239) (lf 8855473069064303984668) (lf 1581239) (lf 1581239)) (node (lf 1585320401457315920) (lf 8456454202) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3178821) (lf 1130534358420930582) (lf 3178821) (lf 3178821))) (node (node (lf 10268876947) (lf 702645110793535512) (lf 10268876947) (lf 10268876947)) (node (lf 13624729795) (lf 1008900880974168108) (lf 13624729795) (lf 13624729795)) (node (lf 1630363545429098570) (lf 1116998268758081600) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3416479) (lf 138002265997386) (lf 3416479) (lf 3416479))) (node (node (lf 2080595991) (lf 83569997873176) (lf 2080595991) (lf 2080595991)) (node (lf 44535388921925) (lf 98964502839348) (lf 44535388921925) (lf 44535388921925)) (node (lf 7986667575) (lf 1035953265466703948) (lf 7986667575) (lf 7986667575)) (node (lf 819749699509993516) (lf 936857579513495560) (lf 819749699509993516) (lf 819749699509993516))) (node (node (lf 129753983303820) (lf 864776894657544220) (lf 129753983303820) (lf 129753983303820)) (node (lf 65427317907527) (lf 1008906378532306998) (lf 65427317907527) (lf 65427317907527)) (node (lf 3277077) (lf 8855473108646722584676) (lf 3277077) (lf 3277077)) (node (lf 123154362794042) (lf 882786896731209748) (lf 123154362794042) (lf 123154362794042))))) (node (node (node (node (lf 1106053) (lf 1035933476472012864) (lf 1071939182068629526) (lf 1106053)) (node (lf 62126769446959) (lf 8855301932278463594524) (lf 62126769446959) (lf 62126769446959)) (node (lf 53332287234073) (lf 100064014712886) (lf 53332287234073) (lf 53332287234073)) (node (lf 3162407) (lf 16844619784) (lf 3162407) (lf 3162407))) (node (node (lf 647199) (lf 136348770959450) (lf 936853182003937342) (lf 647199)) (node (lf 12953559221) (lf 819749696221659180) (lf 12953559221) (lf 12953559221)) (node (lf 195719848542244) (lf 7896107289032050409536) (lf 195719848542244) (lf 195719848542244)) (node (lf 3178845) (lf 138002668584996) (lf 3178845) (lf 3178845))) (node (node (lf 118209782161559) (lf 7084369463003828371480) (lf 118209782161559) (lf 118209782161559)) (node (lf 98530627489893313900199942) (lf 1116987274044571692) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 110620845065368920025317422) (lf 9150548940839411433544) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 900803497686532120) (lf 882786895388639240) (lf 900803497686532120) (lf 900803497686532120))) (node (node (lf 3422871587) (lf 9150593950447406153752) (lf 3422871587) (lf 3422871587)) (node (lf 13893198023) (lf 98964503085108) (lf 13893198023) (lf 13893198023)) (node (lf 1720444884563640414) (lf 1008923971389489238) (lf 1720444884563640414) (lf 1720444884563640414)) (node (lf 94567329153068) (lf 8781325796003048243212) (lf 94567329153068) (lf 94567329153068)))) (node (node (node (lf 872488965) (lf 1035937874518523976) (lf 999881586957287446) (lf 872488965)) (node (lf 12282405043) (lf 1035913683047907356) (lf 12282405043) (lf 12282405043)) (node (lf 794701) (lf 963880277192015930) (lf 794701) (lf 794701)) (node (lf 3211569) (lf 137998104920076) (lf 3211569) (lf 3211569))) (node (node (lf 5435957261) (lf 1117018060974129252) (lf 1071971067906162768) (lf 5435957261)) (node (lf 69823350956063) (lf 7379562415175108132908) (lf 69823350956063) (lf 69823350956063)) (node (lf 15504007367) (lf 1116998268757835840) (lf 15504007367) (lf 15504007367)) (node (lf 3424615) (lf 1130514568553513002) (lf 3424615) (lf 3424615))) (node (node (lf 10268893333) (lf 1035911484024504344) (lf 10268893333) (lf 10268893333)) (node (lf 48933703852103) (lf 98963160514612) (lf 48933703852103) (lf 48933703852103)) (node (lf 17248952529) (lf 1035937872572366920) (lf 17248952529) (lf 17248952529)) (node (lf 810733704162213916) (lf 999881586956746760) (lf 810733704162213916) (lf 810733704162213916))) (node (node (lf 10847144907794593103878) (lf 8486276978811053899804) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 101553901350691461298454544) (lf 8412580088802280210486) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3252619) (lf 1026943867054456922) (lf 3252619) (lf 3252619)) (node (lf 1116991672695062580) (lf 891789697939456012) (lf 1116991672695062580) (lf 1116991672695062580)))) (node (node (node (lf 581639) (lf 126450682920971) (lf 108857557303332) (lf 581639)) (node (lf 34638307680295) (lf 1080949679992815644) (lf 34638307680295) (lf 34638307680295)) (node (lf 105785658228184424395685918) (lf 8456339514) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3506491) (lf 1130488178931875862) (lf 3506491) (lf 3506491))) (node (node (lf 10134659219) (lf 9329164394) (lf 10134659219) (lf 10134659219)) (node (lf 1581247) (lf 1026915279751970860) (lf 1581247) (lf 1581247)) (node (lf 16175112393) (lf 105561572720704) (lf 16175112393) (lf 16175112393)) (node (lf 3391859) (lf 1130517868430622782) (lf 3391859) (lf 3391859))) (node (node (lf 1946378261) (lf 900803494398197784) (lf 1946378261) (lf 1946378261)) (node (lf 50032947060803) (lf 8412616116499787612212) (lf 50032947060803) (lf 50032947060803)) (node (lf 1728691) (lf 125351037190220) (lf 1728691) (lf 1728691)) (node (lf 1035913685262712860) (lf 93464394285064) (lf 1035913685262712860) (lf 1035913685262712860))) (node (node (lf 95668988559498) (lf 7084369465202851627036) (lf 95668988559498) (lf 95668988559498)) (node (lf 14161584277) (lf 1008906378532192310) (lf 14161584277) (lf 14161584277)) (node (lf 3326217) (lf 136347495776346) (lf 3326217) (lf 3326217)) (node (lf 100064887128118) (lf 81369766330388) (lf 100064887128118) (lf 100064887128118)))) (node (node (node (lf 1155085) (lf 1080981567373705302) (lf 855777393594843178) (lf 1155085)) (node (lf 2039991) (lf 85770363551772) (lf 2039991) (lf 2039991)) (node (lf 17248821457) (lf 1035953265466703930) (lf 17248821457) (lf 17248821457)) (node (lf 3162439) (lf 137999044444186) (lf 3162439) (lf 3162439))) (node (node (lf 10268876933) (lf 6641602569237720039448) (lf 10268876933) (lf 10268876933)) (node (lf 55530236715075) (lf 1080958476085837868) (lf 55530236715075) (lf 55530236715075)) (node (lf 16175177957) (lf 1116998269160849472) (lf 16175177957) (lf 16175177957)) (node (lf 3441023) (lf 1130525566220091472) (lf 3441023) (lf 3441023))) (node (node (lf 6375596055) (lf 963853889181499416) (lf 6375596055) (lf 6375596055)) (node (lf 5436448837) (lf 8486466143189543338036) (lf 5436448837) (lf 5436448837)) (node (lf 1117028512710705334) (lf 1080990361923141708) (lf 1117028512710705334) (lf 1117028512710705334)) (node (lf 900814488306286603) (lf 111056580591624) (lf 900814488306286603) (lf 900814488306286603))) (node (node (lf 1433647) (lf 85767947239452) (lf 1433647) (lf 1433647)) (node (lf 103367511405016791359471638) (lf 1080963973643976758) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3277079) (lf 9150666049822886068324) (lf 3277079) (lf 3277079)) (node (lf 126452897726522) (lf 936830092259754004) (lf 126452897726522) (lf 126452897726522))))) (node (node (node (node (lf 1597573) (lf 1080969472745799744) (lf 7305793441184017317910) (lf 1597573)) (node (lf 62126769446929) (lf 900805693421453340) (lf 62126769446929) (lf 62126769446929)) (node (lf 6376087635) (lf 900825483422728250) (lf 6376087635) (lf 6376087635)) (node (lf 3309863) (lf 138001460477960) (lf 3309863) (lf 3309863))) (node (node (lf 1187975) (lf 9329164378) (lf 891820484265033796) (lf 1187975)) (node (lf 12685058205) (lf 9150404810258172526636) (lf 12685058205) (lf 12685058205)) (node (lf 15906676933) (lf 8486403099391829803072) (lf 15906676933) (lf 15906676933)) (node (lf 3318163) (lf 16844718118) (lf 3318163) (lf 3318163))) (node (node (lf 7896026202252887867526) (lf 819738701105381400) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 127008023060679) (lf 819754093328646196) (lf 127008023060679) (lf 127008023060679)) (node (lf 131957436235950) (lf 1035937872303833160) (lf 131957436235950) (lf 131957436235950)) (node (lf 1008889888475185176) (lf 999880487445102600) (lf 1008889888475185176) (lf 1008889888475185176))) (node (node (lf 124256760709283) (lf 9150611964845915668504) (lf 124256760709283) (lf 124256760709283)) (node (lf 16040714439) (lf 100061598400566) (lf 16040714439) (lf 16040714439)) (node (lf 17249018097) (lf 1026938369899003990) (lf 17249018097) (lf 17249018097)) (node (lf 900818890580885556) (lf 693631311650439180) (lf 900818890580885556) (lf 900818890580885556)))) (node (node (node (lf 1409392645) (lf 109960223506504) (lf 765696601867206682) (lf 1409392645)) (node (lf 12282388627) (lf 85770363306012) (lf 12282388627) (lf 12282388627)) (node (lf 1826911) (lf 109958276907066) (lf 1826911) (lf 1826911)) (node (lf 3391797) (lf 1130534357749841932) (lf 3391797) (lf 3391797))) (node (node (lf 1187981) (lf 126452897759334) (lf 1187981) (lf 1187981)) (node (lf 96111964126363120197550110) (lf 9150449846254446313516) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1108016365720846534) (lf 8412679173491640680512) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3441003) (lf 1130534359763107882) (lf 3441003) (lf 3441003))) (node (node (lf 32437673631771) (lf 7379562404179991855128) (lf 32437673631771) (lf 32437673631771)) (node (lf 44535120437257) (lf 864790089602433076) (lf 44535120437257) (lf 44535120437257)) (node (lf 811091) (lf 109959619362888) (lf 811091) (lf 811091)) (node (lf 85771235573788) (lf 84668301131784) (lf 85771235573788) (lf 85771235573788))) (node (node (lf 1400875) (lf 6715425576528734748700) (lf 1400875) (lf 1400875)) (node (lf 1080978823360086160) (lf 9150449851752004452406) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3318163) (lf 1117015860944044122) (lf 3318163) (lf 3318163)) (node (lf 100064618446902) (lf 5682272796012252938260) (lf 100064618446902) (lf 100064618446902)))) (node (node (node (lf 9739988966106397196292) (lf 131950724382796) (lf 93461709930534) (lf 9739988966106397196292)) (node (lf 11437512784544503578662) (lf 1008892085552283676) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15034212566) (lf 1080981565829988410) (lf 15034212566) (lf 15034212566)) (node (lf 3309887) (lf 137998776008726) (lf 3309887) (lf 3309887))) (node (node (lf 14161240211) (lf 136348502573176) (lf 14161240211) (lf 14161240211)) (node (lf 4765294659) (lf 94566456328236) (lf 4765294659) (lf 4765294659)) (node (lf 1876169) (lf 1026926275271098432) (lf 1876169) (lf 1876169)) (node (lf 3408249) (lf 138001863344196) (lf 3408249) (lf 3408249))) (node (node (lf 10537361549) (lf 8855337958876459368472) (lf 10537361549) (lf 10537361549)) (node (lf 99739700883462732043010058) (lf 963869282075770932) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121147495) (lf 136347495645260) (lf 8121147495) (lf 8121147495)) (node (lf 1116978478555529244) (lf 891817184522125320) (lf 1116978478555529244) (lf 1116978478555529244))) (node (node (lf 24741897609229) (lf 819740900128636956) (lf 24741897609229) (lf 24741897609229)) (node (lf 1605780) (lf 1080963973643862070) (lf 1605780) (lf 1605780)) (node (lf 3162383) (lf 136347898544218) (lf 3162383) (lf 3162383)) (node (lf 100064014286859) (lf 765693303735009300) (lf 100064014286859) (lf 100064014286859)))) (node (node (node (lf 81000834017446539126980612) (lf 123154362794074) (lf 936857579513495600) (lf 81000834017446539126980612)) (node (lf 1482905) (lf 810742494819418156) (lf 1482905) (lf 1482905)) (node (lf 7181475939) (lf 125352782102586) (lf 7181475939) (lf 7181475939)) (node (lf 3342663) (lf 1130514567479771162) (lf 3342663) (lf 3342663))) (node (node (lf 12147925125) (lf 8412490000317058220056) (lf 12147925125) (lf 12147925125)) (node (lf 11953832472922519257092) (lf 1008900882987483180) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 62129856929895) (lf 1026930672914759752) (lf 62129856929895) (lf 62129856929895)) (node (lf 100064618266635) (lf 1130534363252768862) (lf 100064618266635) (lf 100064618266635))) (node (node (lf 15100780689) (lf 963853890255241240) (lf 15100780689) (lf 15100780689)) (node (lf 6376005711) (lf 1035926877187555380) (lf 6376005711) (lf 6376005711)) (node (lf 206716307161176) (lf 8456585292) (lf 206716307161176) (lf 206716307161176)) (node (lf 963864884028997643) (lf 122052099637256) (lf 963864884028997643) (lf 963864884028997643))) (node (node (lf 7449485359) (lf 85769020981276) (lf 7449485359) (lf 7449485359)) (node (lf 999917328870719638) (lf 1008906379203444790) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3490073) (lf 126452293779558) (lf 3490073) (lf 3490073)) (node (lf 131948912001035) (lf 693636811892932630) (lf 131948912001035) (lf 131948912001035)))))) (node (node (node (node (node (lf 286725) (lf 105562176585792) (lf 1071939182068531222) (lf 286725)) (node (lf 7449468967) (lf 864776895462899740) (lf 7449468967) (lf 7449468967)) (node (lf 53332287348809) (lf 8855464076158700388406) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326235) (lf 131949851967594) (lf 3326235) (lf 3326235))) (node (node (lf 774698310208405636) (lf 126450683035659) (lf 130849266401328) (lf 774698310208405636)) (node (lf 1116998272919437464) (lf 8486313016404165951532) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 15369789635) (lf 131948912394298) (lf 15369789635) (lf 15369789635)) (node (lf 3244363) (lf 16844636196) (lf 3244363) (lf 3244363))) (node (node (lf 30238650343447) (lf 7379508360984463310872) (lf 30238650343447) (lf 30238650343447)) (node (lf 15369543813) (lf 1035922479409578028) (lf 15369543813) (lf 15369543813)) (node (lf 69826572574799) (lf 109959619117128) (lf 69826572574799) (lf 69826572574799)) (node (lf 819738698689216523) (lf 891789696731021320) (lf 819738698689216523) (lf 819738698689216523))) (node (node (lf 123158188490904) (lf 1026904284635807768) (lf 123158188490904) (lf 123158188490904)) (node (lf 6375989319) (lf 8412724202890844700724) (lf 6375989319) (lf 6375989319)) (node (lf 2056429) (lf 1026938369496268886) (lf 2056429) (lf 2056429)) (node (lf 1026915279751708683) (lf 7674512144379207122956) (lf 1026915279751708683) (lf 1026915279751708683)))) (node (node (node (lf 1335435) (lf 105561572507659) (lf 8191246163922941165590) (lf 1335435)) (node (lf 11216124835161333661712) (lf 8855337961075482624028) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 6107521051) (lf 1026926274868150330) (lf 6107521051) (lf 6107521051)) (node (lf 3309867) (lf 138003608223752) (lf 3309867) (lf 3309867))) (node (node (lf 1433735) (lf 1117015861950873696) (lf 936857580050448454) (lf 1433735)) (node (lf 35738356244527) (lf 963864884029112364) (lf 35738356244527) (lf 35738356244527)) (node (lf 65428391780391) (lf 963875879145537600) (lf 65428391780391) (lf 65428391780391)) (node (lf 3375461) (lf 16845045798) (lf 3375461) (lf 3375461))) (node (node (lf 48929945346069) (lf 819738703521300504) (lf 48929945346069) (lf 48929945346069)) (node (lf 8486466154191170060422) (lf 819754095341912116) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1974385) (lf 8412724213885960978504) (lf 1974385) (lf 1974385)) (node (lf 1080947480969019403) (lf 82466593488904) (lf 1080947480969019403) (lf 1080947480969019403))) (node (node (lf 10773132750418740527108) (lf 1116976278928293912) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 62127843434569) (lf 1080963973643714614) (lf 62127843434569) (lf 62127843434569)) (node (lf 17248821441) (lf 1035945570495938646) (lf 17248821441) (lf 17248821441)) (node (lf 98965375369268) (lf 8781343810401557757964) (lf 98965375369268) (lf 98965375369268)))) (node (node (node (lf 10000375941) (lf 123151745384455) (lf 7305793443383040573466) (lf 10000375941)) (node (lf 169328347856916) (lf 963856089278496796) (lf 169328347856916) (lf 169328347856916)) (node (lf 52232909938767) (lf 6040420410) (lf 52232909938767) (lf 52232909938767)) (node (lf 3408183) (lf 137998641790996) (lf 3408183) (lf 3408183))) (node (node (lf 1812111379) (lf 1117019160754192486) (lf 1812111379) (lf 1812111379)) (node (lf 105565935550638) (lf 8265042159511796252716) (lf 105565935550638) (lf 105565935550638)) (node (lf 16712081639) (lf 963875881829974080) (lf 16712081639) (lf 16712081639)) (node (lf 3375473) (lf 138002668585008) (lf 3375473) (lf 3375473))) (node (node (lf 85232590957989897477251082) (lf 8486367048604578218008) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 13490512069) (lf 864790091615698996) (lf 13490512069) (lf 13490512069)) (node (lf 2023651) (lf 1026938369496236108) (lf 2023651) (lf 2023651)) (node (lf 963856091224653852) (lf 130849265975304) (lf 963856091224653852) (lf 963856091224653852))) (node (node (lf 90067113590792198824411146) (lf 810733700873879580) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5839151171) (lf 8265042165009354391606) (lf 5839151171) (lf 5839151171)) (node (lf 3514795) (lf 1117018059967332442) (lf 3514795) (lf 3514795)) (node (lf 1008906381149601846) (lf 7453160227091591118868) (lf 1008906381149601846) (lf 1008906381149601846)))) (node (node (node (lf 221195) (lf 9329164364) (lf 108857557303334) (lf 221195)) (node (lf 1107989974220161174) (lf 8855464061865049227292) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510338137) (lf 7114276922) (lf 6510338137) (lf 6510338137)) (node (lf 3473729) (lf 1130517865746268182) (lf 3473729) (lf 3473729))) (node (node (lf 29139004497941) (lf 7379400274593406222360) (lf 29139004497941) (lf 29139004497941)) (node (lf 13624713411) (lf 963864885371519020) (lf 13624713411) (lf 13624713411)) (node (lf 1117024664420122824) (lf 9150620994035402981440) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3539321) (lf 1130525565549002822) (lf 3539321) (lf 3539321))) (node (node (lf 12684861589) (lf 1008889885857775640) (lf 12684861589) (lf 12684861589)) (node (lf 13826089098) (lf 98963160662068) (lf 13826089098) (lf 13826089098)) (node (lf 8523800631) (lf 1080987063388209228) (lf 8523800631) (lf 8523800631)) (node (lf 810742494416699403) (lf 891820483057057800) (lf 810742494416699403) (lf 810742494416699403))) (node (node (lf 130303739125901) (lf 8855256896282189807644) (lf 130303739125901) (lf 130303739125901)) (node (lf 48934106488855) (lf 8486466144289054965814) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326223) (lf 1035951066711900256) (lf 3326223) (lf 3326223)) (node (lf 117657073008698) (lf 7305766418486741418004) (lf 117657073008698) (lf 117657073008698))))) (node (node (node (node (lf 548883) (lf 1008911878707740736) (lf 1071939182068547606) (lf 548883)) (node (lf 16040583343) (lf 8412580074508629049372) (lf 16040583343) (lf 16040583343)) (node (lf 48934106505241) (lf 1035927978309894198) (lf 48934106505241) (lf 48934106505241)) (node (lf 3227941) (lf 137998641561608) (lf 3227941) (lf 3227941))) (node (node (lf 253963) (lf 131950724382810) (lf 891817185730150462) (lf 253963)) (node (lf 1414164371814629402) (lf 7084369473998944649260) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1035953273856082082) (lf 131949851967546) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3424599) (lf 138001863180324) (lf 3424599) (lf 3424599))) (node (node (lf 84023517546404981246148614) (lf 8264952076524132401176) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 56630687899719) (lf 94566456573996) (lf 56630687899719) (lf 56630687899719)) (node (lf 69826438324303) (lf 8486466154184659615816) (lf 69826438324303) (lf 69826438324303)) (node (lf 864774700399067160) (lf 675621309442588680) (lf 864774700399067160) (lf 864774700399067160))) (node (node (lf 2617548835) (lf 83571340165144) (lf 2617548835) (lf 2617548835)) (node (lf 14027448519) (lf 8486529193584326639668) (lf 14027448519) (lf 14027448519)) (node (lf 1941693) (lf 1117010363385856086) (lf 1941693) (lf 1941693)) (node (lf 1116987274916986924) (lf 675616913140924428) (lf 1116987274916986924) (lf 1116987274916986924)))) (node (node (node (lf 1597603) (lf 1008916276754251848) (lf 936831191771381782) (lf 1597603)) (node (lf 3557187619) (lf 85767947386908) (lf 3557187619) (lf 3557187619)) (node (lf 794715) (lf 1116998268757737530) (lf 794715) (lf 794715)) (node (lf 3457325) (lf 137998104821772) (lf 3457325) (lf 3457325))) (node (node (lf 1187857) (lf 125351439925259) (lf 1071965570348023878) (lf 1187857)) (node (lf 35738356211743) (lf 1080958476085575724) (lf 35738356211743) (lf 35738356211743)) (node (lf 13208400242012121219110) (lf 1035933474257207360) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3539301) (lf 1130507971483648042) (lf 3539301) (lf 3539301))) (node (node (lf 1261056275853262856) (lf 963853888912834584) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 44535120453701) (lf 98961147248692) (lf 44535120453701) (lf 44535120453701)) (node (lf 202317723467824) (lf 1008916276150272072) (lf 202317723467824) (lf 202317723467824)) (node (lf 774704900767711243) (lf 909809593067159560) (lf 774704900767711243) (lf 774704900767711243))) (node (node (lf 56628540137507) (lf 774704903854850076) (lf 56628540137507) (lf 56628540137507)) (node (lf 62128917192777) (lf 7896071254737473241142) (lf 62128917192777) (lf 62128917192777)) (node (lf 3195139) (lf 9150666042126304673878) (lf 3195139) (lf 3195139)) (node (lf 1026919677798285323) (lf 7453250294686092181516) (lf 1026919677798285323) (lf 1026919677798285323)))) (node (node (node (lf 73735) (lf 125351037075467) (lf 855777391849848868) (lf 73735)) (node (lf 12685058197) (lf 1026906483659063324) (lf 12685058197) (lf 12685058197)) (node (lf 69825364418639) (lf 7114162234) (lf 69825364418639) (lf 69825364418639)) (node (lf 3391803) (lf 1130517865612050452) (lf 3391803) (lf 3391803))) (node (node (lf 5570224147) (lf 136348770959466) (lf 5570224147) (lf 5570224147)) (node (lf 21475369022) (lf 900814491930394668) (lf 21475369022) (lf 21475369022)) (node (lf 2040039) (lf 105560230543424) (lf 2040039) (lf 2040039)) (node (lf 3482023) (lf 1130511271360757822) (lf 3482023) (lf 3482023))) (node (node (lf 10403070090) (lf 864774699795087384) (lf 10403070090) (lf 10403070090)) (node (lf 1663051) (lf 7896107282434980642868) (lf 1663051) (lf 1663051)) (node (lf 2056403) (lf 1117010363385823308) (lf 2056403) (lf 2056403)) (node (lf 1008892084880637959) (lf 130849265991688) (lf 1008892084880637959) (lf 1008892084880637959))) (node (node (lf 783720904639398026) (lf 9150395794262824747036) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1728707) (lf 900819989488533558) (lf 1728707) (lf 1728707)) (node (lf 3211529) (lf 1117019159478976602) (lf 3211529) (lf 3211529)) (node (lf 1035927978913873974) (lf 693635709696950292) (lf 1035927978913873974) (lf 1035927978913873974)))) (node (node (node (lf 1269899) (lf 1026938371845161046) (lf 130849266401318) (lf 1269899)) (node (lf 12953510041) (lf 1035913684658733084) (lf 12953510041) (lf 12953510041)) (node (lf 141302345490641) (lf 123152416636986) (lf 141302345490641) (lf 141302345490641)) (node (lf 3227973) (lf 137999044345882) (lf 3227973) (lf 3227973))) (node (node (lf 10537312403) (lf 8412417942723020161048) (lf 10537312403) (lf 10537312403)) (node (lf 14161600707) (lf 1026915279752085548) (lf 14161600707) (lf 14161600707)) (node (lf 1630363545429098538) (lf 105561572851776) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3359103) (lf 1130525565817438282) (lf 3359103) (lf 3359103))) (node (node (lf 4228112411) (lf 1080947480969445400) (lf 4228112411) (lf 4228112411)) (node (lf 5436448843) (lf 963869282344288308) (lf 5436448843) (lf 5436448843)) (node (lf 16712130775) (lf 1117018059967332428) (lf 16712130775) (lf 16712130775)) (node (lf 94561892663303) (lf 108857557303304) (lf 94561892663303) (lf 94561892663303))) (node (node (lf 1062952877763674252) (lf 900805692213379100) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 52232641372183) (lf 1026920777310224438) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162391) (lf 9150621013826612281444) (lf 3162391) (lf 3162391)) (node (lf 123154631229498) (lf 7674737328758622568468) (lf 123154631229498) (lf 123154631229498))))) (node (node (node (node (lf 1138821) (lf 105560230330375) (lf 7305766419586253045782) (lf 1138821)) (node (lf 35737416605713) (lf 864776898818342940) (lf 35737416605713) (lf 35737416605713)) (node (lf 66526963769369) (lf 9150666024534118629430) (lf 66526963769369) (lf 66526963769369)) (node (lf 3211559) (lf 16844636168) (lf 3211559) (lf 3211559))) (node (node (lf 647215) (lf 8456454151) (lf 999903577189843006) (lf 647215)) (node (lf 12953559213) (lf 8264961094718503436332) (lf 12953559213) (lf 12953559213)) (node (lf 1603336999258325028) (lf 900825484630753344) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3162463) (lf 138003608223780) (lf 3162463) (lf 3162463))) (node (node (lf 118209782145171) (lf 7379517368183718068248) (lf 118209782145171) (lf 118209782145171)) (node (lf 98531217785703672605851654) (lf 819754092120686644) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 110621361578709332299202606) (lf 963880279876485192) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 963853892201398296) (lf 891794094777597960) (lf 963853892201398296) (lf 963853892201398296))) (node (node (lf 6644097059) (lf 8486529178191163850776) (lf 6644097059) (lf 6644097059)) (node (lf 14966972619) (lf 900819985864540214) (lf 14966972619) (lf 14966972619)) (node (lf 1720444884563640382) (lf 9150593984532266614870) (lf 1720444884563640382) (lf 1720444884563640382)) (node (lf 819754097556504628) (lf 693631310845132812) (lf 819754097556504628) (lf 819754097556504628)))) (node (node (node (lf 1409359877) (lf 109960223342664) (lf 1071939182068957206) (lf 1409359877)) (node (lf 12148170915) (lf 85769021128732) (lf 12148170915) (lf 12148170915)) (node (lf 794653) (lf 1008916274136809530) (lf 794653) (lf 794653)) (node (lf 3244337) (lf 1130507969470382092) (lf 3244337) (lf 3244337))) (node (node (lf 3288473609) (lf 1117018061242564708) (lf 3288473609) (lf 3288473609)) (node (lf 69823216705591) (lf 864785691555921964) (lf 69823216705591) (lf 69823216705591)) (node (lf 16577847527) (lf 105561572606016) (lf 16577847527) (lf 16577847527)) (node (lf 3457383) (lf 1130517867088445482) (lf 3457383) (lf 3457383))) (node (node (lf 1253527) (lf 83569997725720) (lf 1253527) (lf 1253527)) (node (lf 44535120453641) (lf 1116991671687921716) (lf 44535120453641) (lf 44535120453641)) (node (lf 1153054011731837136) (lf 8855473093253559795784) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 819740903148535836) (lf 1071939182068416520) (lf 819740903148535836) (lf 819740903148535836))) (node (node (lf 10847144912192639614982) (lf 8855211860285916020764) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 123709085573321) (lf 8486367065097252634678) (lf 123709085573321) (lf 123709085573321)) (node (lf 3260675) (lf 1035951066443415642) (lf 3260675) (lf 3260675)) (node (lf 98964502642699) (lf 936825694213242892) (lf 98964502642699) (lf 98964502642699)))) (node (node (node (lf 1237127) (lf 7114162187) (lf 114355115524132) (lf 1237127)) (node (lf 30239992635415) (lf 1116978477548650524) (lf 30239992635415) (lf 30239992635415)) (node (lf 105785658223678075989245982) (lf 117653784674362) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3522875) (lf 137998775910422) (lf 3522875) (lf 3522875))) (node (node (lf 10403094675) (lf 1117024658043895920) (lf 10403094675) (lf 10403094675)) (node (lf 1581245) (lf 1035922479140929580) (lf 1581245) (lf 1581245)) (node (lf 1974501) (lf 9150593972437638709312) (lf 1974501) (lf 1974501)) (node (lf 3424627) (lf 138001460691006) (lf 3424627) (lf 3424627))) (node (node (lf 1946329101) (lf 8265042148516679974936) (lf 1946329101) (lf 1946329101)) (node (lf 58829979623499) (lf 8486403092794760036404) (lf 58829979623499) (lf 58829979623499)) (node (lf 1126035161941164210) (lf 126450683035724) (lf 1126035161941164210) (lf 1126035161941164210)) (node (lf 85771235967004) (lf 5905973256) (lf 85771235967004) (lf 85771235967004))) (node (node (lf 1417261) (lf 7379517370382741323804) (lf 1417261) (lf 1417261)) (node (lf 1720516) (lf 1026920777310109750) (lf 1720516) (lf 1720516)) (node (lf 3178765) (lf 8456585306) (lf 3178765) (lf 3178765)) (node (lf 1080963975187660854) (lf 891794094777745428) (lf 1080963975187660854) (lf 1080963975187660854)))) (node (node (node (lf 42334217805837) (lf 1117010364392734806) (lf 1071961172301299760) (lf 42334217805837)) (node (lf 16711606425) (lf 9150666010240467468316) (lf 16711606425) (lf 16711606425)) (node (lf 140752589668560) (lf 125351439925306) (lf 140752589668560) (lf 140752589668560)) (node (lf 3227975) (lf 1130507970409906202) (lf 3227975) (lf 3227975))) (node (node (lf 12147957909) (lf 7379472332187444281368) (lf 12147957909) (lf 12147957909)) (node (lf 55530505150531) (lf 1116987273641672748) (lf 55530505150531) (lf 55530505150531)) (node (lf 16175177901) (lf 963880277192048712) (lf 16175177901) (lf 16175177901)) (node (lf 3473791) (lf 1130534362313244752) (lf 3473791) (lf 3473791))) (node (node (lf 6375858207) (lf 8265105198911463276568) (lf 6375858207) (lf 6375858207)) (node (lf 1695823) (lf 8855401024664405458996) (lf 1695823) (lf 1695823)) (node (lf 2039929) (lf 1117019159478976588) (lf 2039929) (lf 2039929)) (node (lf 94567060308012) (lf 114355115524104) (lf 94567060308012) (lf 94567060308012))) (node (node (lf 3288719403) (lf 1008892084880883740) (lf 3288719403) (lf 3288719403)) (node (lf 103367511432038939215052822) (lf 1116992771199811638) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3293463) (lf 1117018060370149476) (lf 3293463) (lf 3293463)) (node (lf 9060565050) (lf 999880487445659668) (lf 9060565050) (lf 9060565050))))) (node (node (node (node (lf 1204359) (lf 1080969471201902603) (lf 882787996242837526) (lf 1204359)) (node (lf 11215908654132681342992) (lf 8265042150715703230492) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6376087627) (lf 105558217064506) (lf 6376087627) (lf 6376087627)) (node (lf 3162411) (lf 138001997414408) (lf 3162411) (lf 3162411))) (node (node (lf 1433745) (lf 1026943869403299936) (lf 8191246189211708604484) (lf 1433745)) (node (lf 12684992669) (lf 819749698637578284) (lf 12684992669) (lf 12684992669)) (node (lf 129757741859012) (lf 900825485704495168) (lf 129757741859012) (lf 129757741859012)) (node (lf 3342687) (lf 138001460477990) (lf 3342687) (lf 3342687))) (node (node (lf 963870386017198214) (lf 8264961083723387158552) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 127008023044291) (lf 7896026217641687826484) (lf 127008023044291) (lf 127008023044291)) (node (lf 1080995317645164718) (lf 109958277054536) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 1008889888743620632) (lf 1071938082556772360) (lf 1008889888743620632) (lf 1008889888743620632))) (node (node (lf 55528894275619) (lf 1026904286380720152) (lf 55528894275619) (lf 55528894275619)) (node (lf 16040845519) (lf 1008906378532044854) (lf 16040845519) (lf 16040845519)) (node (lf 17249018081) (lf 8855464093750886432854) (lf 17249018081) (lf 17249018081)) (node (lf 900818886352863243) (lf 7231817308207136849932) (lf 900818886352863243) (lf 900818886352863243)))) (node (node (node (lf 2483134469) (lf 117656804573260) (lf 765696602269892634) (lf 2483134469)) (node (lf 819754100241744018) (lf 963856088204754972) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 53332690034775) (lf 1080973869248479290) (lf 53332690034775) (lf 53332690034775)) (node (lf 3424565) (lf 1130485979774369812) (lf 3424565) (lf 3424565))) (node (node (lf 14026940557) (lf 126450951569419) (lf 14026940557) (lf 14026940557)) (node (lf 96114251522628260181950494) (lf 864785694911365164) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 16175128805) (lf 8486466149786613104704) (lf 16175128805) (lf 16175128805)) (node (lf 3457387) (lf 138001460478000) (lf 3457387) (lf 3457387))) (node (node (lf 50031738724379) (lf 864774696439644184) (lf 50031738724379) (lf 50031738724379)) (node (lf 48933166948361) (lf 7896071253637961613364) (lf 48933166948361) (lf 48933166948361)) (node (lf 811059) (lf 1080973870188331080) (lf 811059) (lf 811059)) (node (lf 864776899422322716) (lf 93461307228168) (lf 864776899422322716) (lf 864776899422322716))) (node (node (lf 32438747504683) (lf 810733698726395932) (lf 32438747504683) (lf 32438747504683)) (node (lf 1080987069898670224) (lf 864791192469504054) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3326211) (lf 123153758814298) (lf 3326211) (lf 3326211)) (node (lf 100064886882358) (lf 675621310516346900) (lf 100064886882358) (lf 100064886882358)))) (node (node (node (lf 79791760533807327459983364) (lf 136348502523980) (lf 1071961172301299750) (lf 79791760533807327459983364)) (node (lf 11437512784544503578646) (lf 8855446047466539712540) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15034212558) (lf 117656200593466) (lf 15034212558) (lf 15034212558)) (node (lf 3350935) (lf 1130507970141470742) (lf 3350935) (lf 3350935))) (node (node (lf 1220629) (lf 136347898544139) (lf 1220629) (lf 1220629)) (node (lf 5033730115) (lf 963864884297777196) (lf 5033730115) (lf 5033730115)) (node (lf 16712081609) (lf 8855464081656258527296) (lf 16712081609) (lf 16712081609)) (node (lf 3424633) (lf 1130525565414785092) (lf 3424633) (lf 3424633))) (node (node (lf 12684861595) (lf 9150485864056349065240) (lf 12684861595) (lf 12684861595)) (node (lf 99740291179273090748661770) (lf 98962086920244) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121147479) (lf 8456454220) (lf 8121147479) (lf 8121147479)) (node (lf 1116978477548142603) (lf 936853181466918920) (lf 1116978477548142603) (lf 1116978477548142603))) (node (node (lf 26941055082509) (lf 8264961085922410414108) (lf 26941055082509) (lf 26941055082509)) (node (lf 1761367) (lf 100064014467126) (lf 1761367) (lf 1761367)) (node (lf 3211535) (lf 8486529217773582450784) (lf 3211535) (lf 3211535)) (node (lf 105557411708939) (lf 855765297221992468) (lf 105557411708939) (lf 105557411708939)))) (node (node (node (lf 95118293082253) (lf 123151745499147) (lf 108857557303344) (lf 95118293082253)) (node (lf 2039989) (lf 7084360466799689891884) (lf 2039989) (lf 2039989)) (node (lf 6778806339) (lf 126450951569466) (lf 6778806339) (lf 6778806339)) (node (lf 3457353) (lf 1130517866014703642) (lf 3457353) (lf 3457353))) (node (node (lf 6641530511650192507012) (lf 774702705905336344) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 13490495683) (lf 1026915280154820652) (lf 13490495683) (lf 13490495683)) (node (lf 69826572574827) (lf 1035937872303718472) (lf 69826572574827) (lf 69826572574827)) (node (lf 117656804573195) (lf 675616911396012040) (lf 117656804573195) (lf 117656804573195))) (node (node (lf 15101075613) (lf 8855401009271242670104) (lf 15101075613) (lf 15101075613)) (node (lf 7449747535) (lf 98963160776756) (lf 7449747535) (lf 7449747535)) (node (lf 25233924184) (lf 1117024657037197388) (lf 25233924184) (lf 25233924184)) (node (lf 963864887586111532) (lf 130849266401288) (lf 963864887586111532) (lf 963864887586111532))) (node (node (lf 3154468903) (lf 1080949679992553500) (lf 3154468903) (lf 3154468903)) (node (lf 1108007568553951382) (lf 9150593966940080570422) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3195163) (lf 9150666050922397696102) (lf 3195163) (lf 3195163)) (node (lf 136348502523962) (lf 765694402843934742) (lf 136348502523962) (lf 136348502523962)))))) (node (node (node (node (node (lf 548869) (lf 105558217064459) (lf 891795194289373206) (lf 548869)) (node (lf 7449600047) (lf 7896071240443822080028) (lf 7449600047) (lf 7449600047)) (node (lf 66526963769431) (lf 1026920779055136822) (lf 66526963769431) (lf 66526963769431)) (node (lf 3440925) (lf 136347898544234) (lf 3440925) (lf 3440925))) (node (node (lf 774704907278172292) (lf 7114276875) (lf 7305793463174249873470) (lf 774704907278172292)) (node (lf 34638576115755) (lf 810742498040643628) (lf 34638576115755) (lf 34638576115755)) (node (lf 15369789603) (lf 136347495776314) (lf 15369789603) (lf 15369789603)) (node (lf 3178833) (lf 138000118136868) (lf 3178833) (lf 3178833))) (node (node (lf 47832447000599) (lf 810731500911099928) (lf 47832447000599) (lf 47832447000599)) (node (lf 1026930679425286276) (lf 9150620983040286703660) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 69826572574767) (lf 963880277460566088) (lf 69826572574767) (lf 69826572574767)) (node (lf 819738704393715736) (lf 936825693675814920) (lf 819738704393715736) (lf 819738704393715736))) (node (node (lf 123158188490896) (lf 83569997987864) (lf 123158188490896) (lf 123158188490896)) (node (lf 7449731143) (lf 8486511179185817124916) (lf 7449731143) (lf 7449731143)) (node (lf 2056381) (lf 1035945568885227606) (lf 2056381) (lf 2056381)) (node (lf 94567328989228) (lf 666609716570521612) (lf 94567328989228) (lf 94567328989228)))) (node (node (node (lf 1597579) (lf 109960223096904) (lf 8781541974282720559126) (lf 1597579)) (node (lf 1466419) (lf 9150485866255372320796) (lf 1466419) (lf 1466419)) (node (lf 52232909905947) (lf 1035933474257109050) (lf 52232909905947) (lf 52232909905947)) (node (lf 3375405) (lf 138004682096648) (lf 3375405) (lf 3375405))) (node (node (lf 1695879) (lf 1117015862219309152) (lf 8191291226307494019142) (lf 1695879)) (node (lf 35738356244511) (lf 94564040261676) (lf 35738356244511) (lf 35738356244511)) (node (lf 61029808136231) (lf 105559156686912) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391845) (lf 138003608223782) (lf 3391845) (lf 3391845))) (node (node (lf 48929945346057) (lf 864774695634288664) (lf 48929945346057) (lf 48929945346057)) (node (lf 8486466157489772093574) (lf 819754096684089396) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 62129856716849) (lf 8486511190180933402696) (lf 62129856716849) (lf 62129856716849)) (node (lf 1116976279532273688) (lf 855766396733407240) (lf 1116976279532273688) (lf 1116976279532273688))) (node (node (lf 10773348927599370608674) (lf 7379472334386467536924) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 53331750395977) (lf 1116992771199549494) (lf 53331750395977) (lf 53331750395977)) (node (lf 1157561459784024256) (lf 1080981565830152278) (lf 1157561459784024256) (lf 1157561459784024256)) (node (lf 1008905279020367879) (lf 765688905285812236) (lf 1008905279020367879) (lf 1008905279020367879)))) (node (node (node (lf 13221601413) (lf 123154362794060) (lf 891797394520850458) (lf 13221601413)) (node (lf 1387137825643986964) (lf 8855401011470265925660) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 69825364451415) (lf 123151745384506) (lf 69825364451415) (lf 69825364451415)) (node (lf 3424567) (lf 1130507970007253012) (lf 3424567) (lf 3424567))) (node (node (lf 5570207763) (lf 126452897923174) (lf 5570207763) (lf 5570207763)) (node (lf 12819284142) (lf 8486403088396713525292) (lf 12819284142) (lf 12819284142)) (node (lf 16175128777) (lf 1008911876090445888) (lf 16175128777) (lf 16175128777)) (node (lf 3408241) (lf 16845045808) (lf 3408241) (lf 3408241))) (node (node (lf 85232590957989897410068490) (lf 864774698452910104) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14027399367) (lf 8855301945472603127860) (lf 14027399367) (lf 14027399367)) (node (lf 2023635) (lf 1035945568885194828) (lf 2023635) (lf 2023635)) (node (lf 963856087935844363) (lf 108856349081608) (lf 963856087935844363) (lf 963856087935844363))) (node (node (lf 90068884478223274941366282) (lf 8264952078723155656732) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5839151123) (lf 8412616117599299239990) (lf 5839151123) (lf 5839151123)) (node (lf 3547567) (lf 125352782102618) (lf 3547567) (lf 3547567)) (node (lf 1008906381418037302) (lf 675621313871790100) (lf 1008906381418037302) (lf 1008906381418037302)))) (node (node (node (lf 352267) (lf 117653784674311) (lf 999907975236206630) (lf 352267)) (node (lf 12953510069) (lf 9150611967044938924060) (lf 12953510069) (lf 12953510069)) (node (lf 6510338129) (lf 131948912263226) (lf 6510338129) (lf 6510338129)) (node (lf 3522881) (lf 137998776336406) (lf 3522881) (lf 3522881))) (node (node (lf 29138736029701) (lf 702645109854011416) (lf 29138736029701) (lf 29138736029701)) (node (lf 14161584323) (lf 9150548925446248644652) (lf 14161584323) (lf 14161584323)) (node (lf 61030076604459) (lf 1035933475868033088) (lf 61030076604459) (lf 61030076604459)) (node (lf 3187075) (lf 1130534361642156102) (lf 3187075) (lf 3187075))) (node (node (lf 12684861581) (lf 1026904284635693080) (lf 12684861581) (lf 12684861581)) (node (lf 13624688778) (lf 1080962874132234292) (lf 13624688778) (lf 13624688778)) (node (lf 7986798679) (lf 1117015860944044108) (lf 7986798679) (lf 7986798679)) (node (lf 810742500255236140) (lf 936856480001851400) (lf 810742500255236140) (lf 810742500255236140))) (node (node (lf 103365704237196) (lf 9150404801462079504412) (lf 103365704237196) (lf 103365704237196)) (node (lf 52232641470487) (lf 963870382929657910) (lf 52232641470487) (lf 52232641470487)) (node (lf 3178773) (lf 123153758896224) (lf 3178773) (lf 3178773)) (node (lf 9060433978) (lf 855765298966937620) (lf 9060433978) (lf 9060433978))))) (node (node (node (node (lf 548899) (lf 1026926274868150283) (lf 765694403246637078) (lf 548899)) (node (lf 130854635823274) (lf 8486367050803601473564) (lf 130854635823274) (lf 130854635823274)) (node (lf 66526426882073) (lf 1080963973644107830) (lf 66526426882073) (lf 66526426882073)) (node (lf 3260709) (lf 137998775795720) (lf 3260709) (lf 3260709))) (node (node (lf 253959) (lf 136348502523994) (lf 8191246185913173721150) (lf 253959)) (node (lf 1414164371814563866) (lf 7379517379178834346028) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1876069) (lf 136347898544186) (lf 1876069) (lf 1876069)) (node (lf 3178841) (lf 138001997414436) (lf 3178841) (lf 3178841))) (node (node (lf 84023517546408279848181766) (lf 8855247886883911794712) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 56630687883331) (lf 9150666019036560490540) (lf 56630687883331) (lf 56630687883331)) (node (lf 69826438291535) (lf 963880278534307912) (lf 69826438291535) (lf 69826438291535)) (node (lf 864774695634010123) (lf 81366410756104) (lf 864774695634010123) (lf 864774695634010123))) (node (node (lf 2885984291) (lf 8412724187497681911832) (lf 2885984291) (lf 2885984291)) (node (lf 14966989007) (lf 8855464075059188760628) (lf 14966989007) (lf 14966989007)) (node (lf 140754267504828) (lf 117656200626262) (lf 140754267504828) (lf 140754267504828)) (node (lf 94566456066055) (lf 7305586270103599759372) (lf 94566456066055) (lf 94566456066055)))) (node (node (node (lf 7158066364012550996100) (lf 1008916277022687304) (lf 8191291199919214952470) (lf 7158066364012550996100)) (node (lf 3557187603) (lf 1008892084881031196) (lf 3557187603) (lf 3557187603)) (node (lf 745549) (lf 105561572507706) (lf 745549) (lf 745549)) (node (lf 3522861) (lf 137998104838156) (lf 3522861) (lf 3522861))) (node (node (lf 1140957193) (lf 1080989263955099748) (lf 999910174259609674) (lf 1140957193)) (node (lf 69823350956087) (lf 1116987273641410604) (lf 69823350956087) (lf 69823350956087)) (node (lf 13208400238163494748198) (lf 105560230428736) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3359079) (lf 1130511270018580522) (lf 3359079) (lf 3359079))) (node (node (lf 1261056275853246472) (lf 83568923983896) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 48933166964805) (lf 98962086772788) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175194321) (lf 9150611991234194735176) (lf 16175194321) (lf 16175194321)) (node (lf 774704907143184412) (lf 936831191234035720) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 56628540203047) (lf 8264916049926136627228) (lf 56628540203047) (lf 56628540203047)) (node (lf 101553310987325458780586000) (lf 864791190053584950) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3219847) (lf 1080981566769725526) (lf 3219847) (lf 3219847)) (node (lf 98965375500340) (lf 855760899175481356) (lf 98965375500340) (lf 98965375500340)))) (node (node (node (lf 188423) (lf 125353654517836) (lf 1071961172301299748) (lf 188423)) (node (lf 103366241173652) (lf 1035913683048022044) (lf 103366241173652) (lf 103366241173652)) (node (lf 105784551419033653416149022) (lf 131948912148538) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3440955) (lf 1130525562193559572) (lf 3440955) (lf 3440955))) (node (node (lf 3422773267) (lf 9060728938) (lf 3422773267) (lf 3422773267)) (node (lf 175926223028272) (lf 94564040409132) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892553) (lf 1080969471202115648) (lf 1892553) (lf 1892553)) (node (lf 3539313) (lf 1130512370872401982) (lf 3539313) (lf 3539313))) (node (node (lf 1286173) (lf 900803493458673688) (lf 1286173) (lf 1286173)) (node (lf 50033081294923) (lf 900818887560986676) (lf 50033081294923) (lf 50033081294923)) (node (lf 2056371) (lf 117656200593484) (lf 2056371) (lf 2056371)) (node (lf 1008892084880637963) (lf 93461709930504) (lf 1008892084880637963) (lf 1008892084880637963))) (node (node (lf 95669055742090) (lf 810733703289798684) (lf 95669055742090) (lf 95669055742090)) (node (lf 1728659) (lf 963870381587398710) (lf 1728659) (lf 1728659)) (node (lf 3227913) (lf 126452293746778) (lf 3227913) (lf 3227913)) (node (lf 100064618692662) (lf 765693303332306964) (lf 100064618692662) (lf 100064618692662)))) (node (node (node (lf 1400971) (lf 1035945571099918422) (lf 855777391849898026) (lf 1400971)) (node (lf 16711688375) (lf 1080949679992946716) (lf 16711688375) (lf 16711688375)) (node (lf 15101321425) (lf 1117015860944044090) (lf 15101321425) (lf 15101321425)) (node (lf 3293509) (lf 137999044362266) (lf 3293509) (lf 3293509))) (node (node (lf 12147925139) (lf 8486204919017992585240) (lf 12147925139) (lf 12147925139)) (node (lf 15235342531) (lf 1035922479141044268) (lf 15235342531) (lf 15235342531)) (node (lf 1630363545428901930) (lf 9150666030031676768320) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3383707) (lf 1130534361910591562) (lf 3383707) (lf 3383707))) (node (node (lf 6375596059) (lf 1116976278525280280) (lf 6375596059) (lf 6375596059)) (node (lf 44535388921869) (lf 8265105214304626065460) (lf 44535388921869) (lf 44535388921869)) (node (lf 16577781975) (lf 125352782102604) (lf 16577781975) (lf 16577781975)) (node (lf 94561892663307) (lf 999907975236206600) (lf 94561892663307) (lf 94561892663307))) (node (node (lf 1062952877763674252) (lf 85767007715356) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 103367511432038939215151174) (lf 1035927976699183158) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3211543) (lf 1080989262411546724) (lf 3211543) (lf 3211543)) (node (lf 125353386082362) (lf 891794095985967124) (lf 125353386082362) (lf 125353386082362))))) (node (node (node (node (lf 1204357) (lf 105560230330379) (lf 855766398478565398) (lf 1204357)) (node (lf 62126769446957) (lf 900805692481929244) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526426767385) (lf 1080963974583681078) (lf 66526426767385) (lf 66526426767385)) (node (lf 3227943) (lf 138000118136840) (lf 3227943) (lf 3227943))) (node (node (lf 81605370723245044590002182) (lf 9060728922) (lf 1071961172301512766) (lf 81605370723245044590002182)) (node (lf 12953559197) (lf 8412535047308448284716) (lf 12953559197) (lf 12953559197)) (node (lf 195719848296484) (lf 8265042170506912530496) (lf 195719848296484) (lf 195719848296484)) (node (lf 3211615) (lf 138004682096676) (lf 3211615) (lf 3211615))) (node (node (lf 819738705199775878) (lf 819738700165857304) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 98531217821735768226848774) (lf 7084369478396991160372) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 110621361574202983892762670) (lf 1008916274136957000) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 83568923705351) (lf 936830091722391560) (lf 83568923705351) (lf 83568923705351))) (node (node (lf 12013887651) (lf 1026904285038542872) (lf 12013887651) (lf 12013887651)) (node (lf 16040714443) (lf 100060658876470) (lf 16040714443) (lf 16040714443)) (node (lf 1720444884563509310) (lf 1008923972731666518) (lf 1720444884563509310) (lf 1720444884563509310)) (node (lf 98965375107124) (lf 693631310979350540) (lf 98965375107124) (lf 98965375107124)))) (node (node (node (lf 2483101701) (lf 1080973870792310856) (lf 765696601867190298) (lf 2483101701)) (node (lf 12148170899) (lf 1080949679992700956) (lf 12148170899) (lf 12148170899)) (node (lf 630813) (lf 1026930672914726970) (lf 630813) (lf 630813)) (node (lf 3309873) (lf 1130514566540247052) (lf 3309873) (lf 3309873))) (node (node (lf 5435957257) (lf 125353386295396) (lf 5435957257) (lf 5435957257)) (node (lf 69823216705583) (lf 864785692495446060) (lf 69823216705583) (lf 69823216705583)) (node (lf 16040911047) (lf 963875879414054976) (lf 16040911047) (lf 16040911047)) (node (lf 3359083) (lf 138000118513706) (lf 3359083) (lf 3359083))) (node (node (lf 1253525) (lf 1116976278525132824) (lf 1253525) (lf 1253525)) (node (lf 48933166964745) (lf 98964502691892) (lf 48933166964745) (lf 48933166964745)) (node (lf 974947) (lf 1035937873914544200) (lf 974947) (lf 974947)) (node (lf 819740903416971292) (lf 891797393312530440) (lf 819740903416971292) (lf 819740903416971292))) (node (node (lf 10847144912193109417990) (lf 9150359765465805717532) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 123709085524113) (lf 864791191127326774) (lf 123709085524113) (lf 123709085524113)) (node (lf 3285391) (lf 123152416637018) (lf 3285391) (lf 3285391)) (node (lf 100064886734902) (lf 999876089399148556) (lf 100064886734902) (lf 100064886734902)))) (node (node (node (lf 1630343) (lf 131950455947340) (lf 122052099637284) (lf 1630343)) (node (lf 34638307581975) (lf 8412724189696705167388) (lf 34638307581975) (lf 34638307581975)) (node (lf 123710025162959) (lf 1035945568885194810) (lf 123710025162959) (lf 123710025162959)) (node (lf 3211583) (lf 137998775926806) (lf 3211583) (lf 3211583))) (node (node (lf 10403111059) (lf 131949851967499) (lf 10403111059) (lf 10403111059)) (node (lf 2105537) (lf 94565114150956) (lf 2105537) (lf 2105537)) (node (lf 16711983305) (lf 1008911878103760960) (lf 16711983305) (lf 16711983305)) (node (lf 3252619) (lf 1130525565012131902) (lf 3252619) (lf 3252619))) (node (node (lf 1279038238836817932) (lf 8412616101106624823320) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 58829979639883) (lf 9150485879449511854132) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023543) (lf 7114276940) (lf 2023543) (lf 2023543)) (node (lf 1080949679992307723) (lf 130849266073608) (lf 1080949679992307723) (lf 1080949679992307723))) (node (node (lf 26941055131685) (lf 819740899189112860) (lf 26941055131685) (lf 26941055131685)) (node (lf 1720468) (lf 1035927976699068470) (lf 1720468) (lf 1720468)) (node (lf 3195149) (lf 1117024657037197402) (lf 3195149) (lf 3195149)) (node (lf 1080963973643681803) (lf 936830091722539028) (lf 1080963973643681803) (lf 1080963973643681803)))) (node (node (node (lf 80999653353768227677749252) (lf 117656804900950) (lf 891820483057057840) (lf 80999653353768227677749252)) (node (lf 1581237) (lf 1116978477951549468) (lf 1581237) (lf 1581237)) (node (lf 1859683) (lf 1080989262411497530) (lf 1859683) (lf 1859683)) (node (lf 3260743) (lf 1130511268944838682) (lf 3260743) (lf 3260743))) (node (node (lf 10537312389) (lf 7895981166252251250712) (lf 10537312389) (lf 10537312389)) (node (lf 55530505183301) (lf 94566456442924) (lf 55530505183301) (lf 55530505183301)) (node (lf 15906676909) (lf 109957203198024) (lf 15906676909) (lf 15906676909)) (node (lf 3539327) (lf 138003608223832) (lf 3539327) (lf 3539327))) (node (node (lf 12953297049) (lf 8412679151501408124952) (lf 12953297049) (lf 12953297049)) (node (lf 5436465227) (lf 1008905279020679220) (lf 5436465227) (lf 5436465227)) (node (lf 206716307161176) (lf 126452293746764) (lf 206716307161176) (lf 206716307161176)) (node (lf 94563100622859) (lf 999913472794427400) (lf 94563100622859) (lf 94563100622859))) (node (node (lf 3288719399) (lf 1026906483658801180) (lf 3288719399) (lf 3288719399)) (node (lf 122609976533143) (lf 100064014581814) (lf 122609976533143) (lf 122609976533143)) (node (lf 3326231) (lf 1080990361923174502) (lf 3326231) (lf 3326231)) (node (lf 7114014731) (lf 1071938082557329428) (lf 7114014731) (lf 7114014731))))) (node (node (node (node (lf 1335431) (lf 1116998269764829248) (lf 8781532967083465801750) (lf 1335431)) (node (lf 11216124826914795126800) (lf 8412616103305648078876) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6376087579) (lf 963875879145439290) (lf 6376087579) (lf 6376087579)) (node (lf 3195179) (lf 138002265882632) (lf 3195179) (lf 3195179))) (node (node (lf 1695889) (lf 1035951068658057312) (lf 936856480538820676) (lf 1695889)) (node (lf 864795044384964764) (lf 864785690750566444) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1892455) (lf 8855337980866691924032) (lf 1892455) (lf 1892455)) (node (lf 3490145) (lf 138001997414438) (lf 3490145) (lf 3490145))) (node (node (lf 963870385950048390) (lf 8412535036313332006936) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 127008023109831) (lf 819754094268170292) (lf 127008023109831) (lf 127008023109831)) (node (lf 131957436039342) (lf 1080973869248626760) (lf 131957436039342) (lf 131957436039342)) (node (lf 1026904284635267083) (lf 693636807732150280) (lf 1026904284635267083) (lf 1026904284635267083))) (node (node (lf 55528894341157) (lf 1035911484293300248) (lf 55528894341157) (lf 55528894341157)) (node (lf 8781650092566125297862) (lf 1026920777309962294) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17249018049) (lf 1026938371241181270) (lf 17249018049) (lf 17249018049)) (node (lf 98965106819124) (lf 7305604284502109274124) (lf 98965106819124) (lf 98965106819124)))) (node (node (node (lf 2483200005) (lf 6040420359) (lf 7010528444612839030810) (lf 2483200005)) (node (lf 1482805) (lf 8265105201110486532124) (lf 1482805) (lf 1482805)) (node (lf 69825498701915) (lf 1117002666804314170) (lf 69825498701915) (lf 69825498701915)) (node (lf 3473717) (lf 1130488178797658132) (lf 3473717) (lf 3473717))) (node (node (lf 1712273) (lf 126453166194790) (lf 1712273) (lf 1712273)) (node (lf 105565935550638) (lf 900814488574951468) (lf 105565935550638) (lf 105565935550638)) (node (lf 16711999717) (lf 963875880487796800) (lf 16711999717) (lf 16711999717)) (node (lf 3244399) (lf 138001863180336) (lf 3244399) (lf 3244399))) (node (node (lf 50031738740763) (lf 7896071238244798824472) (lf 50031738740763) (lf 50031738740763)) (node (lf 48933703852041) (lf 864790090541957172) (lf 48933703852041) (lf 48933703852041)) (node (lf 679987) (lf 1117002667207360584) (lf 679987) (lf 679987)) (node (lf 864776894657298443) (lf 3221520392) (lf 864776894657298443) (lf 864776894657298443))) (node (node (lf 32438613270563) (lf 7084360458003596869660) (lf 32438613270563) (lf 32438613270563)) (node (lf 8855446076609906933904) (lf 900819986133090358) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3350935) (lf 1035953265466703962) (lf 3350935) (lf 3350935)) (node (lf 963870384875814966) (lf 6272568606372032331796) (lf 963870384875814966) (lf 963870384875814966)))) (node (node (node (lf 9740205138888510980100) (lf 136347495530507) (lf 891820483057057830) (lf 9740205138888510980100)) (node (lf 11437512780695877238806) (lf 9150593952646429409308) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123160269340878) (lf 123151745499194) (lf 123160269340878) (lf 123160269340878)) (node (lf 3375425) (lf 1130511268676403222) (lf 3375425) (lf 3375425))) (node (node (lf 15944596496403) (lf 136348771008632) (lf 15944596496403) (lf 15944596496403)) (node (lf 5570601027) (lf 8265105209906579554348) (lf 5570601027) (lf 5570601027)) (node (lf 2040049) (lf 9150611986836148224064) (lf 2040049) (lf 2040049)) (node (lf 3449251) (lf 1130534361507938372) (lf 3449251) (lf 3449251))) (node (node (lf 86322065875085) (lf 900803496814116888) (lf 86322065875085) (lf 86322065875085)) (node (lf 99740291233317385788735498) (lf 1008905279020564532) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121147447) (lf 1026943867054456908) (lf 8121147447) (lf 8121147447)) (node (lf 1116978478823964700) (lf 104459510726664) (lf 1116978478823964700) (lf 1116978478823964700))) (node (node (lf 1351106279510458380) (lf 8412535038512355262492) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 48934106587207) (lf 963870381855916086) (lf 48934106587207) (lf 48934106587207)) (node (lf 3244303) (lf 1026943867457142880) (lf 3244303) (lf 3244303)) (node (lf 109960223064122) (lf 891794094777827348) (lf 109960223064122) (lf 109960223064122)))) (node (node (node (lf 95118293049477) (lf 125351037190155) (lf 999907975236206640) (lf 95118293049477)) (node (lf 1581209) (lf 7379508371979579588652) (lf 1581209) (lf 1581209)) (node (lf 7181492323) (lf 1080990361923141690) (lf 7181492323) (lf 7181492323)) (node (lf 3490121) (lf 137999044771866) (lf 3490121) (lf 3490121))) (node (node (lf 1237015) (lf 9150359763266782461976) (lf 1237015) (lf 1237015)) (node (lf 15369543875) (lf 8855464070661142249516) (lf 15369543875) (lf 15369543875)) (node (lf 62129856929871) (lf 109958276939848) (lf 62129856929871) (lf 62129856929871)) (node (lf 123154362793995) (lf 76968229961736) (lf 123154362793995) (lf 123154362793995))) (node (node (lf 15101075609) (lf 9150548914451132366872) (lf 15101075609) (lf 15101075609)) (node (lf 5302214727) (lf 1080962874132348980) (lf 5302214727) (lf 5302214727)) (node (lf 2040055) (lf 131949851967564) (lf 2040055) (lf 2040055)) (node (lf 94564040146955) (lf 5682263784414951669772) (lf 94564040146955) (lf 94564040146955))) (node (node (lf 4228243499) (lf 1116978477548388380) (lf 4228243499) (lf 4228243499)) (node (lf 1108003719927611542) (lf 1008906380545622070) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3244315) (lf 1080990362862747750) (lf 3244315) (lf 3244315)) (node (lf 136348770959418) (lf 82466593603606) (lf 136348770959418) (lf 136348770959418)))))))
set_option maxRecDepth 524288 in
private def p27183 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x460636b85f0a2ff17c48bec6d70bbd45ee2f09179a1c604228bbc0970a4e08862f182210c6f16ec31b517582d605bc7345173800e0c528b8c06500ce39c28b7c0b9016a38828b6c06b010945ae2848a84a2cb45948b381d722d339cc0b58e5aa2cf39c40b58e58a2cb39540b58e6ca2c71b9c2f6516180b6457e04b912da25a172a8aec6c10c013a367468e1306623a3a047c08f22b7161c2c281e922b3082456f515783ee014404b91330bbe0b242d982c10c2e09440d8515581ae0b2412882c0810701ac04143b7876e184a8a9c16b021145460ad8af8a29f087487281b0a2971b9c30951458dd217f28a1c5870b0a07c289ec461228a116a89dc6e70ce544e62fe91378dd2177257cc06d02912b7e16982c295a7034c08b408fa2523aec0478ecb03ae3a5a2f4c5f30d821862260c10900b617b41dbc6e70b95070e37485e8811f0b4c160826303862bdc16982c1011e44a475d82a11cd62be413982710ac62bd447c8595218a43020e1c1c30582098c8948ebb15be0b045868ab1011e13045698e6b15f209cc134827107862c4c54489010aba430411583b70db244d637786d0838744a475d8adf059244a475d8ab1161a070c3c78067011e44dc765512980de44e256fd13d0592023c0338adf1df644d40f98ea91d960144894513585920b1c1288ea900a206440fe81b10c2616ac3188ecb226a087256fc06715be023c565913b058e09447548051032207f40d886170b66177c04b9135a26a3b2a89dc0a1015244ec8a1513da27a2b7e0478e6b15be3bec8a782c3015208242308ebb07ba2be68a580c101922be28a7cadf1df639ac027808f0592453c0f982091d963aec0339129a25245368688ef4a1bf01c486f4adf9cd6013c0478acb088e2b7c03484291d0601b40a6913901823aec8a582c9229a453e13582c6a29b01b40a4808f03e63b2c89980b102b638ea8a5c04f05820b0c12881f302223aa48a4c5f5032206c48a3c5bb0c352b7e21f8447087615342a18eef00e243a42018adf083e3a0c0a4814d00560da48a2c0a902fa0b0a8a1ce8308520d9477751418de21ae637586b8a27f186c04b85bb0bc544f613182c0a27308240e74b0fa1a23bea047c08f1d0605ac57e8e6a811f0234044806d029205640a7815b1ca238ec01d80770bae16bc31980910112023c16182c9043a3b2a09dc06d2275035e0c881b0811f024404780a10152082489e8ea91d963aec77d819108c211741ee813b058209440d886190b6e17cc5878e83029a030406b80d51cd6394408681251df12c3e0b582631cd504ee048808d01120b2489f821d1d0618c42d5861d02fa071409f813b1359130626082c105922c3c05080a903e608247548ecb1d7601440c880672272022410e86310b5618740e2913d1df6117489f8e83027e04ec0be89aca27f05f40a4513d82e605bc7358e832277035c0a65139859244de8948ef521a23bec5659133226b02d47135133843a44c604b912f8c6244b637385daa25302e410e86310b56176c04b837706f226e2587c4c1058d2b2e1c2838113733b9c8748eee8d97027416345c38b861b2a2ccc559222e1652260c4c109b22c2c260859909aa2c3a2ccc4c115ea2c4c15089b90a9a150c56585290d8a172435b86ed0b32165421d84470a6e2b9c27583fd0852045457cc7931d052b2e3c58acb1df20ccc19c83ad1dce3b7c57c84c32251130613184c09373153418083d48f2701b40a644c1854239ac77c854d0a86431c5868793159a1304584847f0ab615e436c85c90d5e12ac18483e507fe2ba23c9caf715621e4c77c854d082e102c4808ae907ae440c075814b137204f474150c78ab2431a895c54d0a860c8c192839907f944a6171858321a60c8c893c39908e92b4e5698afd84c64492569caed15fa449c8748eef06aa2b4a893ce6b1df215342a183ff1dce0f94570512585a60b02324c20d0585171e2e38648a1ff43fc3255123a21a445e88b86eca24315642cb50fba1f6192a88fc22b223b15ec88dc24522331b6c31dc6eb0c75170636e85c10cc60b2a345c68b222f172436c857aa22b159c18683eea227037412251118ab215ea887c5c90cbd442e1e5910aa21b15942cb510b81f20f5a884c5c90cbe0b32883c2cd04ba441632f86438dde190a881c3cb220303c41eb463d8c7a0b342e08662a1ff1bbc31c50fd8452091236ac10704b917ee36a85408b8b17142fd50fb8dde1b6287cc6ef0d1543de36f863ca1eb041c1f850f384360b42878c2fb002219ac37385a8a1df164c29490ed8dda1bbc36250eb8aca0abc12d50e980e20e4c1758368a1cf04c406980fca1cb184c3738630a1c71b042f950e18146029c01750df872a0da286ec39d0155436e1c784589f933fd47e483e51fe11a563738694a1b3026c0c344018ce61b9c34343fb8802151c1fd447388e6163a86bce1f0852389286ac3fd07f615bc869436380e20b941b150d3871a015c1a182e306454346237838f08b90d8e1c58362a19f157c20a857aa19b0a742c750cb8af2124c864c6db0d4f1bac35343b788f615021dac3b5076e02aa863c5790b2a431636c90c38dde1bb2860c55d081e15ea85fc55f0af542f61e683cf005d42ee10b852ca17308c4151828a997332e4203840b192d32e66498411197142de85b8bc108222f8285bc40708162f1285ac30d0681) (q (ReplayFast.packedGroup 6 0x38b60938eea9bd7014431885ab0c2646540d848bd83aa075c8948eb28a2701445438afd011e04340fd85850b06152c2a184bb0a2622f47488e8f1c2616bc1c384a71c5a14d47498527066a34d42dd84db09c606cc0db8deb1bfa065412c90ca9c5b384c74780510b6e0d8c7168e8d235d22f6047810d150e01440fd818d117a387c8f285e51dc202d40d985bb1cbf0cdc77548bd80e22b7c05483648b5f02d4058916f0b6e382a289c05103f6398c72a8e0f1cc2063405a8387094e06cc2dd8335066239941b18e5e894b2a1c57e808f021a07ec1698513094a395c73190e91cc2395425381d7238512960868afd150e0b4c28981bb00ce150c1608251011e161c2c2854b009e22f487484bb094a07a474281d723a22c12252c08f021a2a1c16982c104a22bf4289804f117a43a40dd806703f6064406b86150b5e187c0e381d703b238b47478e1322a20e1c05a9165094922f603381fb1d42064406b86150b5e187c8ed81c68a27456c8aa804f0582094404781fb0a96150c03890e909760b0c054820906d23a64758802b070e129c3c98ce3117a06dc8b386170b66177c35f80970436144a8adce5904120b0a8aad1591d652a1e1699155150e456c0c8808f09ce01441c18069021a07ec160825104e6035c30a86170b5e16cc30f86bf038e075c10a821919d633b467485130ab2135425090cb19b54556047915b09ce47a4543838300d204340fd84a502d645540eb81d91cda45447165155832201440e3861d0c3e16ac2d786310c2a455410e44a5832201440fd9157012e075c2ed85df0b5616cc31886172326035c252825104aa0b04164828104ee088c2808b931c0e090c8c5d1190af1456e047810d15fa01a41c18a8723d2456c8e291c72252462c02881fb15be0b4c04e80a9058209441388181029e47ac8a88e3103ba3a1a8f5c06922ce39c404b85dd0bbe16bc2d985fd0be2050c088842907ba118475c51c5a25247128e3d129238e47ac8b351c7a38e455a8f5d1290f2603547218af9029e01440fd82d322a20b047188251007601dc2ea85d70b5616bc3098633036e087c27d8501161947a6543808f15fa04348f491591cb147a603481fb0b0e16140dd84e70322383c72a81e9016a075c8e181c7161a140430f9183043d479e0eb8e2c961700d402d4a87811e043457e91591d32139c72b85870b0a0b4c160827104e609a470a81e91d0a075c5868b0b155623f45438559024608ac88dd11b0af1479675084a71dc1477637485d6a26344c410f51d1821a478c04791dd23a1478e05c80b11d4616dc71751d1811e04340fd91df043e18c42d591d0a3c316dc29a51df83ae3a128eec5270a023a8c2db91431c5e076458651db83ae3a428ecc25101ad475e7378e7b094e43a473c51d583ae39b28dec06b2379474e05a8e10a3a318740e3818f1d0917262e486ed0b2d473e86186a4a39b3b8c8dd8ef2a26b150489a86a4a3970bc41ea51c98a0213ec6ea51c7831a3a1a8e2c0b51c2d470e03380510322464c8e0c1c70c2a46fe374861ea2fb45f430b51bd817a02128ddc39906b946e627e8dcea36f01c41b251b58bb61b9c2ea51b3808e02128d8cc8309fa31f28d7c0330b76017c0d985cb001e16ac3398314a35b0e2c1b25173816a02c470545b7871616da2f2c383070e3b822dfc67b012e16fc2f245bb8c26186c2d585bb0b9619e48b951ab8bbe025a8d4c263058d469e8b781fb22e239c47588eb51c2e0e1c2938dcb18fe04fc8d2c0970bb6177c2d585b30b9619d48b9d17300bd468e30d869b0cf1468602880531d3d37de03381fb23420df42938df71b9631fc0e0821f0c6216ac2ed8613012e464c09f8e6ea3433a8c7719193070e186c2dd8679062a0c5c17083dd1dd20e54230519d836646660c581d2a32706440d9410d95fa04328c8c3e11d8d45a619e8ec6a27b075404245b780d60d92086d13d015a0224086808f1d3608140288e5b22b23aac0c88e1922a2465473981b1019218642db85f3021204840918e4505a6058c0c0513d821a01ac74d808f233a45647558adf014a02a489e9169233144f60c89191040a014409d8e73227a06cc24f84a71d8243a48c98ec3012e139c2ee85af0d060d7476484291baa0d7c28082d91ba2467e2708322a27b04ec7399191040a014430b861b0b6616ec2ef8679012e05bc76490d1227a3b128cec06500ce39cc75587930412466e01481d2a33346441028051012e177c2d98617232a465e02881b101ae062c755820903a546561289124a2d345448b45193827639cc0b78ec906bb0fdc230410da24a023c1ae8ec51d36450c8948eab032208140288251036218642db85f30c2e16cc2ef8e3300c646440868097015e38628c8c383070e463e76190e91d810436086813b1ce605bc8688ec886bb3a6c8a191291d560644102805104a206c430c85b70be6185c2d985df1c66018c059837d012e043409d8e7302de3b24031837d0c3616ec33c86150b5e1a0c89e839507323b0c76084e706de0b841ae513d86fa014423083dd07ee3b1c7608333094e0c5a086c2511d36014472d916902e61e4c57c8ec90182035489e8e4507ba04340928ec6a31b43a4772518b818203243c98e70a31339e48748e7aa30f016c0018108a2ef02e41be91768443088404b518580ee08742eb91838dd218ca8bdd17b012d) (ReplayFast.packedGroup 6 0x2b2a8bed17d036d46d65fb82a9173519662f086c10cb146661c083851cc643a473051819d7a095c72d45ffa30217fa89bc011012e44dc2d646258d3618928bbce8305123aea336c6d70cd919ee32e867aa27346d404b512d8bba025a887c289012e44e40a051099d560a2475e4e878dba0b426f3c04d015e01dc02e8deb0bb12e4e14481c49667019c0e248d38252049c71e47d185520b2a3e7c6f10c9b1bac32647878d82188a36ec44b0cc5192e34d85b88c3b025c896805c8bab4424325444b8dbe1b721a9c5e3012d072673a813b1cb905261158244810b02148ca81c908960d4c09d8e5d009e3af40a6814922a200a401580d5029e38d47238063016200ec03b85d70baa1ba437385dd0c6618743c381d3015207cc1058369043e3b64768852707063b4c04b90d102e63b5a3c3ce3500c63af475681f5038e064474e43538276161c2c291fb06a645440f841c9a32a39d43e781c905923a1c6f38c88839302148ca8e750f9e0d4c2c3858503d2465473a87cf0f0e09fc0e480a51ce602142a6820b1cde3a0c02888d30fa2304c12b8e53126b045c06983d68fa307e415a82b90b221f4474091771033434473e47cf839239cc8ca8e7503f202141288e6f00a209ac13487cf0376082c7418e7303f2234c40c8ced0572164474090d11cfa205c8bb48d39d0639cc2c185851912164474090d11cfa14d42938c84903315341548b9304560a4432586ef0c721fe612287f581ba0f5a3e7c0511ce245c40c891c101ad07260e48e6e8f0f3a1c6144353a21e2aaa0e4c08508960724164826b04fe0d4a225c5870b0a01bc03581ed0f0d0d4e0288e73232a39d40fc80850fea0d4c3e78c130fa22fc48cc86130dce18c410e80ad017202ac73e844b21a23a0c2c88e8086a71fd48ca8e75010a161c2c282b504ae2c3446783528feb465473a80850b0e161455587f51746095c1a9ce53022e00a40e981e8839339bc0288e73232a39d40fc80850b0e161440c8c8918ca2aac3fc87f718520abc5d191990c36185c13482710d361b5c59989350b7218840e48e7103a600b40c581f1017606040b18e3f06ce313407380e11cf60d4c0084819a32a47cc02a8e6f1ce639d404291d31d0e094402881f910320aa415388d32332186c309869b0dce178c318821f0a4a47e44688096a3f30dd4055851f017e3a0c1be8e7ca33301448cc481980a2206410e86350dae185c8ccc0d70362466473851f39cde39d42a785431ca6099412b8e871745443e58682b515313a1e74382a3056a33b2743cc1305522eda715c2cb221e192a6f3c2af174502160428e2b03aa47dc6f38eaa9c5707548fb91511d0d2d1688c8242837b075c74540859ce606f43fc81d5168a027473681d703ba39c471581d1003202128eac2230a4a14625a2c1bd0ff207540e791d51ce12c96292851a8c93158c2208596850f192408641bda32a0a1c75e8b25050e39d40ea91f71d5a06f45a2864b0dde18e40eb91f3182308ac1214b25850e30441288b2503aa47dc7568e8b03b6454471a51f780da47da608c251050e39d4592d1ef058d0a1e0ea8287164a094415a82a311a6233c6768c111ce207440148e6f04ae09fc08b8e529823234c0ea813b182247de0e880290f25304672c82571d312c965a2864b0dde1b6459282a918212c9614382a123f204ec59251f183160742608cc1104d609cc67691ed19d530466098bb7050230448f6c5590af12d168fb82a1050e0a44118822b164a04ec8fc82a923e22d141348bb6964b0754738806f03a2073c00c809d1cda39cc0ee80851c550a1e1438e6d03ae39ca143c287056a0a8c5928cec9bcf06ec8a88e871c66076c7444b259baa01b40a4817d085a379a143c13b050e0a848fc82a9164a09a413b8bb6964b04ec8fc91fb164a2edc140827f182224842ac91fd03ae076c8f651fd9caa090c32086690dca15ec0938e12a3f7153c2a18264a3f3153c2a18265182547de146828f046208ac0de91f3a3e6465470d51f3a3e639d4036813b1cba05348a880d51c6a391c057812323ea013402d85cb0dce184c06b8e9c82bf01b40af51f580da00cc01a8e351c8e057e06a815f029547ce8f782c323e309ac13b8b24a3df083408651eda2a238ca8f5c231056a0a328f4c20d0722479e297851e8ddb1bbc3769120a3c708ac14691d18c961bbc36c8578a38f39c42738e7aa1af435c708444b86ea0e5c1c8839d089644cc05c8ef31dd210a473e444b827e112c74051c5896e148a8d7c1f503ee3a622d9c385070216ca8cac10d041a2b7a8bcc5230992147a30cc0550c31088628d85230a4a0dd4110461984c6045a287d17900a2178430c80970a1e06e2743ce8723ce38c28b3ceb321d23ac28abc06f0412073c0e981d50316455a8b2c05101ae06dc2538eb0a2b745f406b51598dae185a8aace591c86385c746c12302113a1e0ee81d91d0d37ae36b85ce961701445854a8789ce3a822d9cea121d23a7a252c04f012e45fc088410d811e04340fd8afd150e12947508e5723c601c4874804f1d3e0e1c8ac8e9900ce0b4c160825115be02a41b4802b0f2639bc0b580c9012e177c2d985f1022222f61ee83ed08c23a9a2d5c0b9012d144e377864a894b01442528a8715fa023c08681fb0a2643a47318e911c3e063405a8037117a37ac10f84fb0366184c2d585cb00b6))) (q (q (ReplayFast.packedGroup 6 0xcd41ca839906ea019409c804d0a96150c25d8df709ce116c04b813f248e32242808c849bef013476191e51bed116e2ef86d70cea176c3738687066a0134170923d0626129c1ee8e9b08b6149c8ba524d84120e741c785830b0a14d419a81cb1db20e541cc83750152028c09c854b0a8612ec77581cf03aa469c09f9247191b129c6468e9aa48f46c463f51a7a29a0194026924d1d86149c898514d83f6081474d4eeb809a3aac74c84a7234d072e10481cb1db702d405b83569c5b0e3c1cc8ee286af434476241cb84120d940e5434f866e0cc476d41cba29a05b410481cb1c5a0d3c77091bb1cc63bac0938e6303fe4904750434fa29a072c144834f06ae3132716c37f06f2491a0e5d14d03fe05b41048065009a025c2ef86d70be2072c2128ee123760e64731846101920f74716810aa42b485423083dd009a494c064810b024e3be292ad1cd1cc948be026922ea4a73b9c8dd8e6a8b6f05b403285b6a42b0e641ce8ee6a3b70134003805ea2eb118c1d941cb83960c248a681ff00ca05b402684251d423bc68f29214839745340ff806502da013404b85dd0dd2187c14481cb1d423b0c0c891db0389072e8a681ff00ca05b402680970bbe1b5c33a85dd0dd2187c2fe85db0dce1a1c14481bb054208241ac81cb23f2494c230820f07ba0c4c18c8337093e14642978ef08397013419a917506260d541ee81cb08c206441ce8ea8a4a701348fc846107ba0c4c18c8337093e148c77c51f9871e0e7477a5175809a0cd418991f9075d4536104914d06cb01c41ca8364a29b08248a6917506fa0e0c923d0d11dd145d68a6820700ca05b402680970bbe1b5c2f882092496491c92884251dc246ec1cc91751cc549460268e9f23760e6472b846101920f7408581271d49043e02691811d8e396c093810e9d1f01bc2ef86d70c2e176c37386310b96081c0268ec124a207540e88029031606c4747825104ae47cc7308121022d4946103821f0a4e4344771524780de081c032816d009a025c2ef86d70c2e19d42ed86e70b960c249268ea123ca06cc0db818b001e0014128825703a60c6402d8e63014a0f74923524d80ca013404b924d249f176c37385cb009a3a1401b805f066e3a92926c2e100de013404b85df0dae19d4253831907ba118405481d3031644fa925c20700ca05b402680970bbe1b5c33a8eb31d32492c75891bb073245d472c524b809a0b842538319247a0f7475a838f08c145361048eb71dde492c1bb914ca4973aa4150920f02da019402680970bb61b9c2e58e971dce46ec1cc8e6b22eb1184064825707ba129274bce97066e3be274bc04d00be00dc74b4eb7873a05b48d69175245a46ec8d28e991d6e3964924c1272483095c260522da38a3b84758837723ce3b8a8e2c37f06f23acc8f38ee8a35b07e41018e9aa2eb0e740b68065009a025c2ef86d70cea185c8ba91ad1d62467410591d2a35b0e7423083dd02da01948dd91a51d3216dc72c51a5841647128cec04d1d3e3ac4037820b233945d61ce846107ba013457e82e106320c4c24f83370a46082c75b4afd9d66479c74845b78192095c2524209a45a107c92090e91dca08242db8edd1dae469457e9174a34b3bec7538201070e01940268191094e44fa76ec5b700ca05b41448edc8b6f02bc05b85b69dbb3bec1008edd21d23b941c380711d92469464691ad1de532362c185850742149c29a8c8d0a123212923c12102390826916841f1df649048748ee5070e019475c8ea7040a129c92482091dae05b49235249883e02d476452479dba43a48d28ee49dbb43a47728331066a3b741b18ef284130134037820922523a9c0e982c705860754102818b04a20b240d886130dce18c410e8ec8a48b01c491f82d906cd3b660478ed8a43f0134773921f1dbd490e02680d6a45b48b4920c41f084a3bb291ec377009a0b8491e523f809a48f619a8314a477035c30985bb246b1b9c24f8631246a146a8d9c1d523653a560268ea70406489474a4e33816a02bc71952398d0e0ec2919c06f03a6007c2c3858500de073c91980aaa46f0f740908118a46b14941115139a27201da919c0bd03e148c6037820b03a600b41cb8368a45f127c89f4e91809a3ba405b8e90a3cf0e4410591e6a45b01c41cb83649d230cd475082031d22489604b8037244948ae77d83ed1cd516de71c85b71de548a67358ed901920a240a352279cba398c1ac9220a44b176c37385cb00bd488e091810aa38f02148e38e82a443139c1af51c183fe470290fc0390662017a1acc1ff05120034007814706b2072a8d2c04d234948761f684a48bcb1794773837f1ddd486e2ed8096a43338bc0fc8eaca42f44bc04b5215832244fa8c4c381070a4622897d12f0445484e25b8ec0a4230e041c28ed121d23b3a907d20f040a081c74e520f9d52080c76c518da31a3bb2906cead1d6616442148dcea417129c8c9520989ce3192903c3fd065144fe89f81b28cb3196404b50e5836e4394111520589f20432901c6eb0da71b4c2a051b5a36a480615182af18d547fe5d78cd3056a30828f9c04d23e547f614482baa2bf457c03051fb867a3b528fcc3dd08c6116a8f9c03700b5474e24f85229c5f07fc0fa8ebc82bf00cc01a8e2f02be39028e0c2071d75130602691870d36186c0d8800b000a13028c3c04d0ba217d48c34acb8712) (ReplayFast.packedGroup 6 0x7cc75e40618612150c2a584bb241e0e842c185850a6a0cd42ed85df0dce1b5c2e586750c2e08241ee8461039607cc915805500c107ce293867280c30f740268ea92456017c0308005024206c4128811c83970c242a1854b09763af474d8ecb1d9201762c884a71b9d001e0488335027e13e400382a1041a147c29184c7098a348c8638d20800f0244003816d247e118422e83dd08c61002003c091066a019402681cb1c5e025c2ed85dd0bbe1b9c37486d70b9617f433a861708b60a2474e8afd01ae017c030849f04a2001c0908523062602941ee8107023a3972006c065009a38bc04b85df0dae19d42ee86e90bfa176c37385cb037604fc88487e7028e0304006800301920c4c02e92371cb5072e0f981cb235a07dc74e41cb83e6024419a8065009a025c74492310416474c0e54e8980ca013404b85df0dae185c2ee86e90bfa176c37386310b9604fc74c8ead15fa017c24f8003000a14640a381b10a4a0a8c11141f39d7a3aac918820b1d6e07cc7644e859da2139c6e8445b827e0194026924c86bf44247658c6518d613f463342259d920fb472d4091866a0c241d0813f0a96150c2c18585012214d425d835f044a05b476c86730a4e116c75e46739bb237442848dca88b7013474d8e91094e16ea112c091021a02441af82250376019402680970612150c2a584bb0742160c2c28535066a3a143398ea71d3a3aa41ca828908b647949234e8583760d7c09f86731d3a4984754467380ca013404b85dd0dd217f42ed86e70b9604fc09c8afd00be129c0018ed922ee051a1f5cebd24c23b2a1afd20f229a023a112c0a9014604e41d08335012208940e781d303aa00b41848065009a025c2ed86e70b960d9c1cf91a71d2d089618485430a9612ec2c185850a6a3bac75d409181520cd4026839d044a02440b7923f1d4e3b2416182c7059209441af923b1d710d7e05480a303a6073c0c581d5229d08961ce80a900ca01341f582c704a208947538ec903ee025c8ad8e94844b08940dd835f235e173e0fe8e9a86bf089405483eb058e094416182c9072e0cd4032804d012e177c36b86750c2e173c1af92431d410d7e032804d012e177c36b86750bba1ba434185db0dce1a1c19a813f05c248f41af8313093e0f7428d82210a4a07041d9846324a5173e054804d1d860b8418983ed2352396a112c0a907d60b0c164839701460cd4032804d1d16073c0ea8e951d1207dc7508e85006e017c2e585cf0dce1b5c3398635247a0894592c49f16493a260268ec31d120b8401b805f0b961b9c339919106253a5605480a3066a0b0c1648e8b039e075402680970bbe1b5c30b91331d2302a416382510146465c74d4e8b809a3aac74c81f7012e2bf491a85da87d70e7419a806507d63a5476b43eb872e02a419a8065009a46cc0f98e9d1d7a3a2c0fb922483e713e419a83a1027e019402691ad1d22025c17085db0bba072c0f986e70dd2127c1f583e10d0e1a0c28d835f0a4a11fc1d984ed08821adc69186ef09ba1b642bb8ddaa3670e5c04f80a901460cd4032804d1c5e025c2ed81cb0dce127c343851b0a4a0ecc1d892131da23af41b7836b226238d48d98ecc9c5b38b492d925d24be498c9309208a4c73b4c1c68ecea4c30a242c88c6aa4bf496c77a838d1dcd497675a838d1d61496e1c8839b1dc53b6e04b8edb0bb949661ce83911de5495e1ff8460a4133b9475c8efb21d20a249048eec9dbb04fc0328efb1d723b7477682e12441494e6358c5f08823152926c1470006017a91fc16d02de3b5a909c13f03e60a242208c6a8397177c36b86750bba1ba42fe923d247e072c768517da2fa025a902c3611dad476e1ba91b70bc945d6144915f86b2051421b835a9db71ba43414209809a0cd41044ed5a3b60d6a6fbc37b06ee463257ec04d012e176c37385cb00be001489f44558b221152104c30906260c5c16c82e11d4a479477741f3809a17742ef86e90dae17f433a8313039705b409f8065001a0b840a3828915f904fe1048edb027e481476a413f83e604fc1048df703963b6476a90d11d463b140fb90e49dab08240e5836103e7072c0f98ed906fa0434907813f041237dc23083dd039601940268ecf2376397476a80c902d6049c646c09722fe042a0f9c13f1bee32340f98523096e484c0fb8e9e991b072c6fb813f21ca3b3c64690e906ee3b42872c04d041a0b0c163851f0a460b241288525093e12dc90990e51d3d323609f8209039601940268ecf2376397476a816b024e0cfc8af413f827e072c1048c8d021a0d8272fc1f30a3e14bc75181f71d89323609f8df7039608248bc820d06c34344769413f866a0de41048df708ba118c23083dd0396019402684011db24534646813f012e116c1b04c8d8a860c242a584bb191a45d2200c33506f2013420081f3041a082c7568e9d032219e418982d905c23a9476846798ce619e4373869b0d0e186c1d981b30a4a127c28c440186f2147c2918525093e100218cc387061211841ee804d06320b641708ea523ca397c18b4ea580e20da218cc38708c20f74026831306320cdc2538ea4a2eb0e1c8d88401862e10041d94361870e0c242ef86d70cea0c4c18b82d906c247926fbc1cb04120e641ce8df7021a3b3a6fbc1cb04120e741c78df7021a3b4a6fbc209073a0e3c2c185850a6a072c76c924d0402)) (q (ReplayFast.packedGroup 6 0x164444d80bf01550a862c185851d6a14d477a8091093e4724339409180de025c2ed86e70c6245f489f8251031646d40e881d50439018603780610019002e00381bd00ca0134087920f012e177c36b86170bba1ba430f85fd0bb61b9c2e5800d027e0c24150809100160a2474e920b1db1002e2a1854b097604fc0328c6518d61fa40a3814518c6002c062814f0a120714728921f03aa07640248e3b017a0202048c543021e152c18484bb241e001c0de800d027e019402680911d3a3ab476c806f094e372489f8dcf031613f418cc1d103aa44c2048c007021e06f4032804d241e025c927813f000e043c15085430a960c2425d81bd00ca013490780970bbe1b5c30b85db0dce18c4006831906ba01bc919809d01221494898822303aa46d40e88251031606c2048c5430a960c2425d813f012204fc00382a10612019402680970bb61b9c2e5921f06920eea1aec3091d7645942538c63056a373a18cc13f000e043c15085430a960c2425d81bd00ca013490780970bba1ba4341800d014602a41c7838b063201860e98061039d0c6675d8edd094e4832150c5430a960c2425d85830b0a3a8c29a8ef50123129c0488dca8413013404b85df0dae185c2ed86e70c62035c91782af23a9043e003810f037b05b41b0923e821f043c0de8e2f001a04fc032804d012e177437485fd0c3e082474e8289028e002c8ef81c48413177c36b8617072201348c9849f03e714bc28c41bd9c5e00340038ea31da606440b6835d03ae3a4a087c00d000e043c1c891e71cbe3ab40b68e89065614bc28f809d0775043e00680071d463ad4769820300de082c0e981cf02da01860c581d506b90036006810d001a001c8f48ec4801b001c7628065009a3af40b6800d1d96081c04b85df0bc2178c36b86c10d3617c434c86c300c23b041c680571d7a3b2c103816d027e3a6c0878ec907d611542c88eab07ba11449198463013a033e06785250a2a0d1c24f8326819f0e341a383be80c33af40b68065009a00347658207012e177c36b8675000e04fc7658ec503960e3c18c400d800e3b141c88ebd02da04fc032804d235a025c2ee86e90bfa187c341800d1d82463c8d28eab2212457a006cebd02da001c76291e71d56003419b8ec6800f04fc2a78543000e0dd404a837906fa0ddc6fb89b921ca033c87491bb1da23a840308eb6819f0de41bb8df706ca3b82030c2651cc600ce14482571735001e030810d0542033c1d085830b0a018429a8007027e0824019816d02d606f491f403380c2483c06783a10b06161429a8007027e019402680331db23a741af852703e601bc24f9131227e07548f8403380c2483c032804d012e176c3738631019e0e842c185850a6a04fc01985271bb2319c1acc2a9044500ce1ac806f00c2483c032804d012e176c37385cb019e3aa4018805f067e3be2018c065009a025c2ee86e90bfa04fc0188003000a00cc0a1835d1c76053c0ea808686b301849078065009a025c2ef86d70be2177437486830c3e17f409f80070742160c2c28535019e082487482a106b21184928921524960fdc1ee85b7244d0d7e76c8ecf1d5a149c8748e848543033c1d085830b0a018429a8007027e08241cc923f027e001c03083a10b06161429a80cf041243a490780a90146019402682a11db23b442938dd12262139c0ea81cf1d590a8609f800700c20e842c185850a6a08241cc80a901460d640e981cf031607541ae8ea905423a9a1aec065009a025c2ef86d70c2e04fc899920103610d66032804d012e177437486830c3e17f42ed86e70b960e842c1858500c214d4003813f0272482415089b91d7645dc1ac845b18ce0ea41ad42a18a4e16446ec42098a96150c77384bb03e5033e1d085830b0a018429a8007027e01940268ebd1d823b2c1af816d21d2081c76180971d36177c36b85f10412043c7648591019e0a82087c46107ee0f7408742a182da01940268207012e178c34d86c30bc21b0434c85dd0dd21a0c2ed86e70b9604fc2c884510a2a0eb41d58ed4841301bc74d820702da04fc032804d01520e640e98ec90316164489f80cf9baa13ec6ec4061800e0184067820921ca46bc0fb91a51d3d082610682c704a20194026839d07363a7c77281f702de455c04b915b1d61033e760839b234a43942e78eaa80c3001c0308209019e05b40b5923f1d9e06f61ae8e5c819f001c030820900ca01340678ecf1d3a46940fb8ead032248bc28c8525037a44c2067c00700c213e409f8065009a07e404b85dd0dd217f4150828918ca31ac0a3800b01a2033c2008c6308fe158425592030d61100625b922f1d3d0a86032804d000e01840fc80970bbe1b5c30b820905423ac47448057096e0cac19d832305c63aba150c20b234a148c24f919c841304fc032804d014602a41ce839b247e3a7c7678203012e176c2ef86e70dae18c430b8209093e146c2929131044607548da81cf04a2035c75842099d3e01348c9919c80c313e409f8065009a3af4760816d21d20e6c8d28ec31d56442474d91ad03223194635922f012e13a463185dd0ac21ba425585fd0d62051c37580d1019e1b4a003c3a1027e152c2a185830b0a0c24003853500c2023c25d81f30ce63a6c2538091a3723722030c3a10b061614003853501220c2409f8065009a152c2a1920f0976018404b816d1db2) (ReplayFast.packedGroup 6 0x74c06a80c10276001c1ce80ad0722002c1ba804d235a051403380970bb61b9c2e58221012a3a84731813f1c9508860058ea31cca393409fc123161502561708375235a001c1ce80ad0722002c02680a90146022c0a6802903a604ec06080d5028a019c04b85df0dae19d42a7854304ca15341cd840315f2021419a835f027e0254189849f236a043c1b78225044207048a8817d24a638e2045c007073a02b41c8800b07360dd4054804d1ce639ec73e8e811cf207e4034808b066a025c24f85db0a361b9c2928687076611a473f44e98bda1b9c2f380e8898f01347358ebb1d5205c412b9149073d116e036814d01aa030409d8007010a0134034838309ce3a647218e590246095c08485f30d82178404b80af08ab454471843eb800e02b4036814d01aa030409d804d1d763bec1cf8067159617cc36085e107d6025a226c06d029a030409d8007015a39ac9158ea904ae12941f5c0af07d50e3e00391c686bb02a40518007010a0e3c8fc83951cfa3ba40a684e70052074c75a43598a86152c18484bb1d720d741ac444386ea001c042804d028a019c04b85df0dae17c41cf84e71d42398c2008e4a873f01347358e5108023aa20a2c3750152028c02681451d3239640348257012e45fc8aa435f866a02dc1ba80a90146013404581451cc6392c033803502461872067c0a90146053401481d301aa030409d8007010a153c2a18265073e0e5406781711cd6398c2738e58819f470405b8375000e0214026835f06ba019c04b85df0dae17c4067804d094e39ac728840184ae3a321afc3090a86152c25d80b706ea02a4051804d01163bbc75081451cc6392c0c8806706bd0e7e18480a3029a00ac1d08367073d0fae8a88e3a86bf095c091850f18190d7675d84a71d310d6675d8e991cb2164412b8c0c86af001c7418e6f094e0c242a1854b0976081c05b83a106ea0134056839f1d02164446480970bbe1b5c33a9244859f048c02d413f800e0e74056839706ea028c09f8e7b1dda3a8409d814d1cc6030412b921c83970c4c0ded13b0b9505160038e7b1d66466c0a6413f800e02141aa8094815b05c40ba8e6902763a0204ac069066a01340458097093e176c28d86e70a4a48e2045c04d00d216fc91e4007a32a001a030c2cf0cce19a436790ba801b1b3c334866705a1001e09f8007016a02dc0068ec506ae3af47658ec90b22072c760806121a63afc1a391691a45018600380b5001a02dc1ab813f1d8a072c760838d015a0d1c26483ba801b001c05b80b5027e01841c8800d1d7a0a243f38e9b0116043c5cd918104fe24bc08b80d31d8e04a4722408b80c20e4400380b7016a003475e8289027e02b474d808901160194026854f0a86094413280d704d604d41ac4061800e002e05b80b51d89001e003810d0016001c1ba820d22f1001e005800700c248449024061837a43441ae813f00c20a243f381bd00163a9c04a8b9b021e095c734827f125e045c0698ef70252393a04ac289027e3a9c049809500ca013412880d704d609c430d869b0c06051405f814f03010d760058375037a46dc0308289027e31ac005844318be113462a83810b661f9c05f835d1736043c12b817d02fe09dc8cc89f3125e2cbc08b80e501a6392a1aec13f01260254032804d0a9e150c128826501ae044c13583598c361a6c0c08603029e0512150c1d9154d06f6030800b000e04fc2a785431da60a2475181bd1dc643a4774838124aa473412b8265173506f6005800706fe0e1477483651de5043e8da91fe80c3002c0308acb021e2c3c1c3838321a24632087c00b000e3bd41c191db21d23ba2030c00b00623ab40309167069a0e0475b8eb880c30e148e283651d7100c61ba9231234a48b2006cec51d56082c919400b80160434005820d000e003401881f500c23a8c1c8851f0a4a0b0c1648065009a4344753816f242d0186006803103ea002c10682c704a20b0c164800700ca013406b861b0c261a6c37385e30c62025c111816f0a4a496428f403180160834006800723d20b1c12882c30592013475a806f2252074c75181d5031607dc8a7400b800e06f4006813f00ca0134087920f012e176c2ee85df0dce1ba436b85cb0c6217f43418617001600c40308ed31d9e3a7476c90e91da2464c910849f05ba434c7664061827e001c0dd8e2d241e0a2463291b700c2033e5438ea880c3001c0de8065027e0a240a3800301821f9c635804d01ae464c02d825106b2048408b92288063002c00381bd00ca0134087920f012e176c37385cb001a00c47698ecf24c63a747569233013a01848698ecd007247ec02f406180de127c89f8347031607440ea91310a4a0eea018c00b000e06f4032804d021e483c04b85e30d361b0c2f086c10d32177c36b85f1027e00c47548e9f1d3249447518057071a3a9c91984550b22114404e83dd08c6033a018c00b000e06f4032804d021e483c04b85db0dce18c4006813f05420d7403780610122029404e80a9093e00c41af83591baa13ec6ec913109c20754191802d03a10d66284850106b231921afc5e10d821a642ed86e70c62153c2a18e8f1dca16446ea845109f6118c11182c9236a099409a818880630034032804d012e176c37385cb1dce00c4869805f1dbe0cf477c435d8016043c003813f041e3aec8b38eb11c5a0d3402b924b2412)))) (q (q (q (ReplayFast.packedGroup 6 0x25a049c3770b5502368d6816d00ca001c70a8e211c2e386402880b906ee0a240c880970bba1ba430f81c503ae384a042c0071c2a383c71390d71c4a095c042405d8a86152c25d80071c2a389c70e90d700ba3892045c5430a9a495a044c9d1055e27aa042c59117ed00ce2a7854304ca001c70a8e0f1c36435c01940798d06187c2fe8429000e45d470d400b8d8217aa003c00723de2b7c003c007001639d4036814d005601e41b38ed080f3002c74e8069000e002c0e48e7500da053406a8e4702462be40a780a323ea2c2c2e686e90bae02140b98ed706c2454471a836f00f102160058ebd000e072473a806d029a0354723812301462c2c2e586e70bda176c0fb80690182013404b810b06ea0e041ee84611dad002e00590e9000e01340428089012602b41ca84611d4a04fc1ee82d905ca04ec73b8e79069e00e40e5805e810b46b400590e900e20d340038085231e39e474f80b50276053406a8144810b002c8d6808521d201c42a785430a9a022c09d814d04ca00ac1b480cf07160e547328ea31dea3bcc20182570b220fb45f4408ba35a02141a68007009a3a0c7398e6f23ae0e1c05a808b1d4a0b9473b833115fa16ec00481b28117001c1c5839506ae39f2042d0e9000e01341cb92311d4a00ac17287931cee39cc73c8e6f22e239c401c8331016a017c2e586e70bb6184c04b919306f2127c0f98e7c8017022c00580070b061614907808d00da04ec57c814d01aa02140b880ad1cb639ac7308e6307321174868915102f214d47328e291cce149c1b788d312d90216005808b241e0234036814d01aa028c09d83130016483c045808d012a02141c0838306ee2c3c77a4085a3ee01a4036814d01aa0304051813b009a025c2ed85df0dce1b5c2e585f1073e035c042815f1cae0b3c720408580d2013404b85df0dae185c2ed86e70c6207540038085043e13ec89f81b7031a095c72a40d7809a396c72284011d350256036814d01aa030409d845b098d02360038e83071e39cc73d8e791cde01a41c1808d02e202b48dd8e52811b02d40378007010a013404b85db0bbe178437386d70d82172c30b8699011a394c12b917d036213ec0c58318811b02d400391bb1d02164404680d31c7e2c2c0948e7e811b001c04691f31cd9023600391bb1d02015c0268121022e046412883dd0362114c73f80050826017a045c3090016001c907808b02760234056813f019e0d72046c00b241e022c036814d01aa030401485430276028c184854d011a495c005920f011601b409d80a3029a00a406080d5011a0c242f2804d0446025c2ef86d70be2035c005920f011604ec111806d029a03042a7854304ca028c18485e5012a08248fb81d50441088e2a685430612100c2a584bb00d23bbc7318eed23ca0fb443842218612150c2a584bb009a11348999131094e46c4151917c84133b0c8c08e5b044a01a42524095811601b409d80a3029a00a406080d5011a0c242f2804d012a0d641f580671de1023605481d30885022e18485430a9612ec2f280070b0616147418e731cf639bc253808b015a434429a8e7d248e149c15c8dfe8117129c03480071ce602d4026913f031a39b2005c08b0016001c104806d02762be40a680a3029e03541d8820b044202340b88175015a396c71e8e59006a45448688e671c52495446981d9067e379a110c00b01160824036813b0146053406a83b1041603048d6804d044611841ee835f1d32395c7208ea100ce048c08585ed0be61b9c36085cb0bc2088404b435f8016022c104806d0276028c0a6801d01aa00ac8d6835f0a32467c0a2435f8016088c23083dd01160824036813b0146053406a83b1041603048d6804d093e0d7c8c980670322186c917869b0ba217d41108e6304ae0442110c37721a20882111c00b01160824036813b0146053406a83b1041646b402682231d32057c72b8e411d4e019c09185b322c1088e005808b041201b409d80a3029a007406a83b1041600ac8d6835f028a0fdc1d9822287ef150c2a6920687670644033804d093e48bc8c983810c3639a4727869b04ae048c8c343b1a35a148c25b8e9f027e051673081451c910d7e72181451cb108268d680071ce639ec73c8e6f016a082423083f71ca639fc0b892488413001c73c91a51ce2064404280691ce602d402680ad1d02462491782090a32149489881c1083a31aa045c00b0612022c09d813f014601b40a680d5235a45e4105809506273a84111ce631c96051612b8123098104fe00385430a9a495c05640a3a2a238ca04ac2e106fe01a48d6806d029a0354060813b009a025c2ed85dd0bbe1b9c37486d70b9616b42f88617012a028c06bce571c8222f491140a380da053406a80c1027601340c88011006a38f412b80d6812b01b40a680d50276390c72c813f1d31022e00580071cf60b841bf80071ce607e405a8e6f22f2082c7388191011639fc22e846308c20f74003804d066e0c4c33c88188117001c7379179041639c40c8837f00d207e405a8085009a02b404b913f0bb6177c24f86e70dae146431886870c2e1494297821f044606c473e81c1055e0cd41d8835518d5002e003804d014602a41ba8391073a0e6c00580ad011604ec0a6802901aa074c0a280951dc239847248069006a048c8b041459c5e486475540958152028c045814d0052) (ReplayFast.packedGroup 6 0x40e236bc06b00de079a258c4b10aa91b4e2e185288da30d6432846cd88f6124a361c023023e051432546c18abe1b0235ec6bd04b91b0612e857b0d7b171c3724199860217aa0cbc1970332155235bc06703ea0d4a35ad1bd053a020a359c051031a08222f2c2e30bc91ac6101817523551abe0c681a4861f15842ca41b9819205ac027912d235612941109159061e06e2355c6ed0db11aa686485788d27015434946a18c2213b234fc52b0d3b170c370469b8c3a42fa34cc3cb07fd1a4e02b83fa8d230cfc19d901c8d1b0b8c1ea4041808203a2344c04f191917fe061815102d605042ff810a821f07d410e810f16650e4e0fa818f03ae071a175c39305d51a0e87b86628d030ad4891467fa186164a33ec479092519e619386a48ceb13f42ca42eb85d6072a339c49107621aea2cdc59b0b1d19c61cf86c68cd30da4121442b888e10aa32ec65d10a50a3e154828e8ccf018c03381de8cbb10bc442465b87960f6232cc30107b5195e2d0858e8cab08a4157825c8c970f2c1eb43298652189a323c64f21ee0522277c4fd09dd19062b8811307f918c636d857a8c5f168c2c7462d85e21242314c0f707b1188e2438485005d187e034806709dd187636e82cc8c3703e412741df842e077a30bc22b0521184e03480670c15184622586ba8c1b112c2bd460b88f613c2302c06b017602aa300c047010506f618a81bd00bd17f62fd907d067a41da2fdc331066e41e22f9c133022d17c60b88257021117b605483ba85df0bbc176855483ff019c0ff910e8bd70f2c1ea45e182c617822f4c3e30215179e0c691f3076e06c22f2c3450395178e23781888bc304c40c045df81a6047a2eec20d21b9176e1cc81b68baf08ac14545cf82a203a22dfc38d036d16f6121863b0cc20b2a2ddc5e9037116e62db80bb077516de29985310b1d16d601683068b67042c8b185e68b63002c11245ad85c6035215fc251057d16ae0a780e88b530b6431c41eb81a6045a0f3c1eb0b1a079a2c1c0bb22d9150617183068a3f0e0416642e785d20b9c2aa450f841a0b12263c1f708b702c401e81dd08b512de8d1831481af05d406b445b80c64612226c051227d11262af91e2888b014c2dd444380ce2e4a21cc057225510060fe91c280bf013402f405b809a016a0a0c065028106c602881b080f7018c03d41c780ce071a0a1c06502850c56029831480ef018c03b431780a60c5a0dac051036906e602881b88217013c0854109809e04221adc06906b50fde36f85fa87d71b7c35943c98dbe1a321d9c6df0c8d0ec636f86a8873f1bac31442238dae088a1cdc6d70c190e46373921a84131b9c104438f8dce1a021c0c6690ccd0dbe334865486d319a432043678cd218ba1b0c6a10d3d0d7e350869086bb1a8433f43598d9a1af21abc6cd0d690d3e366867c869b1b3435542d98dde0b62194c6ef0d6d0c9e37786ae864b197434e43238cba19c2190c69b0d850c6634d8610857b1b0415e43138d821a62110c6e904410c26374860a85b31b442a042cf8d2610e215ec689079100462de8010854316e400842258b6a0042111c5b1002108862d68010841316a400841f38192013c8a9408780d6021a0e9c07106cd074603781d2839b01bc0e641cf80de07420e5c0570645045e02a8116823b015408e411f80aa047a040c06b0101046e02a811a8233015408c414b80da052a0e4c0570649071602b8326836f015c19041b3800e38920c5c0071c45057e0038e1c829b001c70a4147800e383a0a2c05502622b4a09fc1e10c7e04ee366862c826b02d45854111852a07a2087d1830c3d035e06b84a5022211242fa80a30579035e22384450cb20af206ac0570651033e0ee81a481831e1c30040bf817e0eea051c69b0cb5025e2208adc811b14046e440318062001c0468e1e8127018c05881dd007a01da048c0110c96186a046c0071c3601a457c8159029e454409d80071c32383c8b98e0b1c1a07e402781710076023403b85d70dd2177404980971c420e048688e24811b001c0ea81d923ee385a042c31b07fd00c6018805d800e3842018c0310067001c70d4031800e387c0038e1500ca05b48d68031006643442c185850a6a02341c180ad00ba01441c190d1000e153c2a1916f1c42025c29385df0dae19d404282651c1e095c5d282a9182d021600390d11c4201441c191bb1c3a0b8425383150666388a02ec0071c2a45bc7108051012e149c8974033800e387c02e8031000e023405680851c4a0e0c8d6816d0a9e150c2148591021e099409a8065000e00cc05d81810312053c0b184631c1a1144062869d028619743024033912a00cc8b9809d012e06242f084630d821a642284085806202340038e1721ae4984712405d806201741358085026a015c2a68934811b001c713407980a206ca019c06f0b0e16140f881ce806316142c3803300de082c0e781d303e202ec00f81bb235a05b4032803101560e441ce839b234202b4105806f039e07540038e1521ae45bc0488b25226100ce0038e1f011a434405180ad019e02fc86891ad02da01940038e150066435c712805103220e0403c81350dd2185432b80c123b2043a060c05500d60a240b68065059247f41288117002e03040a386010d82188c89e81c4819f0a242c3858503da001c86b82a11c1502b60038e188147001c70b40958bc2)) (q (ReplayFast.packedGroup 6 0x22a21aec35d00ae3c5456f8dc99fda0cfc7f74adf80ae0d747f8846f06a60d741d0832b014e026c42188a5077e132444f8adf0816192c4354adf908622942ad85770dc21b641a790f906820bc41ec83c1079644544354635866e0cd47f9435d86ba0cdc3258ff50aaf029c23045458b6e0eea1aec64b06b906560ca819305b1128e16c86d8874f3c641998f1686bb3c6c02a8f0d06a63c6419983e51e2e11bc43543538656029c04d8463074e155c1a983b91e2d0d4e231855710860e9c706832b0fca3dd2080c5510a8a0ffa066c35d0dc5032e0fb804b225a0d4c3d78221228e12a425180cb019a06c416c81010db215dc3934557874e2b7c19b8dc90aad143e03c82510a1d155e56f83370c6a0e9c1958843014e026c2ab83bf20d2415401b818d210202d40fb87710e4e016c2f3827f04e2172c287914b00f11dc683481f7013604840c18189029e058c164845b1f69155e56f8331074e210c26488c3061a384443a84d5116611e443888db0aae164c3b886f09c230cdc19580a70136129c707c3b920d12b7e31a884315be383620884130e4e03c421a875a95bf18d41d3832b15be029c04d8057214a0efc09b87e70b6d37262be86e306c211aa429c56f10e118be3f3862f03111dd631d82488c6b0e9c19580a70136015c31a83b91fd918d61d3832b0042004c19887e51fd20c1c7eb809b091e3f4401b818d0eea07540d4839b061218d42e68fe1016a07dc10e805b0592214a3bac09b002645b47c2877503ba3f823bac4330ee92bf619587e4874f372419d833f15fa0e9c1d6832b00ae426c010801310ae382e26a83069bff048c8114df78efa15f26f3c5590b2537264218dc90822104c20288750e4e04dc3254dc995fa015c7b64c8d85a60622631c021002613cc1834b939db60d6a592c2a922412c3e1628f5e961700743c94afd86661fa449a4adf814e11740d94ad38c76090a565c479092101b6036857c950f126c18347d58faa1f120dec63d0291003e0078005037927ae26f88729373129c79a47d5875a1f52080c105020244da4b6c4f70b1d24d602b8f7b066a42aa0d7d1f30b9606bc1c845bd845216f2469c56d10e1232602b8333067e3d1a45ec6690cf9229e02b8f7d094e3db2287c05700aa40b48528257094e424c28790b2914301544508f2302523ef2450c127024a3c3a442c885114221ac209882891431024206882c910b1c6c38884050e2921c602b80550d311f1e02b80551ef63ccc1f28f6e8f7f09bc3df82d30f8d210e140884290a704840c4484381360a0c0c447ed8ac21fb23ffc05500ae0fec053809b077e42c481790a7066e0f9441447ed8a0243ba3f4c0a708b91f9e04d8189052e060a3f2c0a701360ee23e9c5b7077d1f1e02a8f3304ae3d823e1c2af221a1ef616587b787021bda3d7c1f708991116222807882db05ac0b691068f4b441416647979482101c52b4685831a081610280788cdb006c0108027005a42f41ec437786ee0dac1ad82fb0cda1a123cad0e103951e1e1728ea48263013c0b98352823304c408c4783829e04f457c8f388f0318742be43b588ea1a4c1da477d8db61dc635384908ed7156c2bb4767879615c42aa476387ae0f6c1e683068e971b7c122473b88f61242399c57107f91cbe17b84908e47023c106851a8e3315c41fc467388f619cc275470b846e03bc127470789f611fc2754703855e0b32043c047010d1b261d886c88cd319a435642478c76091a377c06b00de13dc0f746d7a1f20fc228ac3a90a5101d6861859480db1b6c31d8148802b1b0c03a85150dae1dac3c0801502fa10b43c140158f0209dc3b3827f0e0601b4397801501ca04f47dd81070c961df2376c4370862210a373c3c123951b7e1a6863e8a2b01d436b8770884b08a40728244802b008c00a827f04ee03f2144c06b00da05a203ac2810dce1b0c03a82890f6d02162b780848513157c0388023002a01bc13f82770e161e5c114828901fa1cec07282450c7243e43f4864b0fca103c08383c307e23efc7e2842910a50a263cb82290e1601ac036829702fa1fb486786db0c761bb4122407585021b9c361807502fa0a243e3842d0f850a2613f827705a605f4144806b00de109428a86df03ba3e2c12b8fa68dbf403c12b905a8a2b01ac037906f03ba3eaa190c3830a2a0c841a9442584fe09dc169817d051201bc377428980d6070436f82890fce109236fc1c10f0e10963e987af0e4622846089119219d01d613b827f0d860b4c21280750e0e1e1c36f47078046005407e806b027a0a2438c8f8303b23f7203ac2d30046005407e806b00de1ccc3ca870701ca3e0403a87bc8e67008c00a80fd00d601bc0368733027a1ffc38c8f8103ba3f3a38cc71901ca1e92399cff9207e095c81d442580d601bc03687370e6608c4212874b05223e6481e864f03ba43dc608474b83821d52212c07100de1d8c3a582b50eaa0704212907090a701ac0368f7f03b23f3240cc2b5218d1ffe035806f1f5205447ed47e783b6075c7d7478d8db618ec608478780d601b40ed81d71f351d7e0508071058e00c2377d04d1ffa095c82546ed81ba05a2375c56b0da91b9e3ff86e70dd61d7c09e88928dd705f4453842d11251ba623d81c106aa13c2373c6d70f1a01ac037806d0dbe23340e08f9903ba40f236fc06b00de01b47ca903703b2) (ReplayFast.packedGroup 6 0x1da1f7c0810116015c26083ee8a5f085c16844c18656029c04d867f15fa015c0af835d00ae057c19580a500aa17f4260902320ca048c06181350b96458c2f8908d0fca11cc2999047057e07ca260c0570656029c04d805502520cf480d905f018604d42e591630772015c02a901b02be11cc2378533213a41140b785e887df0fbc19f833d21310fbe84d833b2149078e2ae868b07dd020602b808b0102078c7b6444380ce064411041e380ae01547958125003a078c78284431e6e056c0a5444380ae0154795812503c63c1404d80130106015c02a8f2b024a030c0b5810b0bde070c0a780e9007e3d020f1c05700aa3cac0618b0b1e6e05ac2d985ce8103022c02b80551e560cac260852f1ed63db409283e306723dbc7b284710a6216dc7ad808116163cda040c05700aa3cac0618f470be217bc0e18689237e080c04d80130b9e3c1404081e31e8207547a8818d0885173e01d85ce8d13015c02a8f2b0186053c0b380e900763c122dbc2d5014a0b0a299c01d02ba052a298c05702be0374009858f09361d8a297c4c100ae0154795846f1ede0f8c7b644c78aa20f62260c0571eda11b6202840b08d3210c45243538d3a14a203dc1dd00f50d0614e8180861706340d842c582b6020a12cc1c12171095628084aa83671404157830e819b03341a04131885221a2065c55d0af5022e045843b0d2601540d98353019609641c282551eaa3dd47988f49017207dc1f686fd02623d0c8a3818d0362094412b8f5f06160b1423a430b813604dc646425584b210ec349832b07c2095409b888484ab1a4c12a425980ae10ec34980551ed63db4795846907c621ac12ac4750b0204dc43a84170e29032e21d869300ae01540658255067e408409383e3026e1c5212ac057119210ec02a90a520fa408c05b837b03ee05cc7068037098e026c02b804b08ea169409b8181029e058c7d9806303ba44e2065c43b0d2601541c28337066a41a4816908102e60fb405a800320aa1bf40908059031a1dc43d784750616160406541b38656029c04d80550366001c12a833704b211b47e34259811609541f6832b0366001c57e8331066e096421d8693013613047f18feb0006386c090835d03023f4c239829d02ce1de40ee8f8689830cac00380a7013611b212cc0a7013611b47ec42558366001c19580a70136015c12a846d1fa909560d980070656029c04d805700aa09542368fc284ab06cc003832b014e026c02b82551fbe17f47078e1b0b1e14cc1dd42558366001c19580a70136015c12a812708da3fba12ac1f7036602d4045817315fa10ec34984c12482094412c82550a5e0f8c38a828304f621d488d87a28a5f001c19580571fde423470782c50b1e14c470a42c5814a16941624003870a012c0b983ed0dfa02d40fb83910d12172c001805a836706cc70780a70042386429785b71d4a1ca608680308367022c21d86930656029c04d805700aa3c547868f1907da0cbc78983bb1e1e015c78a8021002614bc1838f1d097a06ca31ac32b014e026c1df886b0a4a10444f58874874f029c04d835d077e0b542db435d8b4a0b542c7435380ae0d4c31a8dc886a7015c1d38f148367129c437408b86ba0d4c04587291c1e06ca709c1a9091e0c1a36fc19f0492151636f8496836706cc70980070656029c04d85449c270cdc1988335000e0cac01080131c22427a394c35d06a6022c0d980070656015c01080130e52387419e833f1c26426270ec057000e0cac0108013214a0cec709909a9c17382c1dd4e1b814e026c63183ba8e53022c1a9835d08de1ca270ac09b1c29386604d832b1c2b029c1dd487191aa085c40f4729800e0cac053809b00ae42ac19f90a708db383c2a241b380ae06cc394887108da41fa438c05720f60cfc83e4729866a0cdc841846d210106ce2d0832b014e026c0d98335066e11c41dd90b08367015c0d9906708da23220d9c87103ee385405a805720a6049c19f81b302e249020d9c59d0b4a029402b81b3058a1ca470b82710e4d1ca6138872890e307dc70a80b50b4a029402b8871024e0cfc2f3825104ae0b140d94e1580ae01548119025067e11b4810487188e242aa0d9d08b08da423a045c35306ba0cac02b81b3011621c470c8f6d1ed60ce470a8f649c3306cc045832b0042004c70c8f75065a3da42388e129c3306cc045832b06660cbc7b38e1588e2385270bc6ab23d9385601080131c27383c708ca870b1d383e09b801d002609340b280fc90e30d741a9846f036518ce184863290a7026c05383bb0042004c705484789ea163a045c0a700ae015404547ff8abe1efe8c590fc8367015c7b78f7b06663ddc3e386931e9606cc19580a7013604dc38a841710ea1efc0c081650a8919fe29883ba86a7211c1a9832b014e21c419a83370cfe227c429845f09921ffa33fc32b014e026c33f8e0e90e3211c1a980a710e23dec7a4867f113e214c22f467f9086229425484a70aee1b6433f88a8908f211c053805710e242ac1ea83cb08b1211e1a98843108e2292263c09b00ae04dc0c18189029e058c16484c71f6521c61a98843114a0d7420b840b0e3621ac07a88710f5222a42b891ed0f8a2b7e36d863b21f9211e195802100260c1c56f88469193015c83288c920c53836829833f20a12b7e26a84c31146227c1d4855b0af21b842e185290a02))) (q (q (ReplayFast.packedGroup 6 0x16de0a4911923d9087e2ad821f0e0d16ce2a3846d88da1bca2d4c2290b5243f22d5c63d21f916662ac82bf0d75151e2b085010b25092687b82488a6713f42848d348a371dd436d45198a121662287c61721fe3042277c6ab0af513a618684aa8387070c69c44c189fa1662252c3690489122e56f90be88e70d6437a859488db112c8f6446b8a020c3a234c0010f35114e30884ee888b0ad48f584438f9e1652215c5650d0109562b0825486ef0b741bb43ef80a21ac203dc03d00f50efe0288442877300dc35743a7878610aa1cec2af22190c9603280691cf643a473c80671ce239bc9188e830a96150c192439b85321bba1bfc42d08662102158c4f30a4a0ac4426436186821fc21aec0a91d49003e253800e8683019403386168653162423a420b873a082c0554325894e12ec32e42d5833e078215fc44b0af10ac6158806300ce1ddc0cf885503c20ca430942b189ea2162136c3b10925099638c8144843f18442bd42058a5a1a742be400f801e11120ffc5670aba158c70041cd838634dc27d8d3a8387140427e8d328373063410181b082cf122c01740818ab202020afc2e30b7d036e06d879282bb02ec2f04151853a051e2d08846826b034c13085f282631464054851a81af0c2430a40b38ab611e43be8578811711e402dc4a30af1012e25382048003029c04d80550656022c02d800101660cdc19a902d07720154000805b011602cc19b8335205a012c237903280970cac059833700aa0cd48168331203a386c0a3843b06ba1a4c804901102be3e440578363205200d404d8473200607740258181029e0a740ae80770ef23fec266830d0852220a025c05501660cdc8048331203a0cac0a38335205a40440fb815f1f2202bc1b1902906fe01a40258121026a172c1c8816f16163fea059c055028e0374195809b1e620ccc1978f2f1e520d8c70d815f1e5a3bf479280b308de1a4c1d38f3307c2035c43a859d0b1e3c840ee877905060d0206bc0551e62007420b871510d210a40bc814b1e3d02ce325846d0c69020688b8592803f185403c4007a28e01e2001cb330c4a1ada000c05b00020cd419b8003011642048348123018602d409a81f70b96458c8a585f120aa424c2f3818d05a6143a001c01f0656016c000808b0246001c061846f0d26000c1b1815f01021c541f681308007007c237869301160004091805b06620cdc83090a1000617ea040c08b003e05fc237869308c60cac02d8001066e048c00380c300960d8c0af813102e60e141f6808101661bf440485f7064a15f422784530dca0e0416682d1055e0ac415480b501ad04c602d808b006a0cdc8358fb7215e420c03182e1026a172c359905681670fb4059401f81160004091805b003e04c421d83ed0d2602cc38a413180b6007c2348001066e022c09183350186210c393846b0d460e04098815120d209fc40f9081026a172c8b185f1059905461958007014e026c3e9413185aa207c16687fd054609c43ec401f8656029c04d83b9003e015402b87e907f5007e02d8001066a0cdc053801f07da1164858401f81160004091805b066a00d419b80c310d615f4371836108d6020421a84e88003016c04580dd00020f9400f864b10d6104419580b31109007e02d80010666007c045812507ca0374325809b003a004c38a886902f21d140a587831e7217fc0418f06803f022c000812500b60f9406e801f026211bc0bc86930e8a10c443441318c9621ac20880b3850621d200fc05700aa1c541fd846f0e36210c20887268003007c02d808b01663dd41bc8167026205440dc80c3009604248bd85ef00c600040e184c11e1106e60598f75011603740538173126a192c230413180b602cc7ba808b0186007c1bc81311e9202941288257161d059e7a481f71ea9054605c8f5482633d2402582d31eaa3d7c0fb80b904ae05c48bd86f904da1bea059c32b014e026c045805b003e0ee404d801d002611bc3498f7b07da1c540bc874502963cec0a880831e11007e04580dd003e0f6a01dc0dd07b5007e04581211e92062c02d80dd0656026c0988f75003e06243f382d705a63d7c12b858f0656015463183d70faa151c2a98264803f0cac0c580210026007c16b82d51c21007e195805b011604840988f75013600840098181003e2a1c02d8f7506f23d240c5808b0186163c2c084710b423d543498f7b03ee02e40b983ed10e61bf443a88770a4e129412b90c6803f053c1bc8f4901860294025801f02ce057414e8f091e760734031803b016605ac7a981fd032207fc0dc82bf1ebd04c60c5809b06c6386c7b9821f08de11cc3498f7b06ba0fb40c0815d02623cea10fce1b014e026c31783be82bf386c053809b00260ee41dd86b50cad02060b983ed0215016e040832b014e026c02b802100260fbc02d907d067e382c83d405b86560fbc0458081006a015c0af805b0246030c10f839b119204d42e681c3098114c620f81428983026c00985ab0105087e02d8123006a0cac02b8853119204d42e683091c1a087c7d8833f1f65087e0c6802100260774709405b816a00d402b815f06560154811833f0252408402d85d10c6e0e6c7c7805500ae401c0fb80a701360eec292821f03ba40021cdc0a70136004c35a85b880ef07740c681f708b601dc16485d90736456435781b1047e0944142407783ba) (ReplayFast.packedGroup 6 0x1c7420884150e251c7638e8417105d226e217889290cb2194217889a92230aa448841138ae2044c1ff4289851203c46b44e6f9d0a33ca0ffc1ff1cdd3a460eb82ca9d1f3a3c62f842f188d3a3e216843318893a2e0eb85d680e301c47454a8b855e0aa45454e8da32a00c2745c2e5005d3a260e9848505ca1272743c0c30215148e7528030884f1934901842705190bae17590df07f10836106852283970e640e54237846e2c4a32ac5650ca93a1664782a3183139d615482cc872f0e5c8db46bd8ab21af48884ba79cea3f9a44bcba7112d3a0e1548b949d030a8c644497585c608d24a8c95112e908de70381c1191d08d611a8237005d39fe11c823b005d225e61682b5177521de385824f046a00ba21ec8a9112e10f443b4e7d8ae20f4411d85549cf70f0c22391149cf342f401780ed07ad2e6615482af173139d673a90169cef0ea485a4939854624e273ac1231ebd2e9e15782a9174d39ce1d986f29ce30aa42354e6f8ab63692236c46d1bcd36be6d7840b1a7939b6651840b198939ae37886a70e7523d647a8ac1082e23da47ac40b081e23d22a2c545048539a62178d029ccf045c1ff4e65976e251c0838cbe9cc72afc2178ac29cc333fc2178d1c9cbf2d3c2178b4a9cbb11ec3974e5b9afe39662178dd89caf15642af8c169193067c4644b7d96fe10bc5b34b6596ca10bc5be4e55970610bc5b5496f931610bc4b74e5385c60722728c47b09d520ae217882a9c93111c7244e4f8abe1aa2726c2af0595392e27e869f222139261e190f49c8f0bc405944e989f613a2722c21716bd390e3db85949c6b10cc5b04669885a38d2201c36508051226334849282cf15bc2aa848902cd2e1e0598b8689df156427741f983f202e489945f38c9217cc37946d78dae1b62720c2f107b504fe114813e9c7f0e7c3304e3d885e35b2001c1f5000518c62af86308d8b15dc86486cc8d0315942b58d9680eb01d43624313855e13f43404095812a0c4c2274e3b885e350a3dec2170f7938e65f582af1b790fde114856b07ed38960cf8e249c6b10cc5674097887e025a09fc19f027d11ce239824988f613b20f0c19f04920782006c00d0a59018610b80609c671b242964e2f8d060912716c63b0bf138a62198cfa9c4f0b9c1834e25845222f2706c55d1c19388e2e186649c43036408d4afd89fa2c3a29acafd0a69160e2c18047808e05a270fc4fd0b7d38762b08d0c9c37085c2954327864e1b1270cc4fd0aca164a599c18f0446188459945838b0605a270ac4fd0a51170610b85c08d431a842bc413f827e090a251c55b08fe128c3b54e13a1d20fe2708c2290abe096a707c14521a9383623f84fb0d55382e00087109bc315642af855b1819121e243849c8f0f0004413843310590e561ca87869b93101c5a64dbb88fe13ec2764b1d8abe157458e4db781f20f6a484c909121a103c5b74909882a101c48447e79b6e1f9a6dcc4fd010136de219842d16b9254620a8407082225426b4c099031125d64ba840f082e34224bac955081625d26b3c487033534e62af855d1759100e8748117080521c6438878a9a6b10cc2168bd09a67085c1654ca9885e36e24b2c983085e2592646c4fd1bcd0d4e1a9911098c710cc6a04ad1878214fc5684b7789e6166a5afc7bd0b291b4e37083a90da52d162238de6961f1a7c8f64b0b8a0214a257ed1ed0db2430c20e86b095bf075c2954ad3888e164a568d11307b12a1e0788658943f2bac2178ad093d72fac2178bd28493092431549c9861a09524abc19f0ab2232249ac2e503a523268f68885a1961b6c29e8ad28cd314e4334487590ea10cc2168d5690eb36dc2178d6290b303c41ed46b38d662162439c43319fd1ace21a86b290b3358c21b8a5a90a7101c2088d0e908f10cc2168d52906b039405e4803900610bc2168d66900736ec2198d5a8fd337142168de08fcf2d7c2178b768fa71f4c21684331ab91f562198bdc8fa735a42178dbc8f9f1f3c654842f198d1f3e2168433194d1e8e6af842f1b651e6e85e83d48f070bc4354477da19215da3bcc2e50b33012418345358b3214d23bbc0dd21f91dd611782448ee315bc2aa47638ec628e42198a5e8ec710dc21a8d668dfb1bf4219843514611d163a28ca9086e282a3a2c433086a281237ecd5f086e295a37dc6fb1ad210dc53046fb886610d451d46f98df22d7c21b89c68df310cc21a89c08ddf2d8421b89c88d6f142429a9141061d17062e085788b7b0abc2de46a98d521cea1c5c38b236d1ad61148bd28d6710b452846b18a1215842c946318452480c31846ab861a102c355857a8d5f0c9c36c46ab8dc20d5c25545a98ad216a2351c4790ab6432a345c2290ad20b62344c47f0a1213a2340c7bd0b7d19fe0cf83fb87f642fa31bc229168a15ea31ad16b151118be2ad85788c1b067c2d5c229048514d623f850909d50e2e1c58474817b0abc2d54083817a020a1cbc38b072e14d228fc51f0ded17fe000882c87f708a45a2426584ca0fea25dc56f097517f62be86db0c7605241228229174517ee09e8a1e8a37146c2bd45f7882210544ab45f38ab218322f8c4110816364a2f4c2a30d35179e00088388bc3000440145d9855e1a6a2e7c00110690d76014802b06ba07422e6c59d0b1d172e743857a8b7f1594157859480b711fc2ad805a8b730aa48f690fb0bad)) (q (ReplayFast.packedGroup 6 0x3bfc0eb8f028f5307640ed8f3e802b09ac00a479f9e023cf40ee8f4e8b3713d42cd43f787860d541fb86bb09d5129639d86a90d5a14e4252477d8aba1d363be873a8d931b2462f843513e51b26218842d13e91a8614c81e88d2f0aa433bce431ce9038e11780e30489064e0c68193048506d60c681b48b57157c8c585aa8c8314f41214637a26a1242085c10b14c118ce23c868a8c0b157c74c43b588ae0ed2148c22b03820a42301c47f09f61a82263c4c7217117fe23d85790db61b642fac6a90b6b0bc40454497833e0c4200cc0190b6908b6719849680a70134029421d845a0912029c04f00a63caa0fac0b503ea063c01b81d7043a18cc0d241138796044a2f9c42f1455148e29182e5006117be1e5864b07aa012487345bb8796190229fc5590d5114c6325851b80920f52279c2b504620a2a244c4fd09d901ee21b807a88bf339c61382b51769003e1c3800e88b70e340e24459a1720a8c71543c987660f2412e844f8a7e0fca1f4c7b70e05012e1c382db065e012a1a1c2530a59057e21789ac823f0d0c0af40d981b2047a00bc01707d110f6118828c821f063c0eb810e803f07f400f43e980560c1a173c02d005608f417343df93b610bc4eb43d19452287421f8a1a877f013c028825e803f0efc00f438589ea044218bc0d302350c46188853709110c4644285788577037432542b9880e17ca15bc4150d350a962ad85090b2507e62278143228a1a5a0f9c501103106561d482f702e314a436484908217282c0ca81f314b2042c0b88a5d14b628bc8f686db0dc21ae42e1870706da2c2a0b8c4f509e626bc52b8a5b0a1205c436d91ec83e713240f941718d7205c412441f394ba133452f85590986295c8f686db0dc21ae42e18a5b145e06e627e86a91ca20dac29441af86f605d40fc414187522c2a066c0cd0aed042e505828113ea042c52b8a5f0282431c26a81af14b905060858a5709aa29740a081af8a02130c52c41419416042c52b81af0db618ec15a89dd04ce271c60884d514ba08ac52f85b7056e0ae436c90c30dc2170c3a7874d1bce06e42948141161d06e63268529161e0dec10c81d7225a0a448a280c50a61042e5058a5f0ab2042c4d788c904ee271a085ca0b037229740d786e1052a296c27e810a837306bc36d86a709c2132450e8a5908f21cbc51741afa3da06561408a5e83130f441ff4171838227d20a5c46b239e19f20a0c0b906f644ca085c3591d39042686f8e128197056c0a5801d0c09030e0b983e31d0d028e15282ca8103028c053845f006a015c02a80cb028215640c491110db2430c04084410c921f1c855906b20663f242ff820307d210f40618171024604240ca85ba8103050406581890146029c22f83df0002015c02a90ab20d640cc7bd8ff5010213bc21e8387062e030c0b881230cee438c08541898c6e050601a88430621032e22c8034814700d422c803508b60f7c42180a708be0e140d78563006a037402b8055003a004c20390ab20d640cc1f480cb0146053c07e814b024241240f985f5228e13bc0dc851a8147158c01a840720d60154819805721560fa406581af01ba007400980a301fa052c090904902d603240f985ef228a447c0a040a381e2158c01a840720d60154819805721560fa406580dd013606240ac82c9209205ac064842d0286180c27780a3223e080c15d471b855e385a37fc7b71ce91b5e216880a8d3b0e1c0c6804a8c6f00d4203845a8bff01548358257206517e627083bc8b8f08ac146445b886620f222cc43310c510f62538080819713bc12b86d701950f7e01a843d088210fc4344385806a0c46219885c835f00d4219879e806b17fc452803510d606bc44f8311114622a4280846d08761a4a188c00109c220b2129c69d0af100d601a889f035f0004267882c806b00d43e285ff114a1574000882d09b6227413481af0f51091e11582d8835f17fc45285790db61a9c23c849105e21b643f5808b8c7608ac56882d8806b00d42ff88a5020e1c6c13f8001105a136c44e80b305e2216486c40358bfe229402b8055006a408c207871b0aba09c413d87c50f5208a40d780dd01160f0c43d41af8e3609ec3d482710f8a08a42ff911b114900d62ff88a50aba00d413f827104f620343e287a9045206bc1f083df01160374122863921860e74454408b8bfe000441688a50cb2227404584cf113d06be01a827b0f5209c43e2822904fe20342ff8121000220b42e388a50aba1bfc02a8f310c6e1b0415684cf0b96227c05a8311035d00d62e385ff114a0f7438d840f00aa3cc438d80010dfe029c04d818905a6060c164827704d6405c3d487c52022094c10180b5048e3f1c01a805f1bd61164819838507dd091e0a780dd02c604ac7c885f908b6091a2e3cea100aa015c80385ff114a15741ee80a704e209ec3e287a90452097c2e386e50af60f8422c900a9d4301542ff88a50e36103c80445ff89c617fa74fc2310546096a74ec249098f06ec0f444b789ee131c24e40b1832e0742048c18d012206e203dc0b100f504660698118811f3b9c04780afa1d200c203bc0af00ed06be02881ae864301a4190404b894e12dc0254e9b8532163a74cc61d0af13a5e11580e522393a5621b8bd89c5f38bc73a4e93887e44325afc2a916bd3a1608a83ff03960ff2417c41f22411c761548b2a8e27) (ReplayFast.packedGroup 6 0x30c205ac5cb016a04ba5cdc4ff074a14a252ec36b0a51295603180691f41149e852852720f928062ae8be893cf019c03180691f59274e15a8c2a87cb0f941f683e321190f9684783e521291a7e2ad84fb0c5e180c351869f0dc2043c2e180b90a51257635386b90e760dc438346038ab6180a085c433086e042a454c417081625f23b5c19103fa071a275ca5d146e10d46b2420b80de082a044c08913a628021b5c36b09d5190685f90c50b7d18463b586111b7510261ee89511a5610244ae40938c82024a38dc5530c35179628f846a8b7725444bf8d13082636522c3c3e107c6405214ac42f14a902f614e80bd052a161c3b1449389260b322c3c29d0b0e0a642f289e704ea15b41e585eb115216ec173871a93cf0f2c32585eb115216ec00d871b868a072a26ec4dd09a217ba2ddc56d079616ea2f7c56d022d179614a80bd053a13343b145bb8bde0ff222bc2a30baa37aa089c3cb07aa044c4f385ba852b0a7414a84350bc90a5638d829504560aec05e829d223622742188456966b10c468b49e785c6072a4e8c3cb0c96044c34680f28ee32204620471b817a0a7414c86f88d930aa436e45e5885a10cc51644b3886628ca22bc42f145d0a5614e86c9017b0aec2f28295017a0a8c1188457053a0a6438d84b3048a18e4289843d0f521dc238dc5e5052a249405e40d38abe384a05ec5e50b16034c22b8295053a0a6415d80bd1736192c1e585eb090610ec38d40bd991e02f459a45e5852a0a64069829d13a217946f349bb93ce10c45fa45e585761ea44dd445781a615b414e82990b160f2c2f58ba10bde0ffc22b84cd0bc926ee58f84311375384e118911a9c1f3c440938fc0939b162c1c6912681a709c406946dd859a1b748f640d3853a0a6406944b3970210c44e640d38ae2161c1e585310c9617ac07e80d31cfa1a641fe8457096531ae2178a3a973731ac2188a00852b0a5414e8a05973628242178a04973710c421b8ca693a32e6c21889d09bcf2fdc21889e8811302244e9cde7142a0ad44e94df7a1a237da6fcc43119a512ce25985e49bef0f2c86a83d494bb10cc21b8a5c9bd70a8c21e4de785520a8c4f448a98ada17bc1ff48a5914a22a22e3c2a90b8d15262a4854f0aa602c269fc2b522192fa62af855917d1339e2ae85591b1d03ce07580f3005d06c610181b0876f0a641db40c3824a030a0ffc57503fd14c61e585309227157435548978ac639220ffc55903fd18066838d230882345a05dc0bb0c010b1605d82c486730ce4489833706660cbc7b34339912e339c19e83391ed5339e84c833f1ec9225e44b909a9907167423a4c5f81ea192a530ce750dba298262ec4f52199309e1518bb49273041c49c44f989f211b2612c0f306060f625dac2310dd5036606c85df07ad1a7e34f8578975b0c6c2b783f89743192c1e5848307a92e7623c872e94bf297c8604897912e4292088c4f702212a562ad80b305e218bc36d808b0db12a360cf88bc8ee3376c09e8a768c8319046fe85091c05190627e85011bf1024e7008e0909f6381a03dc61523ba01ec04941d98ade0ffa03ac0750a5105c6280817080e701cc0ec8f8a8907383c23a42e989061dc209ac3ff01a6399a099c26f1565007e0c8801e822f0f2c32583d500920c1c01582e905ca0b8c1ff81330c32045c09a80310ecd124e882825a84a708c4901412d8ab6094c294404f833e1a9c31d864109250136027804d02592a2e8888a5f94be1b92530c4152221297e1c08e748f1b1e3488846498552192252dcd3f1a5a101c68a497592a610bc4a74545845615120eec05712e901ce03981d91ffa07748074a5785de06da505c09d030127d67358e18938f13f412446d185460ad465141878132061a276c4ed0da20a2a041c623093901160228082825703940958e2d21f926be5cc8bac935b0ea400643ab875614a2492c2a30c0921de14c8876913b157c2ac8bf7113a09c44c6489d924a156444e8dc70aba363c29b87c71bed24e62be812b0b8a1b8a493c4c91b9d24962ac855b1b9e105c2678d22913b15642ad84c31b9d0fe61e583f8803700ac00d80fc912f244c19d8f6c82e311e40b8449d89ee127230dc29b0c351af612e83e32219030627991eb038e03040a1466d856a08c4083840f0d7917460e084f2876f03ec127439186f605d41c840b7912e227415782b5124d00e601c833b016d0df618c85d0836b06d401b83b68363095c0d8420786fa081c8d544b585c619b21dbc3b700bd02de05b805e896312d4258491392263da419a909e92270cb41988f74922310c46a948c989ea1a8222fc45f19060a8c60648a9980e33841518c7a914b22945d982b51849229615782a9173d228e22f82af05522e8244fc89f151a2a7c15a8abc913f2a2c54e82a31561227644b89391299225e44e89248b5b225c73741db97620ad461141d983b2076c0eb8f8c83b33e240ec8ffe81ab03542d682ed85da0f52307c985085e259a005c00b0c1d22764888912911b2c8454a819f17f1221615482af173922061578e8290f731745f482a3198921ae5e7843713b121a669684331a09218e2b18e1c90b72efc21b89d4909f0e043e84843842e116241ed0bf21f642e2416c84f085e2202406c88d085e216a3f5c55307ad0fa61f4839c8f8f0bc42f547c58382144c85c47a9845638ba3cfc79f0f52))))) (q (q (q (ReplayFast.packedGroup 6 0x14765ab8905081e2d32274cd03085e3482265ccfd085e346a25dcd1f085e3402254c2f115a218c2253c40f19e9026e04d8cfa88d32f142198bbe825f04bc61a403b80760522204cc910866325a1fbc047060d0fb66e48b5080ef01dc69343e39a0610cc69543dd96a210cc5a543bd986e34bc64c8925178d082e7148d2480030004105435580022742079c00101e50d2600088768107000404141678002059a1a1c0010c450c56000879a80e3000403842db800239e211ac001046909fe0008e7e837b00042ee40ab800202aa017c001005d06d600090bc836303940de410185460b32053c3550ce5026e2178d18810310dc2188cf680f71b1c70d4077886633f202bc52f1c46386a02ac4090b75003e369857680030004140800e803b11fc274401385b60bea000c001062a06c427081b5077900061a183150742003c02b8055003a004c040875b0f66026c07e872701ca09ac00085e700ee1f6403d84e1084a230c46a863f0b8614a42538f151fde049c7e1409b84fe003a040c343062a0074009809b01fa192c0408101014b0d241ed409b862a029c04d80a50bf21f9218ac31503620f74007826b00ae0d2c17884db099e1c321eec3150362136c02b84cf09c20d2c178855f0af21b6c35383dd0e762b2c45d43dd915e0f8c45543158362015c18a834b1166133c4618479001e09ac3ec83430f660bc456586a50d5a0da43fe814907771a2c1b5c0dd07820f5a18ac4db03631e1c0d885e70203192c007817f06860c5400780011c1611a4414810104d61ee2080c001020e04021a1c277001d0c5618a841708161c5218ac711081e20a20d8c1b10f0d06d60be800e8363003c00e801304fe09dc0be80fc806b00d4127412d81f21fac30d412b8fd6093a080c00f02fa04ac3a040a582fe003a03bc8a11fb100e627d8e1a806b154c1ec402189ee4332007c001014e026c01080770202003c419807b077600e2007c3dd0002008403b8101006a026c27184cf0e42230c01c83a1014a21bc2ae90c1081e0d0c37082130436170c294800f0bc604b2007c05700aa003c7b683ed1e61003e02b8055001e41948119053020e06d2007c055001e0fb4804412d80ae3dec835800f21550296349843b118e02941ee4101906e133c460407b899a133c41c40398002008403d8039025a06c408084cf107506c626788288203015c02a8693020210ec25d412d87ba21bc349843b118e029670b82a90fe501ee26184db106500e601c85cf0042133c45d40398aba15e436d86a7004200d40008057014a382c418840f0d9a1aa403d84ff0a4e0b6c18a869d0cf63d2483485d3007101ee2bc86e10b8601ec29440a580ae0d2c17886a9099e22aa03dc5790db61ae4000883108f61aa41b5882680ef008400084c909c220ca010c73d025a0f7402b80210a3a22cc270847911aa01dc3c5887107ed01de096851d0042138446a873d1166127c05380a50f82132c29080350e4e015c02a807701ba049409488a113723caa03bc035029e015403d81b10f9a3f2c802900d2026058c01b80771f2506c602a87cd1e6901ee01a872700ae049c3e68f1d1ee23d147a68f5702c612a40c681e71e1606ec03d88cb036211cc46d44cb806a2354393849f0c5a132c3e587cd8a02236a3e5c14f006a015482c9085206a41b4091803700ee3fdc0b18fb88c5b029c05285208a3b138c01043f78f96003433083a10d4e18b41a540218e7a04b424f80350002029c052809b00aa008400985e71c1620c426f827d04e611e441b84690f7208a445e81a311a620a408385cf0a3a3a944138307077613ec815901f20620fdc1bb47c1806a026c0c0473d825a136c26c85e6825b04b43e0873d0f9a00042ad83dd0af21b6486187df1ce220ea3e6c4db025a1f041f1873c8f9714bc1ee43e3893e029c05288b70a4216cc28083e308761a4c43647c1825a000427084d510611cf6000883709b622ba096c12d0e791eee1518e9121711d4e20789388e7b000439e875309c220aa3a9c42f11151cf6000882709c2215a096c62f0dc2170c36d86a708f2123c2ba849f00ae149424882f109ca0d2c1d0812d161613ec46744cb914e3d221dec0a701360ef201ac27100690f8e02b805508da132c1f083e3204d1b5e14e81e88cf31fd487e4035800200d4415882687cb0f9480c4035806a1b5c09b865907b60bc414184cf0cf20f7430282a30e7a02cc3f7473d8ea610dc4284035806a0a0c33c403589b6133c39e884b02f210cc01a473d8f761cf442847bb8e7a10bc441473d81660bc442c4735853a13dc2e646d78dae05e401a842d0f811c363e580b30f991b5e39a84370f7519e642e842f111d178621d8e168b9711e418684910cf2095227cc4f51d350f761ee88228997015c02a870c87bb1b5c2e583dd099620221eec3dd0b96149405380a500ae015427c85e1093e1404290870da15a0fb481a45e19026133c2f0455787ca405a27cc3dd0b96155c40f85590af61b6486185e10a8e13e22abc4e30bc113e6267881287bb172c265880907ba1cf421b88048997178402b80550d26040421d84cb09c6207a265c4bb0b66204a25dc05709f212ea1eec5cb0bc20f74265881f081e05e438644cb8b3a132c23a881307421fb4223880a87bb0f742ab45cb8b96206a36bc6d70069172e27085e0808f0124023412f8866) (q (ReplayFast.packedGroup 6 0x262087d1110db61ae42ac84c109fa392c452889f0492086436282170382043a077cba310762a6204cc56f22160f2c325853107aa03bc09a831f04ee0b042918167013206020b3c1dd02cd212e1188253078e206a41dcbb7042e1f4241ccabd156224046138ae8906f085c1658e4d1d0120ce15484c0889f041c22786ea906313bc39d882b8eaa29442178a348eab10c421b8d568e6f20b437687551c9e1cda414ce730ce9209e42387a29047038440d4805900a290240fc9971286387c4ce481b8c86041c375825f031a080c03c8615044212041e282d88c8313f43204813878a480a2c5c5890b1607a2405c5090c8120264f28a6f136a284c12c89fc89df13bc21b8910900b10dc6a247fd885a28ba3a0c74116c11fce06e848a862b0b6c17e83148fdf157c2ad8c0088bf228c22f47cd8ab61f32390c721180d1fb6881831a8fd72b6c2198afa8fbf31c42198c52863715bc18d83cb0fbd1f664b88d4f184e314a3bbc7770fb11f9660e85d1195d1f7e09a864a8fb3275c21989dc8f9b15742af8be48f9710bc2198db48d8f1b1c47747c189e61f4a040c57501011ee63dc8a37085e294a3dcc437086235623d9c4370bb235fa3cfccb1086e284a3cdcdef180a2bfc63b871519b91e365ed843713c913e627c88c9246200c23c5c9c1085e27123c3c43708622f423bbc435086e2f4a18ec56f0796192c183c307063a04d23b8cbd5085e2fb23adcbb317f2301c48f8a61173d1cf639e88ec8e8310bc5bc473d886e259a393c9df086e2f52390cce11be22c0c63d8715838220f2388c30505fe1b5e13f8767079619b41a146d39a8e10bc6c346d19a8e10dc52146c7886e25a235ec4f703e11a7621884371aa919b62b88e84896712cc3364683a2221b941c086db0c9a0aa43c68e8b0fa119fe53184371ad519ee2178dce8cdb19b452c46738866351a336c4371ac112ce21a84b284cb0f2c2f5864b21a60992314c8531a5118065b58433171517ee07983d68a37146c1eb45ed8c3a44422f1c4171a29178651f84311b0517261c68a568a4f38d45c24507888e2c92181c3030c510c1e29883070bd513be526842f1461120e506846988623322232cc110d061f42224c42f1add0ef607b82da875733fc21b8a22870b21cc69442b98dce0b6215bc4fd075509e62b7811684171ddc32541fd8102149c04083e302fa034e04083e30102149c06981790509034e040812d0a4d020604080d282d717b449440d382d6034c0fe820b04f227b42f182b50b4617840bf88e50cda2e8450c427981a61c32105c0d310b507f6069870d0c5a1b7429040d381a60a5c0b5820b03fa0ae41c28279056e03c41e642b7882a10b44a94279986a349413c8b510bf21324693427981f209e432582b6870b2f1485b84152206245215cc4491a5907f643491110db2430c234812f056a0ae41de8e93070a0ad488886db0c9a2d3c33f85d703fa2b0a1c2c2b522221b648618e930db6156468e847b070a094a1ded1110ab21b6c694847b04a60e141de8b50870b0f0407c83d905e21d3215cc2b522221b648618d251d26346215bc9550cda3422105c17d01a507f60dd838481a718b410580d3056e07f42328c970572324c881893b082a10ac21f8c9488cb2a2c23291031c2e180421f84471a11119602a864b01ba03e423287a91209119653087a916a10ade0b5862d0416034c60d8465186a0ae46199103056e24a2232cc1b0abe16840bc89290bb2103c61983cb2216192c2f58b2b01ba120c11482450876172431c40d39882328c0698d2d0bd2112620a8a5b2206257a069cc4102f2257c2f4840f1a2a442c3258b5901ba034a1dec63b0c9a18342798ac503760a4e27a86d6841718b45e68b95175207f45e28a61057224548818bc083fb05e40c8c12d050905ae0b58d211cd205ae0b582930ba607f442d870d056a19ec36d864d087a1b4c15a867b0db6193421e863b046206442188153048a2d3a0fecd31178e2d4c15a85fb089105ae0a7829302d607f410583bd07a212ec0c8c2b50462157c33d88191c2e1b6c36c85070c9a430c32184f323d6097412d816f0192064423243d19a0a10bc69143bd82fa11a2105c17d041507f60be812e82d7053c149862d077a19ec36d86d90c9a430c32183d10ce6157c118843d0516097412d81fd02d603240c886d108ca181464f44659c2e10f42af8675083e2d3c4ab80c087a318b45ca860518350a4e363812d0d3a119414982b50e190a4e38684ef07a2169414982310abe47b470b86db0db210ec32690c30c8611d421e86bd028a37dc20f8d0685270a4c09544ef8abe15dc27786db0c9a10f420f808114351c3651484311a451196363812d0c5a1c321e8ce1708ca2cd41e8470d8c0a1482369ca25027a347a368c60519451b1e096885a8d3b04b42e9469388023842345c217109d17ee2fd8d188cf715e48f6855f179919ce5e68bcb0dba2ea2316c62d175218b43688c1a8c5b1dc415188811799188e21b8cf487e302041f845f988f22a522f6c40f1865049e03981270f3d16ee2dd8a248bcf34bc2fb8d2487e3286c2178a1687870f0c20f83f08bc728742198a168bbb0a6401a45d393da10dc61845cf813a17b22ddc4371a01149e6818437144d148650183f7886e324204fc09f030105a61eb83cf0f2605a21e6c3d707b60f3c1e6879307ed) (ReplayFast.packedGroup 6 0x15dc3728381086e0404626425f9b42267c6718c2718f9092687c8643142223c45348a45061a113c1578a72809b01340c241938ffa28b2026c04d063e0202026c0b5000e064c040804d04be11a43e685770db61a9c72e893d0aee1b6c353873b05e2397423d8c1d04a60f041ec80dd0ea63292026c081009a24942ec8c7a809b1f342bb86db0dc61714372838104be10dc35c86a70d9a1d5421885e91256184c3c082d1009a0ab415582ed113d075e3c082d10bb2013415682ab042a075c30583210491097e3e6825f140628345078a0708f60e0e35585091429097e3e685770db60e0c04085770db61a9c12f88ed1cba239a12fc5770db243e432186db0d4e0e6c5ce825e873711fc2318a2b061a041c489844f07ea0fcc284850b055a106c2288695059d0e0e3538a2114c6397451942ed842a075c305824907062e4a0fcc1f90b860d5c27d801d1c3626aa0fcc5770db619344044193800e1f342bb86db0d4e064c64e8ce303f2336a0c9c7cd0aee1b6c35381930f9a15dc36c90f90aea24940fe8c7d18ea3164059830d020e1d4c17883f301ba0f041ec4193933e25640c98996816b15d405a828484bf23b45208a0d184e27da05ac0b5030a08d627a829903e2168432b82c1006213e48f040b58aea0a1412f80070aea0e6c2b9806d05fe0c1424c80b5046a0f4c0c5855480db0a64385806d01f600d212fc575000e139210ec2ed0391080e66d892518e907e65ce8cae83272e744b5416f80ca2952048c051012103be2b583c881af05bc0fc40b587360d22041c40b0ef901b61cd8082803b159c00e4007899e1324261857503fa001c077806d016a035c6028be30aba2f5400784fd180d035e003857503fa03bc03680b50afa1b6424f855f07f6064c06b880f12860e9465d40d7893e035c37283810db2430c36d839f043a097c10183a5807e190c11483bf1045097e33388b0843b14bc6ce40d791f6035c570419387f6157c2ba81fd016a15f40ea81931286035c65d419383aa0fec2ba81fd016a15f42af86d92186064c06b8203903e266206bc03f0db2190c11483bf0db61ae407081071036097c004861f0d0a035c0d441939b3a19046cf40b58afa1b6c31d86a70db211ec39d86cd1cba09e4178824115a20b642ae8bce80db03bc2ba81fd000e15f437283810dc6171437085c30db618ec245806d043a091429e8539032630145d9891f173602d4101852f152d080e3e48bb30afa1b6c35c81d5180e130472584890566000a0c9c57d0db601b424586a71cba2e5a077c57503fa001c07780990e3503be2be86db0d4e001c72e80990a46001e261857503fa02645b2857d0dca0e0436c86430dc2170c36d863b093e17f40038cdb1b3622b460189971bde157411483fb020e43cc07386eb04be0aac156819300f2113430a83a5061242ec0d44007813203bc2ba81fd0bfa2d942be86d90c861b6c353849f092e0c440d1819d04821d54003879b11fa2a645728c271555001e2be86d90c8634e47328947176e205c40a86c104be03841508203000d1e6e06e83cd853a0f323aac2f308fa124239bc42f1ba91c8621789868bfb2d942be86db0c761a9c2458245180614f43978bd881df133c07744a9875242ea13cc57d0db618ec353847b09521cea0b3c9bf139619044e740ef89921c8413c8721098615d40698737114a059c26080ee84f302642fe857d0db243e413c47218132130c2ba80d30e422d922fec5fd16c91d0e17881b48e6f11ec2be86db0d4e18ec72e873b05e22b44318878713ad1c8658e85770db61a9c37786ed9cba1bb238dcb9116462e3c3208b4084f309e40728431130d1bb64e086c588622d72291cb6716762c6c3208b6a8787105c1e143b7882e102c4bd409984f6026213cca7311e2278c522889714a1026613b80988433304c67689251911026626184cf04f202620dac8750e76209a091c123016d066e3aa8a348133026426184c904d2133c2ba81fd140215e436d86a7025a1bb429183d5076e20c427786c50aa206d417b819b082e102c4b0419b833606ec3dc831f140215e436c86430db61ae4353883109de0bdc10c89c70fb232d210cca011af6313410c8bd88ddb0bc413c8a010af21b6c35388308d8b1cdc41686ed05ee1d0a291c55304960f6204cc4c301311186657843714210f0e205893e863f1c9c6f383c3086e0c7c5d543c393b2278c4eb82f70ef90c7e21b8917179e297c5cb4089860e227c04484370fc90c1e6fc8a1485f3027c23041dd8ade0f2c325831b060d0266264827b04d20262077c78119b9026613b80ef1cae15d42bc86db0d4e026426781fd11521e6c0ee80f90e360f64178873b05f2303a0eece570af21b6c326880903ba2ee45d28a8b182d0be67028219190907763d9879e81df09a40774181886231aa0b3c78119c103be13d8167099e127c2ba81fd03ba060413b80ee821f27ec21b8c4c81df28042bb86e50702043c0778a010aee1b941c08219185220dc55542198aee1b6487c86db0c9a17a48f58cbf1cca0f0c666418183ba09dc50085770dca0e043908181153a14bc5de41818aee1b941c086d90c861b6c35c883903021d34362847b0c260be4297894d104230bc4258cc483bb102c20b8981125a246447b897712f608c415a81c109fa11ec276418199da1b941c086d90c8620dc41c416798be))) (q (q (ReplayFast.packedGroup 6 0x1b4044855f0af21b941c0809901c62b020c8c6231431038e26a852f1a2102660038041081e01b4044855f0af21b941c086db0c76196406e90fd09a60264071824f086e14bc6a540e395ba10c44d54099825a0c82044c06d000e105c20780410abe02240cc8ab3194615e436d864d0ba2306a044c55f1926196406e8cb70af21b6c31d90fd167a04b42188a0680db157c2bc86db0d4e01b409681d7000e01b4096840f04bd01b62af80890af21b6486186db0c761a9c003841700da17ac32582f101ba1cec87e8b5317220c6c2df8509171901b6003840f05d90106020829903220e940368099086e259c036855f041608c4218892e813301b40c8855f11da082c11888e280db038c00384170082157c0fc89250af21b64861820300da026411a8c3d188206cc61c42038abe07e42bc86e507021b6c3538203086e1c0c15e85eb05e21cec6b742bd840607e40038925081e10c462a42038abe07e42bc86db0d4e001c492840f0322075c4f841f9800e105c0208191011201b429040898abe0644003840f011215e436d86a7086e07e42f582f10e7632aa0fcc007081e157c65d820b0462307a044ca0701122832071c007082a105c20780410322038c0368cf9086e2872071c55f0bc2022437e406d860201b2020c191000e080c0fc40118abe15e436d863b21fa16ac01f86d90c8608a41df86b908f6184c354819d0082480c071843708620b7c1128011057a0c8c20582fa83f307e42af85790db61a9c114911b01ba192c1ed82f10e761cf432c8383086e0ef64b0840b129d0e0e474840b11c9080e0038417081e06442af85750af21b6c31d8203070606641f8438389b614742128a188407157c2bc86db0c761a9c10185eb0c960bc406e873b21fa1bba101c55f0af21b6c31d82030d520bc41ed80dd21fa0e0a020c03f0af21b6c35c847b0c261aa40ce9203018e0b7c2d880408777242c217890686db24ac217892e85db0bb4190cb5b085e2db2176c55f0452082c1768d44860f192c10cc0dd2235082e2bc86db08f61aa4373920281131e0c2f540078112032c003910b064106be69a89ea82a713f472584c1191a06bc29440898112082c18381530abe15dc3728381043217642978b0c84331764702415382a6026400380bd060e0224105855f0aee1b6486186db0c9a17ac178836d09ee131c10c436d8abe15dc3728381073e1b6486180b306d90e7e3818dfa86db37bc6f481b31be108666448c85036631f2105c089060e157c2bb86d92186001c10585a1174210ec1ce82188417022410586b2860f0224230820b825a054a0c0ce4719b5054e2af80890aee1b6c31d800704162d92044c1530abe0db42bb86e10b860c8404c819101121ee43208181073d02261b681530abe15dc36d864d03221e7c18380890981054e0a98321000e02f40c883a580da02ec35e439f95ee00e46e7436d89aa054e1908007217e1b6c353815303af17ac178873b09dd055637d880b0965054e885800681bf472c39d40078322001c065c78707bd013627d870706da14a201acb3108662cb2003c191009a136c02680070f9a00d406f80cb021e120c2bb86db0d4e1cec178847f07aa0f6c1e080dd04a61a7c0a98753086225020a9c4e11425043e50384371949032e0878007009a00d406f87cd04be075c2bb86e10b860e7c21b8967023a041c3a9815502a6282c04f8f9101963fea1cfc9b100721384532439b873610dc2188962873723ac21788e68707270c2188b6c84bf093c21b84311a81093e2f98a3c84072dc4520842512ed043e2ba8007006a037c087828483f3238421b8906821f0a6408781d70e7a04ac06e875283af1f342bb86db0d4e1cec178847f07aa0f6c1e080dd04a61d4c497843111c5043e3e685770db611fc35387cd100a1cec17883d50782094c62a843113e1037e101803508f2001c3e685770db602cc17883d50782094c0874035800e1f342bb86d90c86097c19080350aee1b6c35386b90dc61714372838101be19fc2bb86db0d4e1cec17883db01ba1d4c36340df95c632f44bc8d990d9a14bc0eb4035800e1f342bb86db0d4e1b64321825f0cba0a643688035141e25144088cd90d9a1cec021875301ba037c1278227103500d600387cd0aee1b6c36c864304be1b440fc82990d4e1f3423d873b05e200d406e83d50782094c3a98932864315d4142431f89ee127425b8487090a0ef2176c42f1b090ab65b88e5d16b50aae1dd90fc849312d40e441f9932a36646138c72809b01340c8c575032102d659e8b43003a2d1a026c007009a02d40fc87cd0aee1b841ab8e95086e2efc5e78bd7003a13543c641f9816a001c4ec89e113c6275423f89130a1227a205ac249009a02d400387cd0aee07e415583f7000e1f3426a85770dc20d5c21b879f195a007465242ab8dc2170c21b84d5055a0aac55f80391a010aae21b86e106ae17a41568c4f003a310a0fcc249016a001c3e685770db619340fc8a03134e09644f6424985da09241558c9c85db092451142ad8dca0e046b9852f15a907e612480070f9a07e45078a0708fe0e0a0fcc0b5009a092400387cd0aee0ab426a857703f21b82156c6db0c9a26cc12c89f88493001c3e685770db243e4321825f049232fc4a38e65061a113c1fa83f30a761aac2c88cec8493001c3e685770db20924155c0070f9a) (ReplayFast.packedGroup 6 0x1c40c184b1007a011405d81e70b9e074205dc1cf06fa049c127403d8176033c01e41839342268c4cd89a5124607344fa40cf8736033c2068dad1b6213f46d440cf9342268c27e89a480f31f7c2198cb505462f7201ec25f0572060c0c680790c2a0c24101803d019d080e1018f08874b17ac02a4259800e2c4c0038e07191e33cc12c8c18838b27340e2434387720e941a143b9a10e3d6419b9088874b0cf41978f5a835735b46f98b0119be085c4d641a7834e0ad41578c1c834f2e5c1548baa80e72eec4a58abb00e6330a002c1a7000a06aa1cfcc7119ae0a8c5ff439d90f626bc15a8b99183d0e6e1cd8333067e3dc21cdcf79066e42a21c7cc791be6337c6fa8e711bd90e0e00380931c0233942df8c0a86fb424483984e7212d0dae1d4807486b7266c2fb898e86873d7c198908c8647360421b8a76864328e42188d5a85df103c20a8d4285db072c167c1eb07f9080e1018fb4858f100c01581d2857b40b43488f3085733d54840833520f901ce083807280f31a1403c81f72109080e19f83351f6507be0f78a70839b25fc4c58447134901561018054838707340e1420392a2080a156cd371a1a111c68d427986fa0ee212fcf4320aa0cd482941839e92419419a9068813b02740c1420189720bbc8708a56839b0734100424f91fe1034573420b89fa01d2101c203082610144bf4203932610346ca42018a6634f20fcc0a9058d07be2188dd28387070c69d41a9868609fc3b341938d5e15e20c0cd41086228aa0afc7cb1aaa10b46b041558d3a28ca01fc03f0203064c21a84311aa103a623f85090d620f8425540e3882e102c4bb40c5818a10dc0af40c5935210c45674099813210dc0744099988a10c44f7406f8aba227421885f280db157471d889c80170b3c1c7835a800f002c003806d02f2032a036c00b035d010615a846a8017002c4158041001621d200fc06f00d607ba005c00b000e317c005806d003e031404c406d801601b42d080990abe15e436c90c30db618ec3258ba101ba10ec87e839d1ca90266005801f0c96037404c40c58abe15e436c90c30db618ec32580dd21fa1ee470f8e5480db002c0038c5f0abe15e436d863b003e002c1e586790df1007e0039103001500463098e510c160804599400b800e09ec00f800b0022001c036817902cd01b603683ed150e1be2036c41108162dba00fc0110016007c2af85790db618ec87e80dd04520f5c1e0805b0cb20fc420584c30da100fe21b842f0866292a00fc06d000e05e42af85790db618ec87e85ab007e08a436c86430c9a44041e08e8f00b6480c6f590b91d3e1204062801e8017001c00580e302f204040aa416783f21e2a0aac167086e148a080c4d50021038e3f3800b8022123c2af806d0af21b941c080070242038c0bc84d50f72002c21b843102023112005c641001628ec074c42f13e5038e03680e301d213ac32086fa81d3038c0368011097a0552071c01100da001c090848f029e3a3c005c5ab0abe15e436d863b21fa00fc11486d90c86193438a82a31bd620f412e80c9031e06a400580e88023001c0c080e302f213bc003818101c605e42af85790db61a9c36c81210022075c118824e83f310dc36240e38242080c2af80e2830306040fc800702f213ba0c0c0070302157c03685790db618ec23d874d04160bc41ed80f10f72190472a41f983f2209a127c9bd08622cba0c0c0070302093c277855f0af21b6c35381210022138472f840b0559093e277855f0af21b6c353827909c21bb472f420ba1fa0dac31842038406004437c42038f2e10dc6af84071a8906062af818083f309e43f34181800e05e4071c5790db61a9c3a1885880db080c03640b589fa1452036c06d01c6136c0fc84c30abe15e436d86e10a420d5c05a810f0452102c1058437030232b41e084a28417284c00e8a0e840709ec00341f989aa038a0c0c63b07ae060406e843721fa26fa0c0c3d701ba43f459d40e3830201b400380f507b6157c071418180da06020ebc47b057212420c0c55f013203741ed80e385e21aa424140998abe15e436d863b21fa26fc2188b3e80db1f3c020c179000f001c020806d1242103c20b8be7179217ac18d819905e230240598c0280db0104036872112d501b60368007082e01042af80990af21b941c080e30e0634ea071c5eb05e2157c2bc86e507020c6c0cc839f01661c0c6f840998082327418d85eb19c606640c0408981ba1efa036c007081e01042af8cbf0af21b941c087031b5501060368041122e10bc48d406d80da001c20b8041013202240cc885a813301b40038417008202242f582f101322f1c29f8bcc813317ac178831b1bc21aa43934089881e21aa036c0070082103c20b812d011201b40cc864b16322f3406e85b717290226003812d0082022432580dd0bd60bc404c8b23180e16dc5cf40998d5212942ac8b268113103c036cbcf085e2f7a020c06d0736022403680410abe001c09680990af21b6c370863b0b86038c0eb864b01ba135487e890f11e6241c254890483af25d42058961085e25ca071c12d0cb2037487e83ba813304b42af89030452026449d83070785026610c8658811301b41cd806d000e04b43078011077501b62af8007082e01b404489250af21b6c31d80990c96066406e90fd07e206640968b2a8133001c020840f082e)) (q (ReplayFast.packedGroup 6 0x2843ca82c30d3200c413084990ecd044e17f803d035103a66a58d7f1af234043448d7281af316c63f8c3d1cf6319a068c4170786102c0c640c99cda060c6498c9d01d2326a062c12b09aa016c002811303fe15e43728381018a1354064800500b6044c06b81ff0af21b842e183570db61ae40db843701a236bc3868a49003a29b2068c1ab016a03420dbc3ab086e102c52241138332044a064c4db0191031618083d50aa2127406287b90a5e28120d7cd4f1aee007468240c9800a016c08980c8835729bc2dd8a470d1229aa0d3c5f10c51069662585071aa906866b88d571cf63522089c1130271060e205818283372b546258b630d0632b20c6c97d11ee12a44b04183998232f40a08ca483030604207840b12bd06062f1898082ab0c1417f81a88223044420384111a2904460888d2c827b21d43e9851902bd03260ff84d501921ee209cc64b0a620f2c00d866d01f904ae135805a8223102c6cb4105877a105c253405b80b604140d740cf963610cc590405b820a016c00381110376157c2bc86db0c9a1f04747405b820a033c0038297000a157c3f382290af21efc36d88751d1e037431d864d024e0a4409c858309862b4402d815e824f19a450f4105819e05f400340fb959a105c48040898abe0222069c7371af5033e26a8005019e136c06981670196035c2af8229060d034e0b380cb086e10bc2af8229060e034a06bc18108160fc2069ca1b081628f2067c7b90986136c00280ce81a3013451040cf9bc2032432580cb0fe6059a064c3f10192066c0aa8e0d0301032621b842f001e293c27d8a50817722a4688840f12b502561ce862d061a117a049c5710aaa0ffc1318030810f2b6c65a8d77007235ea03ccca7168a329203ac025004e1232039c2f5002101c66c9840f13210016134800480bf1e4c2c14045864210dc14a403d850e00c2009c2a90b81001600284d504ee004c13e80070b59004e0098277000a08d4038827704fa00f46478df5162609647038d810ca20d643748dda807b04b413e8071137601cc02f827d00e2001400985a108c600f403a8a710eb21d744db804514cd01d6166845707d2198c09e843b07662ed45d08d8c80e7017c038827b04fa24dc47f8923134217542e84071800a017c26480710c0a303430e862e80e31b7402fc013000a09dc11a827704fa017c66f8abb177630b41188cf3000a33ac23d81c109da14242648ce480bf09dc0034045846215942e881c10c9e19441b7845908e60ecc1ac86f7042a084428686eb04ba182c8868105083a0252009c27700be001400988c9037609f413b804500e231bc5fe808719a901c60228005002623240dd827700e201cc638808717fd01ce13b827b04fa001400988c90376011403885ed00ea01cc03c40878baa42e203cc559123a474485c4075800a09ec13e8277126201ce20b84e101a501c666b8c23176215648e884f2808b09f4022827d04ee01c420880d309c20012038c7cf0bda1a6c3ea405f80be01861cf888503b5017e03c8433034d0116219842d1ab5004e0968012806f032406b402d9c72331a009c27d04ee001413d84e109921d8c6f080130af21b6c372874501321ddc0af80c50c9a0e043dd86a28027004c452875b0d36120a009c5e7082e0d6a002c27d04ee004c003800519de305470485651916130c0498696800b004c26d812d04ee09f40038323047e004c2478277058209f400385ad00e604c4049904f006e07540028609229613dc016805f08d61bc432686b920ea1a8482e8213037636ec18590b9190d00b60038bbb194215940164037800e16b4022807100c211ac37b83810596085c01b40738986004a038c00719d62eec03884fd0aca110a030c00718160e0c58382af0f79017e00383830f6e1c0c6054037960e1404030402d80ea0ea4659401384ee09f40398007012616b40098e031bfa30547048c8b08fe1adc2b0830f0de2094c2108dd6802709dc13e80070b5a0b040398093026200b4195823f00260754827805f006e33ca02fc07304ee001c13e8093058216b4098802d0026413c0ea832b047e021c01bd07520ba3d8c10d803704f2017a043c27d04ee08fc6758ce519be1584239907503ea3d8a009c0070025018603080571535018615785e480270cac11f801300c204b453a40618862375a009c5ad0026323c70088dd1bea2c4c46c8cf3183211e410b80610ad2116416581bf0cc21a9c32682530cfa2b2c21e82df03420dcc06890f0802716b405d8087019e03ec2b0850108d611e40a586f10de61bd403a86a707d6170c56584ad0956386c0218373031a004c0d283190cdd03ee6058b070462085c3e887c30cc21934146841f1b99033e6408aaf0a0211ac8768e1a810f0e3c63c8087160102ee6728cdf17762aec616850108d6052c11886f10dea19342e18adf0515021e34586f680e7133c0164071800e33ac5dd8abb0ba230b2022c0071626323c7048cf3183208dc421403d93fe10dc628402d84fa1394096802c806738f46e2402d84ee09f413d802d01a6192c09583db023a0a641788019010e001c0e781ef035601cc39d86a5019602643e280c4805b09ec13e82770582034c18e80070b5a00cc01680190686027c0db403384ee0b0413e827b0496093400385ad006607bc385831d0236034c07d849f047e08041a182f107a6) (ReplayFast.packedGroup 6 0x10440ee42118ab20bc4354804d0f4508361e5813482a71b345b24099831a00cc56586a52186054c2178dd70132376a101c04f0cc214ba100c6cd000a067c1dd41fd800a0a120fcc55f057d02d617b80b483eb072423541f3855e147c70f41ef89be12ea067c4d70bd6033c180871083bb101c02d41db8136074626c81cf809a13a20e6c04d07c5072623c85010de21bcc37a86a707d6170c5658255065a14a20e1c5690a020abc72241c18a022c3a0dfc2e70b310236280808d064e14a20ddc8c511be142446641b795ae142456a41af8d522d920d5c4fd06a5064e2ad81930959069615490c683430d14729419b838213f414584ed06de14dc37b8674832303e42ee418d9b9a10bc6ba41838ac613f456940d781ae155a0c0c00516c905ae083816782360474811411b8656394c0e4845b0056046c15e41539aea35f42a38d8082571e9437541298cc60b32067c3cb0ada17ac1eb82ff05da04d202dc1291a1613540948d0b09b206446888d151a26016c68691ed0db2430c37085c30256324c067817d1a1104ae68a8c3300b6218c154867700b634342848d0e8253016c6868d15186604a409e812b1a2104f615485e48257345461981290d92137c6894129891e324c140826b03f901ee027807a80b713346898d0f009a342c23d8d150ab247b436d86e10d521ae42e184c91a22016c67a41278aca20a412d412582ca0a7a089c57923da156c69b410b8e3a2ce2082c1f70615017e1eb83db079e017a080c035000d026604c854681d30b0401840d78b0e0f92069cba71c1e04a40928f26818b03140e440d1892e1802055c3b50155033e58584670a8d032e23d84fd032903262a982390476146c1eb831501f9031600d84b4808f03dc02383d8816b0ea411640a1959a067c5ac4099a39e2b2a005c2dd001500d600280348103168c62e407186ee394201ac0bb0fa602840ea806f006a020420a81770866241c48b807112550206050808103aa00d4219842d17a201c46224081806a10cc58d8b2d018a10aa038d1ed0db2190c36d864d0ab20ad42ff80ce806b47b436d86a70db2156405080350176026406580b500e2075c06486b480e302d4037848f010205dc0388c6d0fda17e46f2408181020f3420b80dd01e216dc49840b580de05dc05a4099817600d48f686d90c86430c37085c30db6193405081d50592026406580d317a62124422815301a2311a069c0350176028404c80cb019247b436c86430db619340ea8bfb18da034615a80cf8bf21a4c2eb40cb9952359204cc0bb006a47b436c90c30dc2170c05081d505922e243d387ab02a62e2459091ed0db2190c36d864d0ab22cc415a8231013103268f686e10b861b6c35c85590371031621f843316b9028605d80a0816b123c484890d0796105c1ea808106360bc45c340a18fce125c093403580de168c01a84f518ba0e5c0628030806b02ec01a80a10abe180405a84970bfe2ac2050c0a1164d00d6270848f0176020401a80c9099220648f686db0c9a156406589570bfe17e458240cb96ca174431a40c9a3da1b6c31d80cf0192304201ad1ed0db61a9c01a89571556397455140c9891e033c446843312ae2a42062c10d03f2132410640bb82fa01ba05ac4971619028624b8a9c813313cc0f9840104b5021e15785c080df0134277800500de021c51d84311ab9021e037808723da1b941c086db0db2156405084310131028651a89c113de11ec2fa4099940a39d4622406f800a01ba008c22f002101be0b3842f013201bc415889d0d5101be178822b0bd601bc10c83da810f021c164810b0201023623c89c8810f09ac0bf808d009a02840ee8a01010d02860028166811b00140268de102ce021e2bc86db0db21a9c27780cb105608a40eb4079975a0992038c071080e10544bd405b89fa297201bc389006d0136261803989b600e42ba805b009a1354098807912a20e9438983cb0ae20bfc38882eb0e5101e6095804d1d1e04f43e782a90fa500e62ba812b018a013426a85a7220607fc2bc86e106ae170c04380791972069c09381830072057a043c4f700423a2401e4079809a04ac062910303fe15e4370835709aa21d40c187cf0fa620cc747404d89b6016c06284d502f204ac02684f7053a007c18f82f1010e07fc2bc86db0dc21b6435c834f06ae170c86190f9014201e40c0808d031a06ba046cdab1a7637ec73b8d7a80f3001409581ff0af21b841ab86d9218643e405085c3018a13dc14e801f063e0c1402d82ff04fe01e408280c905b6359c0dd808d0cea02d4154816a811b2d941db85b902d501e60ff85790db2430c37085c3018a0a7427b812b011a323427e81e903761844156851500f206946a3408d8af21b6487c86e10b860232050c1ff017603a472c80d7014210bc68f8dcb0d12362a050cda71ba2141c674408785fe0c141e5857105d619b4089404d818a13540bc812b08c6053c00280a103fe15e436d86e10db21ae41ab85c3218603440c1808703fe15e436c90f90dc2170c1ab86db0d7202346dc84fd0a520dec026819b016a0ab2026c04d08fe087c25582e100171074005408781a6021c0c6c04d0cf5023673081a10a2a10bc04641839cb603a42178d1f1b16372c3448dd081a307fc06880bb11ea03240e18e1a8143016c062812b0ae217ac325853105fe24d40768113004a)))) (q (q (q (ReplayFast.packedGroup 6 0x430c0d9872a8127018c03381df06ce1b3c13a84cd09b2197470d85010fb6026445c4079812601e404cc06300ce04fa049c09309be1f5a049c4df04ea1c92023c075000200bc031806701ca011c0f0807880eb001401784df008e1ec2000c00100ea000404c80930ead0266000806300921cfc015872d00ce077c313851306821ce2049c02b00021cb4017806300ce135426287510cba0b540cf847904da18aa015c001005622642188760807b1e641a087dc805700ac2188437108100ae00080930e9e00f41af802a807b00bc2ce80010e9200f40328069074e008c3a3402b8ca600aa049c001086a10b43a4407d800a1ed203ac0050e6101ae26f802e8097019403387fb051e2072015c001009201940338739051e1cfa013c437100d00060008891005600060008026808f018c033806a804f0dfc013400180ca01a40338075053a01f42e6800103ca00240ad9040800300044f380098b3a024a000c00102de0a740ac816880030024032806321d2011c7cf817b1f2e026400083951f463e940258f9c813316741c5409386ca0e2a03ec06900c6019c192807d1c62011c71b407da2a20c9203ac06300ce01d419291f708a901d6024800509c601d43cc879d0eca1e8403e84df0f6101f603180670752077c10b86710a5901d603a85cd00fa024c24d85ea812717bc03ec0750126173403e87e10fba0264315813b0762199429787fb16ee0ac426287f1173a197204cc06300ce0b543f881df010b13543fd407582f201d4092864a80eb01d4049807d010a1f8c20687e081270194034877b0ede0d04329835f0efe0e9c3c8408580fa13343f087e300ca018c32e81c5061a3ecc0b0904680fb019403180670682143c328819f027601e40ef84d9101d01e626f84d9116101d603180670e1e1c0438483410ca204ec16a81df0e3e1354392406b83be38fc2974049850200ba023c35d0f2500f657c8324805f2244015c42f10bd00a63238340804f21f42178848804b0014068800512ae1f9a010c64b003e005c1e581450bd600643bc81d90042192c00a8137030900862728017017a03a40a3401985c6166200ac3cb07ae440c013801703fa00ac1e583d5003e00a407c8027002e005417382ff0ade139200ac3cb017a009402380ed002a00bc1ea801f0052006416b80208057440c0148027002e02040fe4029a206005c1e5875f0a860b1c01886cb03d60ff40de810c804f440c00b83cb0ada192c1408135004e0b0405740278bd6440c32580170ada0a04885801f004616746b481bf097e033a012c1590c95008e05e801f12da17ba00fc017003e0c6c013801709c6009401180350089009e2718017004a008c01a80271005008e01185eb060213bc013c17d004b138c00f801703f9008e27185eb0602001400b83cb0fd2149c01184330fde2fe411487f52235008e5ea87f50ffd007e2f582fd0796309400f8025004603d41a440238046192c88183cb184a439a011d1030796009c037856d0089007e881806f05fa0c0417880170796192c2fd8c5f01d61b0c11e8085005215b40dd8861116a224c05388cc802f09c400f80230ae20f2c0248017005301ac03a91430aa9005e1e5802b0bd600a401585eb0ae20f2c00b8027868a0ffa00bc3cb005609ac00b802304e6007c325910b0bd60bf4024830301da00bc2b88395007a065c06e82630ece11dc21d82f103ce0a4c2c5807d0262083c0558099004e057c0598846802f192c1e583d50a36005a024c4cf0057192c298802b0bd6007c2b883cb0a820ffa015c01f004615c41e581150bd601240158e26802f001400b402b80560b94084402b8c3200c200fc4db0a62008c1e5802b05d21d9c24280bd09ee007c36b402b8332008c1e583d505fe24d426183cb0062152c04982630871009e3f38e8f029218fc31c834d218612446ee8de30d62377a00bc01701f9008e298823b047208cc2a78571004617ac1aa80c902aa045a011c0bd004e09ac0114029868a1c62013c0270a9e02f4014864b0bd60bc42c7896d09ea166403c843b09c6133c406802b013101e603c83288057219423685b309fa22fa014c0bd07961624014864b0b4a11c4399815d03e100a62c480bd0052007c13f40298b1208e405e802706aa00a404e854903d100a61e583d70b12153c2b880bd0796058c0f680b1015200a422e83f880530f2c34640238512061a00bc017022a15c41a28188802f008c00281390986005a011c029004600ac07940f1868a176a00dc20d0036072c1e582ce80e742ac22d90b080db0484083830d081a046c81183171fdd01560028b72807f00fc037817900da0154217806f00e6103c6a480f105e21aa42ac8d4e81e30f6c6db80dd16b6310c2db8d4e80e725ac4b0855d0af21aa436d82f10c760f6c6db80dd077605241b6406d809a0154217803f00de3514207817912cd015602a803f00de22742bc86db0d4e1b640bc806d03ae1aa4113861b0af21b6c35386cd00860bc436c81d708f61ae4078840f16da3504433849700e503c635386cd00860bc423d86b904020eec38b896300e7022c117837100e501b66c4840f130d015601f806f02f201346c2840f130900fe01f805501e201b44b2840f1b0610bc177406d950e216443a806d05e21aa43d140f1886610b42038d4080ab00fc2ba8055034e044407883db0422) (ReplayFast.packedGroup 6 0x166c27b84bb0136001459c8b2b16b22d945a5807700e22c64189821b09fa0aa42b282311c3e009c23981270de205b40c786b912ba01ac1a88e5080ef020c27b805b000a2d640218b3916560aa42c6802f0b0a166c04d84bb029601da041c05b005e00145958a7f16b2137c021805b000a2ce4154802f0976085c165865f218639c403bc4cd16a9016e0ed802f03de016c03b8acd0086080c6514077805e07bc03b802f04e6020a03dc50100f5020e02d8e63042e067c23285bd172901de02d8043005e2acc0cf84cd04e6326c316814a80b7016c03b8cf9085a33da03bc05b086610bc68b405b80b601c6139802e80b7163401785850b3612ec021805b177e341467f81f31921016e02d817907e1016e02d842f0019016e247842f178608a401785ef00b625d40218c95055e04aa021c281005f13a40028077039e026c08080910db61a9c041815316b22d9439d804301221b6c353873b05e21b6486186e10b861ae42f5805b00e200bc25d408389d2073c04d810101221b6486186e10b861b6c35c86a700ee0c440d1808500de020c00a805b005e02ec25d8071193a1b2461d40718e7613f470a818300e1020e27481cf013602142ac8101092e024436d86a70db22b2439d847b05e2022c041408580de026c08080910db61a9c69d873b05e211ec0028311014218ec36c801515a2016c2ae8247188101de03b81cd013501de2748101000a0e141ee80850976132403b85f9025d021627480910db61a9c39d82f108f600141ee86e10b861b642478025010a005c02d855d011604ba042c085158a0adc55f40558c96038a01cc05500723664571819f012632f404c8da3042e36942328c568133137c01c8d9915c60634002849716e500e626c803881270a0402a818d0ce636440bf81ff02fa315c4bc803f1d2e290a01cc039031901a6280847904a202440c985b303821a8c86386e1020a0d5c2e1915904aa2c2c1bc80b900d10246048803f0af902462f582f10c96037400b85790a7214dc8f6809101262c0c24886ad06d2001400b82451511024e8f68091001a001472a8497089102468f68199001a02442178d04812315f48f68417086210bc51d910312e1021604d80251599020e5508005187e026c620895716550006000839080fb000410340798002024203ac001226d01ae00087ae80d300041f7406780020892032c0010441018e000820880970004896404980020a82023c001044500f60009132805f132408986d921861b6c3538005005e2d645b28b550e761ac417885eb00b6111c5a7402f805e16840cf806f007a2b1c2fc8aa0807b13d462e8397006209ac143402f862200145ac91ed0db61a9c31d81530d9a304461d402b93a633c2014c4cd16f5007e2068f311eda041c1868bee801f2dfc57984971b8500360078ddb001a138c691400f8052003c57b804d092e371a007c047001a348c188801f19ce15e436d86b90d4e1b640d181d5112a35746ea803f0e9a075c17a837104560042006c00d001e0a0c6ed402383420872007c00f1bb2249c0078dd9007a15f436d86a709aa371c5ce8d5c801f00340078251000a2e0c01184c31b8e00ac17b8d5c80470134292857506561392007c575005e011a006c00d1bb6011c00080051706263401180e101ce00346ed803d113a15ec36d86a7112a35741888b9d05ee39743aa819d1b9e088c26486bf1bb20ea40078205019a07ec1c38516804700346ed8005007a22742bd86db0d4e2e0c88e853d009a371c3978d5c801b003426682731b1e373c186898d007a05ac5fb400d800a2e0c01e84d91b8e00342ce8273099a2fdc6e7818b04522a340118af6801b36f41408cd309be37641d6800d042e2bdc00a86fa807b00f46e3804909b2376a024c03d008f01346e3403d8656123c01e898d082e10346ed85ef1b1d00f61388bf704a200bc0028b83099a373c23c803d15960bc41ea83db078203742d4403d9b9e1a943568369055500be0808dda80572fdc13a8ddb092e2bdc00b8d8f01063752014c0051705009e2b284448003000442a842f110d000600080270c261aec1d8873b05e2112c2be85eb007d009e00080270052019403388d123da1b6c326828f0fed00a6000802b0d76112c014402b805e197401e802b098622e201ec001004e00bc32e806500ce00f425e88b923da1b6c326828f0fe100f600080270592235c8f686db0c9a012a017c06900ce11fc27840278002009c014c5790002156403e8029000215644004029800215642ae8029057621e2013c027005e1b6c002803d10fe10bc426402f810a001436d864d068213545be4027804e00bc0248005008d012636d864d0682000401a804d0fe1011e00080350f5a0134000402f804e1b6c0178267007b1ae4309864d008e2d92017c0050db600bc01e8b650db61934023c3410fed00f600080670c06130c32e402f8c9a00141b087ac804f000401386db23da2092015c00100d2019c22991ec804f1934002803c800301240158027000100ae0158047005e00143b2402f808e00ac017806b0f1100be0238001005600bc032806300ea1c0407281570c0e43dc21282730ed101d6023802b005e09d43b484e3099a1e4426c87730cba0abc0fa8784808f00bc03a804700f2024c04c82730e090266017806300ea019c023807903be024c266865d0c4e)) (q (ReplayFast.packedGroup 6 0x43e4325842f1a8a225c4b3401b806a1dc2007c17700dd003613b80350e8100262168003800613640078071004e0024001801b001a00740bc8cc7075a137c667401d801a003c0048071004e007c66783a9194d00360078009001a0074667401f803e1374001401f806e00240078baf128232dc0838071004e103400184cd02ce0c34665400d801e0024664800d0106332a006c00d001e01c40138009011a05c43e38cb6801f0a040014009800a0024001800f09b22de2007c0050012000c01480090006137c5bf800d001e07d403b400f80120aa4597400980060a0c004800d0006003c01b8039005a007c25f8bef0a02015a01cc00f001207540068041000608a4157808300da04ac87e80dd0c9600e40e18042801f007400680090006003c01b84cd001200345f9807b17dd00b601b8bec8013011400d8015000609cc00480851b0601041648beb005a08a40954085801a00dc631844107d234d2022c009001a000c5758045012e0fa41398a92808b003432580dd0f522a9a004c04500122bb4001800d01062bbc00e8af300ee140423c8195159d020e26680028013011401b800900e3138c0014009804e002400184df004e003403882af17e62f440658bf080e3009c006807101062fcc5e88bf117be0ea42b1820a8107010411480830256362a041c229001a010400181f50256133436940718bde000a004c00d1b822fb46a98565055e002427a8dc309fa0daa004c00300360a7416485cd001203a2020c071008223e40cf8963000600744c48217016a01da038c083000501060ea896311f2000c26f801b130e0034001898909fa10cc4c18071006e261426b8735097e0102038c987131213f4001847b032a01da022c4d9000500de1398002803b137c001c00d003a02140018006801f01b43064003800614940078071001e0074042804d0d923322007c005001e007404886db0d4e000c022808f006e2d72047c00f003a024436d86a70e760bc423d86d90ab2022a022c00f003a024436d86a70006311401bce5d006d003e007801d0d923192008c6c91d1d003e0428ccc800700740268003001e00145bc400f803a00342ac80850006001c04886e10b861b6c35c800f000a2dfc0dc8b5c801f0604001c00f03aa0074042800701221b6c35c863b0d4e1b6400685590006333c4448dd11b860c4423d873b03460bc46ac8ad10d920bd41b8801105b1000e0228c65010a0074006804518422bf410d8c61001e00740068afd0ab2021400380910db2430c33a86e10b863854646817506f6075436d86b9062206740dc89c7107e000a022c01d001a1564042800701221b842e186db0d721b246648ccd0372329a007c01d010a003c0498045011e2adc578800d09fa0694553408f803a021424b8cc9011e3702049c00f003a02140028b3f16ca2a0c047c21715fa0032007c00f000a2dfa007c01d047e01340074085808a021400d808f02fa36ca047c045108e021600d817d000a1f9c747801d006a011400e80910db61a9c36c800d0ab221d404281b4808b013400e403789c2009a00ec00d003600dc00a8d8d0ac600145c08c69045600746e28dd308f6011431c814901ba1fd41ed83c105e218da022c01d1b8a00dc00d8dd308f600546c68563000a2e04634822b048e0f043fa81490c7e0d340eb4037800a2e04634822b1ab610cc401801d1b8a006c0a78af5033e00340bc896f048618e486186430a2600dc0228bf4806f159415a8d3f005e47ac2ca803704b90116047800d004e00145c0801d1b8a2bd40cf8c6909c2375c1358044811f356c00e8dc505ee00145c08af5033e1514634401d9ba6007426a8dd6803b023c261818d0036356c00a84db001a3634013801d064e0502047c01b15ea13546eb8c69001a374c0028b810456066c1548cd102fa200a022cb8119a2085c232401b80de0114141801a80db0abc31e401b803623ac21b8962803701bc00d401f97da13445f9401b808a01dc02d806b003628242668a4f09b2293400684df04e6294c04789da8037024c04c801b07ae192c1958121099a09cc1248e21003d006e04c80930656001409084cd00360464062801f84e6039426f84d900da003441a8bdf17de2fcc00f85cb06760232036cbed1b0a01b46df401b8ada09cc00d409980d62812049c27309be001458f806b167e2dfc26c84cd16f22dec006808f839206ca042c47b0b69020e26c898480ef138c013407198ce1354630406b8502016e0378044808736142688d8a805f158c15a86d4804f00bc01384ca805f13340174041826215342a187230062023c76c828105060b1c04a402787a2009c017800509be12ec1408b3902161792013c02f09be016c01384bb00821bc4353863b0292037401783db09b20bc4565809a804f010c550805b0ba601ac25d850104a2127c097829d004e00bc2e68131050218b476c405b80b601ac25d405b808600bc02d8a8f0266010c02d813d1541016e2808525093e009c017805b00e20a742c781311db209cc01782810c5901c6038885a80b700bc2cf859d025e04f4204404380b6010c01781db151a08ac1398b9480b7001403584bb0a02010c2b0802f16322cac02d826f1671016e10b8b5e8087016c0e8809b000a00bc712804280d7137c017405b805e070c0f7404385022ce2013c05b008616342c2802f0106) (ReplayFast.packedGroup 6 0x19349018245018e002c0148c5b12fa109c0d880c080270abc0094015803a009a003c06505fe0054032800700420594027849b0b1d008609b805b017e0004022802100b1010e02190a280cb00143bc8e8d009a166400f82e6808701cc21490468067000406c402780ca010c01980271eb501967ae908b0082424a021cf5f00864232031c39900c3000406a401180220252003c4d1000d00ae008802a80bf0044030405d80220e7202dc011013d0166641800680af004445240558022117a028c011016d013e2c08006809b15fc003404b8ada001a016c011005901260088cdc808b00440c2403f8022252201dc011168d00d60088c2a80530a0c003402580223fcc7ba9093024640b2011c0010045008600882f8803f09cc003401d89c6001a00cc4d9000d00461408006801f003c0088f5b00764232008c035008a3d7a007d0891eb20104843400d899a001a005c4df000f002c00380190002000c2178011001a0aa40074007803a001a005c01d0015003e2b186ff001e165a00cc0490041005e021803f1fde00a47f540138452159424940018026008400980010092016c88181fc8027192c26c856d0002138c141820d003217aa000c00109b2004c00b80f700b5005e0098001060a196a009c3cb07ae004c076805a802700042f582ff002a004c0d4401583a63a32009c025003d00060028273002e192c00080dd0bd60bc4001842f002a1b7c009404982fa01aa013c333004d0116198802680870cd40134041866e009a01fc33b004d00f602c802680770cf4013403985e6009a01ac32f004d00ce19f802680631034013402f861a009a014c2e301e100060008032804b000444d40218002200a00fc00110c1006e0008418802b000456c401380022da2008c0011a9900360008cb2801700046c0400798a2000602680030016001c04886d921861b6c3268001000a10bc6558c4916c200346b7400b84d602ec00f84db104e000600e801100de040404886db0d4e00042a982270466002c06f8b648017024436d863b0ff100060128015091e024400984630db61ae43538001029e15d4010803f00361cec27e81ab1b7239441bd800a80271b6486186db0d72000424785750042005401f802909fa004c6dc4029805232ba012c01b0c362dac04886db0d4e1cec1788c5301221b6c31d803a802b0094000806f002a00bc2648031196a329465691ed0db2430c6578003088e0a92018c031010100be012801119610096017802518a500be012802f1afe13242fc8d76805f00940028b6a804b0b248f686d921861b6c353848f0aea00040108025005211ec39d82f100de0644747855901161f9a014cd491ac619246264025a3da1b941c080251cea3132012d1ed0db2430c36d864d0c761a9c000873b05e201bc0c8802502a21324001854d07b214d406e8c4b02922d8a012cc4f001a2df200dcc4d195e1b246bd40139ca210740014001800200461358034801b171c592841f00050006008800d0002004c0124011892e0006000801d1569000600680110026006c04886e5070200340008b1121e6003400d80910db61934372838100022ac401e801100de18ec0a480290d4e00bc18881a3033a1e3c5888039008e1b842e1814f00ea010402180450a520e8c56d4045801a01bc04886db0c762ac40a480290f1e0c440d1819d0d4e00bc024862500ce457406e8b110c9a053c1c4850309fe0e1c58483930c2e133c0a1827101f6108c0f1864b15d1010e295807d0a59010601c878f045600f403a80490c4a019c8ae80630cd60a341458143038e10bc39d8b9b05f500f615382cc8073084c051402f81ba11f47208490805303840bc89008003006c04886e507020b44006801b01221b6c31d86d921860c44364819d155a1db40348aa90ab2068c353821b0426000489085930566141402584cf004e09c43aa836d00ea00a43ba4001803602443728381059a003400884630036024436d863b06221b24556821304361db42ac819d03461b842e186a705661644294800106f61a1c025827106da00a4122853d045e124403283730eaa0eba014c76d033a068c06e824101c20194325847d10262a9200dc01b113e3a6200dc5590abe2a72008c0110fd50036264800d0052000a006c00d009e006a014c42f00522b6c55181b70349003624786db0122138400640298036125c54f84c90bf22ae200dc0051caa00a400d84e10ab2009c17b81ae80371b24596401380de001472a801301222df437085c300d2006c013802f005202443728381055234cc00e8a80805f29ec59484a91659006e014801b003a2cb2014c01d1675006e04886e507020aa469984cf1509004e0bc812d16fa0eec01e8559003629e458a8013162d006e2ac8b7d003629ec0438b28803747b436c8643046200e40178a7d003600a201ecb3716922494593401b800610bc247800d221617ac3f682f10166006a01cc2af000607e432786f3105e10f2018c585052e07c403f81d5015a053402881f705920b4c162803100ba46dc1b285af247e0dd401e403786720d2c013402d803a3292014c10f03aa125c59e829b01f2017a00fc04d00190076217800280372b5424b8b62801b0034003400f888e000a006c00f001a00d4013801b082e0154044891e803700d40018449001a003c01a91110036122c06e80030db2))) (q (q (ReplayFast.packedGroup 4 0x410a00dc01b0d1e458c0108041211e40540618fe480433d8479380c31e21003e0068023000e003a002c02d1d1e2f846cb8681000a1a5a009d1250002004c010802b004e177c052402780020d1c013402b80264494000804d00560f542a685530b92003a015c0010042449408f8029023a009e86d80d680434494006846f0066035c1c68060802b0034027847500c60052009d125001a00740118026801700bc0188f6c800b001401080130a02002c01d40218002004c002802907760074157850100162dd40838031005e03bc09440138ac208a40108479009a00ac15787a50caa03fc1f482cd0876198490183c107ce0ff4009402b804211e411482510a02158401a8633240618e4322800b0056097401f80ff21fa449406e80d2806b0114010822904a21424280849f0782000401683d707aa0f141e380dd0bbe0bc40d0874b01ba11e42b08495003a068c0ce802f21fa014c31f8639008e0d5c2898621095e1dac279800b006900fe014800b007d011671280218a02008400c800b0091008628080450042012c15782290ac21e948758655094203fc1f4843b059a198490183c107f9011611485010016006401482af02562662010c00b00323672009c02d0ac2144428082af1c4a004c3d28655035a11e41148509059a0fa433081730c76) (ReplayFast.packedGroup 2 0x4008805d00060f6c1eb836301b6010c018802900a1003e006800500be008c000801100aa00cc0278475001e00a402e912500a200c400580251bfe005a007c00d0046001c01b4005a24a0004009801d001a1b4c002800d0066008c00a846f001e000c1ed83d706c6036c01080d30035008684890950852)) (q (ReplayFast.packedGroup 1 0x14011800100220154019805d000604dc0038051003200c4005803d00ae408c84d905320ca095c081803900f1000e002805f001e11bc1d0800d0046) (ReplayFast.packedGroup 0 0x7c004801d001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27183 : (runProg 6 (evenMask 217) (s27183,get4 s27183 0) p27183).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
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
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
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
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h64 h79 h80 h84 h92 h93 h102 h106 h108 h109 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u92 (R u84 Z1005 84) 92) 116)
  have u82 := (R u116 (R u92 (R u84 Z1011 84) 92) 116)
  have u88 := (R u116 (R u92 (R u84 Z1014 84) 92) 116)
  have u68 := (R u116 (R u92 (R u84 Z1016 84) 92) 116)
  have u42 := (R u106 Z2136 106)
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
  have good : Claims4 f s27183 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4419 u93 93) u127 127),(R Z7208 u82 82),(R u1 Z4 1)⟩,⟨(R u7 Z1145 7),(R (R Z4978 u93 93) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2240 u108 108),Z5494,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3446,(R Z5868 u127 127),Z3446,Z3446⟩⟩,⟨⟨Z294,(R Z4628 u109 109),(R (R Z7723 u88 88) u108 108),Z294⟩,⟨(R u92 (R u84 Z1438 84) 92),(R Z5197 u102 102),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R u57 Z2524 57),(R Z5579 u93 93),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3661,Z6284,Z3661,Z3661⟩⟩,⟨⟨Z496,(R Z4783 u127 127),Z496,Z496⟩,⟨(R u106 Z1752 106),Z5301,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2830,(R Z5660 u102 102),Z2830,Z2830⟩,⟨Z3983,(R Z6719 u68 68),Z3983,Z3983⟩⟩,⟨⟨(R u80 (R Z805 u79 79) 80),(R Z4875 u127 127),(R u80 (R Z805 u79 79) 80),(R u80 (R Z805 u79 79) 80)⟩,⟨(R u7 Z1992 7),(R Z5395 u109 109),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u116 (R u92 Z3115 92) 116),(R (R Z5752 u102 102) u127 127),(R u116 (R u92 Z3115 92) 116),(R u116 (R u92 Z3115 92) 116)⟩,⟨(R Z4224 u109 109),Z6889,(R Z4224 u109 109),(R Z4224 u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4465 u127 127),Z7273,(R u65 Z27 65)⟩,⟨Z1206,Z4997,Z1206,Z1206⟩,⟨(R u46 Z2300 46),(R (R Z5513 u93 93) u109 109),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3521,(R Z6012 u68 68),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z325 71),(R Z4660 u117 117),(R Z7812 u108 108),(R u71 Z325 71)⟩,⟨Z1553,(R Z5223 u93 93),Z1553,Z1553⟩,⟨Z2626,Z5596,Z2626,Z2626⟩,⟨Z3763,(R Z6428 u83 83),Z3763,Z3763⟩⟩,⟨⟨Z546,(R Z4809 u117 117),Z546,Z546⟩,⟨Z1813,Z5320,Z1813,Z1813⟩,⟨(R Z2876 u127 127),(R Z5685 u109 109),(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨Z4030,(R (R Z6750 u68 68) u82 82),Z4030,Z4030⟩⟩,⟨⟨Z883,(R Z4899 u117 117),Z883,Z883⟩,⟨Z2030,(R Z5426 u93 93),Z2030,Z2030⟩,⟨(R u126 Z3304 126),(R Z5807 u117 117),(R u126 Z3304 126),(R u126 Z3304 126)⟩,⟨(R Z4271 u102 102),Z6926,(R Z4271 u102 102),(R Z4271 u102 102)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4523 u102 102) u109 109),Z7337,(R u1 Z44 1)⟩,⟨Z1296,Z5023,Z1296,Z1296⟩,⟨Z2407,(R (R Z5531 u93 93) u127 127),Z2407,Z2407⟩,⟨Z3570,(R Z6120 u83 83),Z3570,Z3570⟩⟩,⟨⟨Z387,Z4698,Z387,Z387⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),Z5249,(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R u116 Z2695 116),Z5622,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3823,(R Z6508 u88 88),Z3823,Z3823⟩⟩,⟨⟨Z620,(R Z4830 u109 109),Z620,Z620⟩,⟨(R Z1839 u52 52),Z5346,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5717 u102 102) u109 109),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨Z4074,(R (R Z6799 u68 68) u82 82),Z4074,Z4074⟩⟩,⟨⟨Z1032,(R Z4941 u102 102),Z1032,Z1032⟩,⟨Z2083,Z5445,Z2083,Z2083⟩,⟨Z3333,(R (R Z5824 u109 109) u117 117),Z3333,Z3333⟩,⟨(R Z4338 u109 109),Z7044,(R Z4338 u109 109),(R Z4338 u109 109)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4548 u102 102),(R (R Z7608 u83 83) u108 108),(R Z166 u20 20)⟩,⟨(R u92 Z1370 92),(R Z5041 u127 127),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R Z5560 u93 93) u109 109),(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,⟨Z3615,Z6208,Z3615,Z3615⟩⟩,⟨⟨Z443,Z4735,Z443,Z443⟩,⟨(R u1 Z1672 1),Z5279,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z5642 u127 127),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,⟨Z3862,Z6632,Z3862,Z3862⟩⟩,⟨⟨Z686,(R Z4850 u102 102),Z686,Z686⟩,⟨(R (R (R Z1918 u102 102) u109 109) u117 117),(R Z5367 u102 102),(R (R (R Z1918 u102 102) u109 109) u117 117),(R (R (R Z1918 u102 102) u109 109) u117 117)⟩,⟨(R u57 Z3029 57),(R Z5733 u102 102),(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R Z4119 u127 127),(R Z6853 u68 68),(R Z4119 u127 127),(R Z4119 u127 127)⟩⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z4961,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2194,Z5474,Z2194,Z2194⟩,⟨Z3386,Z5841,Z3386,Z3386⟩,⟨(R Z4375 u93 93),(R Z7123 u88 88),(R Z4375 u93 93),(R Z4375 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4434,(R (R Z7223 u83 83) u108 108),(R u1 Z13 1)⟩,⟨(R u71 Z1169 71),(R Z4983 u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2249,(R Z5499 u117 117),Z2249,Z2249⟩,⟨Z3488,(R Z5872 u127 127),Z3488,Z3488⟩⟩,⟨⟨(R u7 Z304 7),(R Z4637 u109 109),(R Z7772 u108 108),(R u7 Z304 7)⟩,⟨Z1461,(R Z5207 u127 127),Z1461,Z1461⟩,⟨(R u121 Z2547 121),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3703,(R (R Z6360 u82 82) u88 88),Z3703,Z3703⟩⟩,⟨⟨Z514,Z4790,Z514,Z514⟩,⟨Z1765,(R Z5306 u127 127),Z1765,Z1765⟩,⟨Z2836,Z5673,Z2836,Z2836⟩,⟨(R Z3995 u93 93),(R (R Z6727 u68 68) u108 108),(R Z3995 u93 93),(R Z3995 u93 93)⟩⟩,⟨⟨(R u80 (R Z809 u79 79) 80),(R Z4880 u109 109),(R u80 (R Z809 u79 79) 80),(R u80 (R Z809 u79 79) 80)⟩,⟨(R u7 Z1997 7),Z5400,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3201 126),(R (R Z5792 u109 109) u117 117),(R u126 Z3201 126),(R u126 Z3201 126)⟩,⟨Z4243,(R Z6903 u82 82),Z4243,Z4243⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4478,(R Z7279 u108 108),(R u65 Z31 65)⟩,⟨(R u57 Z1239 57),(R Z5001 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2310,(R (R Z5517 u93 93) u117 117),Z2310,Z2310⟩,⟨Z3528,Z6036,Z3528,Z3528⟩⟩,⟨⟨(R u71 Z332 71),(R Z4670 u127 127),Z7826,(R u71 Z332 71)⟩,⟨Z1557,(R Z5230 u93 93),Z1557,Z1557⟩,⟨Z2633,(R Z5601 u102 102),Z2633,Z2633⟩,⟨Z3778,(R Z6448 u83 83),Z3778,Z3778⟩⟩,⟨⟨Z561,(R Z4814 u93 93),Z561,Z561⟩,⟨Z1817,(R Z5327 u93 93),Z1817,Z1817⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z5689 u117 117),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨(R Z4046 u127 127),(R Z6756 u68 68),(R Z4046 u127 127),(R Z4046 u127 127)⟩⟩,⟨⟨(R Z887 u20 20),(R Z4926 u102 102),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2042,Z5431,Z2042,Z2042⟩,⟨Z3317,(R Z5812 u117 117),Z3317,Z3317⟩,⟨Z4286,(R Z6971 u88 88),Z4286,Z4286⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4527 u102 102),(R Z7392 u108 108),(R u65 Z70 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5028 u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2415,(R (R Z5536 u93 93) u102 102),Z2415,Z2415⟩,⟨Z3579,Z6144,Z3579,Z3579⟩⟩,⟨⟨(R u1 Z398 1),(R Z4707 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1606,(R Z5254 u117 117),Z1606,Z1606⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z5626 u109 109),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3828,(R Z6524 u88 88),Z3828,Z3828⟩⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),Z4835,(R (R (R Z649 u79 79) u93 93) u109 109),(R (R (R Z649 u79 79) u93 93) u109 109)⟩,⟨(R u116 Z1856 116),(R Z5351 u127 127),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u121 Z2957 121),(R (R Z5721 u102 102) u117 117),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4091 u109 109),(R (R (R Z6814 u68 68) u83 83) u108 108),(R Z4091 u109 109),(R Z4091 u109 109)⟩⟩,⟨⟨Z1047,Z4946,Z1047,Z1047⟩,⟨(R Z2105 u42 42),(R Z5450 u117 117),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3341,(R (R Z5828 u109 109) u117 117),Z3341,Z3341⟩,⟨Z4345,Z7050,Z4345,Z4345⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4590 u109 109),(R (R Z7623 u83 83) u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u92 (R u84 Z1422 84) 92),(R Z5047 u117 117),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2459,(R (R Z5564 u93 93) u109 109),Z2459,Z2459⟩,⟨Z3620,Z6224,Z3620,Z3620⟩⟩,⟨⟨(R Z462 u42 42),Z4742,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u65 Z1695 65),(R Z5284 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2738,(R Z5647 u117 117),Z2738,Z2738⟩,⟨Z3868,Z6656,Z3868,Z3868⟩⟩,⟨⟨(R Z703 u110 110),(R Z4854 u102 102),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5371 u102 102),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u57 Z3033 57),(R (R Z5737 u102 102) u127 127),(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨Z4195,(R (R Z6859 u68 68) u108 108),Z4195,Z4195⟩⟩,⟨⟨(R (R Z1124 u82 82) u88 88),(R Z4965 u127 127),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2204,(R Z5480 u127 127),Z2204,Z2204⟩,⟨Z3413,(R Z5853 u117 117),Z3413,Z3413⟩,⟨(R (R Z4392 u93 93) u109 109),Z7147,(R (R Z4392 u93 93) u109 109),(R (R Z4392 u93 93) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4449,(R (R Z7244 u88 88) u108 108),(R u1 Z18 1)⟩,⟨Z1184,(R Z4987 u117 117),Z1184,Z1184⟩,⟨Z2259,(R Z5504 u117 117),Z2259,Z2259⟩,⟨Z3495,(R Z5968 u68 68),Z3495,Z3495⟩⟩,⟨⟨(R u7 Z314 7),(R Z4643 u109 109),(R Z7783 u108 108),(R u7 Z314 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5211 u102 102),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5587 u102 102),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3739,(R Z6380 u82 82),Z3739,Z3739⟩⟩,⟨⟨Z519,(R Z4799 u93 93),Z519,Z519⟩,⟨Z1782,(R Z5311 u127 127),Z1782,Z1782⟩,⟨Z2843,Z5677,Z2843,Z2843⟩,⟨Z4002,(R Z6739 u68 68),Z4002,Z4002⟩⟩,⟨⟨(R u1 Z823 1),(R Z4885 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2013 71),(R Z5407 u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3231,Z5797,Z3231,Z3231⟩,⟨(R Z4251 u127 127),(R Z6913 u108 108),(R Z4251 u127 127),(R Z4251 u127 127)⟩⟩⟩,⟨⟨⟨Z35,Z4490,Z7286,Z35⟩,⟨(R u57 Z1248 57),(R Z5006 u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R (R Z5521 u93 93) u102 102),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3545,Z6056,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z337 7),Z4683,(R Z7843 u108 108),(R u7 Z337 7)⟩,⟨Z1562,(R (R Z5234 u93 93) u127 127),Z1562,Z1562⟩,⟨(R u116 Z2640 116),(R Z5605 u102 102),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3786,Z6468,Z3786,Z3786⟩⟩,⟨⟨(R u80 Z573 80),(R Z4819 u93 93),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1822,(R Z5333 u93 93),Z1822,Z1822⟩,⟨(R u116 Z2916 116),(R Z5697 u127 127),(R u116 Z2916 116),(R u116 Z2916 116)⟩,⟨Z4059,(R (R Z6760 u68 68) u108 108),Z4059,Z4059⟩⟩,⟨⟨(R Z938 u20 20),Z4931,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2053,Z5436,Z2053,Z2053⟩,⟨Z3321,(R Z5816 u127 127),Z3321,Z3321⟩,⟨Z4303,Z7017,Z4303,Z4303⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4534 u102 102),(R Z7547 u82 82),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1341,(R (R Z5032 u109 109) u117 117),Z1341,Z1341⟩,⟨Z2425,(R (R Z5540 u93 93) u102 102),Z2425,Z2425⟩,⟨Z3594,Z6168,Z3594,Z3594⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4719 u117 117) u127 127),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5261 u102 102),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2703 116),(R Z5630 u109 109),(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3833,Z6580,Z3833,Z3833⟩⟩,⟨⟨Z657,Z4840,Z657,Z657⟩,⟨Z1874,Z5356,Z1874,Z1874⟩,⟨(R u121 Z2961 121),(R (R Z5725 u102 102) u109 109),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4099,(R Z6822 u68 68),Z4099,Z4099⟩⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R Z4952 u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u121 Z2125 121),(R (R Z5456 u102 102) u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3357,(R (R Z5832 u109 109) u117 117),Z3357,Z3357⟩,⟨(R Z4355 u117 117),(R Z7090 u82 82),(R Z4355 u117 117),(R Z4355 u117 117)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4603,Z7654,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u92 (R u84 Z1428 84) 92),(R Z5052 u117 117),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R u80 Z2490 80),(R (R Z5571 u93 93) u127 127),(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3641,Z6248,Z3641,Z3641⟩⟩,⟨⟨(R u106 Z479 106),(R Z4747 u117 117),(R u106 Z479 106),(R u106 Z479 106)⟩,⟨Z1712,(R (R Z5288 u109 109) u117 117),Z1712,Z1712⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z5651 u127 127),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3882,(R Z6676 u108 108),Z3882,Z3882⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4858 u102 102) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u46 Z1929 46),Z5384,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u121 Z3060 121),(R (R Z5743 u102 102) u117 117),(R u121 Z3060 121),(R u121 Z3060 121)⟩,⟨(R Z4200 u93 93),(R Z6868 u68 68),(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩,⟨⟨(R (R Z1128 u82 82) u88 88),(R Z4970 u93 93),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2212,(R (R Z5484 u109 109) u117 117),Z2212,Z2212⟩,⟨Z3425,(R (R Z5859 u117 117) u127 127),Z3425,Z3425⟩,⟨(R Z4399 u93 93),Z7155,(R Z4399 u93 93),(R Z4399 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4456 u117 117),Z7262,(R u65 Z22 65)⟩,⟨Z1198,Z4993,Z1198,Z1198⟩,⟨(R Z2265 u42 42),(R Z5508 u127 127),(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨Z3503,(R (R Z5988 u68 68) u88 88),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4647 u109 109) u127 127),Z7798,(R u71 Z318 71)⟩,⟨(R u126 Z1544 126),(R Z5218 u117 117),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u116 Z2589 116),Z5592,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3754,(R Z6404 u83 83),Z3754,Z3754⟩⟩,⟨⟨(R Z541 u79 79),Z4804,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1791,Z5315,Z1791,Z1791⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z5681 u109 109),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨(R Z4020 u109 109),(R (R Z6744 u68 68) u108 108),(R Z4020 u109 109),(R Z4020 u109 109)⟩⟩,⟨⟨(R u65 Z856 65),Z4891,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2021 71),(R Z5422 u93 93),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3235 u61 61) u64 64),Z5802,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,⟨Z4263,Z6920,Z4263,Z4263⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4506,(R (R Z7309 u82 82) u88 88),(R u1 Z39 1)⟩,⟨(R u121 Z1276 121),(R Z5010 u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u46 (R Z2370 u42 42) 46),(R Z5527 u93 93),(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,⟨Z3563,Z6092,Z3563,Z3563⟩⟩,⟨⟨(R u7 Z344 7),(R Z4691 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1569,Z5242,Z1569,Z1569⟩,⟨(R u116 Z2647 116),Z5618,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3803,Z6484,Z3803,Z3803⟩⟩,⟨⟨Z599,(R (R Z4825 u93 93) u127 127),Z599,Z599⟩,⟨Z1829,Z5340,Z1829,Z1829⟩,⟨(R u57 Z2941 57),(R Z5702 u117 117),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4067 u93 93),(R Z6774 u68 68),(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩,⟨⟨Z943,(R Z4936 u127 127),Z943,Z943⟩,⟨(R Z2078 u102 102),Z5440,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3325,(R Z5820 u109 109),Z3325,Z3325⟩,⟨Z4322,(R Z7033 u108 108),Z4322,Z4322⟩⟩⟩,⟨⟨⟨Z156,(R Z4543 u102 102),(R (R Z7563 u82 82) u108 108),Z156⟩,⟨Z1361,Z5037,Z1361,Z1361⟩,⟨(R (R Z2449 u79 79) u109 109),(R (R Z5555 u93 93) u117 117),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3610,Z6188,Z3610,Z3610⟩⟩,⟨⟨(R u65 Z428 65),(R Z4729 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1659,(R Z5266 u102 102),Z1659,Z1659⟩,⟨(R u116 (R u84 Z2707 84) 116),Z5638,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z3858,Z6600,Z3858,Z3858⟩⟩,⟨⟨(R u80 Z679 80),(R Z4845 u117 117),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1888,(R Z5362 u127 127),Z1888,Z1888⟩,⟨(R u57 Z3019 57),(R (R Z5729 u102 102) u109 109),(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨Z4113,(R Z6848 u68 68),Z4113,Z4113⟩⟩,⟨⟨Z1079,Z4957,Z1079,Z1079⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R Z5460 u102 102) u117 117),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3375,(R (R Z5836 u109 109) u127 127),Z3375,Z3375⟩,⟨Z4362,(R (R Z7103 u83 83) u108 108),Z4362,Z4362⟩⟩⟩,⟨⟨⟨Z269,(R Z4619 u127 127),(R (R Z7708 u88 88) u108 108),Z269⟩,⟨(R u92 Z1432 92),Z5193,(R u92 Z1432 92),(R u92 Z1432 92)⟩,⟨(R u57 Z2509 57),(R Z5575 u93 93),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3649,Z6268,Z3649,Z3649⟩⟩,⟨⟨(R u106 Z485 106),(R Z4776 u109 109),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨Z1728,Z5296,Z1728,Z1728⟩,⟨Z2825,(R Z5656 u102 102),Z2825,Z2825⟩,⟨Z3895,(R Z6700 u108 108),Z3895,Z3895⟩⟩,⟨⟨(R u80 Z797 80),Z4871,(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R u7 Z1984 7),(R Z5391 u109 109),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z5747 u102 102) u117 117),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨Z4218,(R Z6877 u68 68),Z4218,Z4218⟩⟩,⟨⟨(R u7 Z1137 7),(R Z4974 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2236 u108 108),Z5488,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3433,(R Z5864 u117 117),Z3433,Z3433⟩,⟨(R (R Z4408 u93 93) u117 117),Z7176,(R (R Z4408 u93 93) u117 117),(R (R Z4408 u93 93) u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4422,(R (R Z7211 u82 82) u108 108),(R u1 Z5 1)⟩,⟨(R u7 Z1146 7),Z4979,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2241,(R Z5495 u117 117),Z2241,Z2241⟩,⟨Z3447,(R Z5869 u117 117),Z3447,Z3447⟩⟩,⟨⟨(R Z295 u102 102),(R Z4630 u109 109),(R (R Z7727 u88 88) u108 108),(R Z295 u102 102)⟩,⟨(R u92 (R u84 Z1440 84) 92),(R Z5200 u109 109),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R u121 Z2535 121),(R (R Z5580 u93 93) u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3663,Z6292,Z3663,Z3663⟩⟩,⟨⟨Z497,Z4786,Z497,Z497⟩,⟨(R u106 Z1753 106),(R Z5302 u127 127),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2831,(R Z5661 u102 102),Z2831,Z2831⟩,⟨Z3984,(R (R Z6720 u68 68) u88 88),Z3984,Z3984⟩⟩,⟨⟨(R u80 (R Z806 u79 79) 80),(R Z4876 u109 109),(R u80 (R Z806 u79 79) 80),(R u80 (R Z806 u79 79) 80)⟩,⟨(R u7 Z1993 7),(R (R Z5396 u109 109) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3195 126),(R Z5789 u109 109),(R u126 Z3195 126),(R u126 Z3195 126)⟩,⟨Z4228,Z6892,Z4228,Z4228⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4466 u127 127),(R Z7274 u108 108),(R u65 Z28 65)⟩,⟨(R Z1207 u20 20),(R Z4998 u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u46 Z2302 46),(R Z5514 u93 93),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3522,(R (R Z6016 u68 68) u108 108),Z3522,Z3522⟩⟩,⟨⟨(R u71 Z326 71),Z4662,(R Z7819 u108 108),(R u71 Z326 71)⟩,⟨Z1554,(R (R Z5224 u93 93) u102 102),Z1554,Z1554⟩,⟨Z2629,(R Z5597 u127 127),Z2629,Z2629⟩,⟨Z3764,(R Z6432 u83 83),Z3764,Z3764⟩⟩,⟨⟨Z548,Z4811,Z548,Z548⟩,⟨Z1814,Z5321,Z1814,Z1814⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z5686 u109 109) u127 127),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R Z4036 u117 117),(R (R Z6751 u68 68) u83 83),(R Z4036 u117 117),(R Z4036 u117 117)⟩⟩,⟨⟨Z884,Z4901,Z884,Z884⟩,⟨Z2033,(R (R Z5427 u93 93) u117 117),Z2033,Z2033⟩,⟨(R u126 Z3305 126),Z5808,(R u126 Z3305 126),(R u126 Z3305 126)⟩,⟨Z4278,(R Z6928 u108 108),Z4278,Z4278⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4524 u102 102) u109 109),(R Z7366 u108 108),(R u1 Z45 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5024,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2409,(R (R Z5533 u93 93) u102 102),Z2409,Z2409⟩,⟨Z3572,Z6124,Z3572,Z3572⟩⟩,⟨⟨(R u1 Z389 1),Z4702,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z5250 u109 109),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z5623,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3824,(R Z6512 u88 88),Z3824,Z3824⟩⟩,⟨⟨Z621,Z4832,Z621,Z621⟩,⟨Z1845,Z5347,Z1845,Z1845⟩,⟨(R u121 Z2954 121),(R Z5718 u102 102),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4080 u102 102),(R (R (R Z6802 u68 68) u82 82) u108 108),(R Z4080 u102 102),(R Z4080 u102 102)⟩⟩,⟨⟨Z1038,Z4943,Z1038,Z1038⟩,⟨(R u57 Z2095 57),(R Z5446 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3335,(R Z5825 u109 109),Z3335,Z3335⟩,⟨(R Z4340 u109 109),Z7046,(R Z4340 u109 109),(R Z4340 u109 109)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4550 u102 102) u127 127),(R Z7613 u83 83),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u92 Z1373 92),Z5042,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z2454,(R (R Z5561 u93 93) u109 109),Z2454,Z2454⟩,⟨Z3616,Z6212,Z3616,Z3616⟩⟩,⟨⟨Z446,(R Z4737 u93 93),Z446,Z446⟩,⟨(R u65 Z1689 65),Z5280,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z5643 u117 117),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,⟨Z3863,Z6636,Z3863,Z3863⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z4851 u102 102) u109 109),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z5368 u102 102),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u57 Z3030 57),(R (R Z5734 u102 102) u117 117),(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R Z4120 u127 127),(R Z6855 u68 68),(R Z4120 u127 127),(R Z4120 u127 127)⟩⟩,⟨⟨Z1110,(R Z4962 u117 117),Z1110,Z1110⟩,⟨Z2196,Z5475,Z2196,Z2196⟩,⟨Z3388,(R Z5842 u127 127),Z3388,Z3388⟩,⟨(R Z4387 u93 93),(R (R Z7124 u88 88) u108 108),(R Z4387 u93 93),(R Z4387 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4438 u109 109),(R Z7224 u83 83),(R u1 Z15 1)⟩,⟨(R u71 Z1171 71),Z4984,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2250,Z5501,Z2250,Z2250⟩,⟨Z3489,(R Z5956 u68 68),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z305 7),(R Z4638 u109 109),Z7777,(R u7 Z305 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5208 u93 93),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2548 121),(R Z5584 u93 93),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3716,(R Z6368 u82 82),Z3716,Z3716⟩⟩,⟨⟨Z515,(R Z4791 u109 109),Z515,Z515⟩,⟨Z1768,(R Z5308 u117 117),Z1768,Z1768⟩,⟨Z2837,Z5674,Z2837,Z2837⟩,⟨(R Z3996 u93 93),(R Z6730 u68 68),(R Z3996 u93 93),(R Z3996 u93 93)⟩⟩,⟨⟨Z811,(R Z4881 u109 109),Z811,Z811⟩,⟨(R u71 Z2007 71),(R Z5402 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3203 126),(R Z5793 u109 109),(R u126 Z3203 126),(R u126 Z3203 126)⟩,⟨Z4246,Z6905,Z4246,Z4246⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4482 u109 109),Z7282,(R u65 Z32 65)⟩,⟨(R u57 Z1242 57),(R Z5003 u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2321 u61 61),(R Z5518 u93 93),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3530,Z6040,Z3530,Z3530⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4674,(R Z7827 u108 108),(R (R u71 Z333 71) u79 79)⟩,⟨Z1558,(R (R Z5231 u93 93) u117 117),Z1558,Z1558⟩,⟨(R Z2634 u52 52),(R Z5602 u102 102),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3780,(R Z6452 u88 88),Z3780,Z3780⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R (R Z4815 u93 93) u102 102),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1818,(R Z5328 u93 93),Z1818,Z1818⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z5691,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨(R Z4047 u127 127),(R Z6757 u68 68),(R Z4047 u127 127),(R Z4047 u127 127)⟩⟩,⟨⟨(R Z890 u20 20),Z4928,(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z2044,(R Z5432 u102 102),Z2044,Z2044⟩,⟨Z3318,(R (R Z5813 u117 117) u127 127),Z3318,Z3318⟩,⟨Z4287,Z6973,Z4287,Z4287⟩⟩⟩,⟨⟨⟨Z88,(R Z4530 u102 102),(R (R Z7489 u82 82) u83 83),Z88⟩,⟨(R u92 Z1317 92),(R Z5029 u109 109),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2417,(R (R Z5537 u93 93) u102 102),Z2417,Z2417⟩,⟨Z3589,Z6148,Z3589,Z3589⟩⟩,⟨⟨(R u1 Z401 1),(R Z4714 u117 117),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5256,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2700 116),(R Z5627 u109 109),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3829,(R Z6532 u88 88),Z3829,Z3829⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z4836,(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R (R Z1866 u68 68) u108 108),(R Z5352 u102 102),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u121 Z2958 121),(R Z5722 u102 102),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4092 u109 109),(R (R Z6815 u68 68) u83 83),(R Z4092 u109 109),(R Z4092 u109 109)⟩⟩,⟨⟨Z1049,Z4949,Z1049,Z1049⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5452,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3351,(R Z5829 u109 109),Z3351,Z3351⟩,⟨Z4346,Z7052,Z4346,Z4346⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4594,(R (R Z7627 u83 83) u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u92 (R u84 Z1425 84) 92),Z5048,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R (R Z2479 u16 16) u64 64),(R (R (R Z5565 u93 93) u109 109) u127 127),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3632,Z6232,Z3632,Z3632⟩⟩,⟨⟨(R u106 Z470 106),(R Z4743 u109 109),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u65 Z1698 65),(R Z5285 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5648 u117 117),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3875,(R Z6660 u108 108),Z3875,Z3875⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4855 u102 102) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1925,(R (R Z5372 u102 102) u127 127),Z1925,Z1925⟩,⟨(R u57 Z3034 57),(R Z5738 u102 102),(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨Z4196,(R Z6864 u68 68),Z4196,Z4196⟩⟩,⟨⟨(R (R Z1125 u82 82) u88 88),(R Z4966 u93 93),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2206,(R Z5481 u109 109),Z2206,Z2206⟩,⟨Z3417,Z5854,Z3417,Z3417⟩,⟨(R Z4394 u93 93),(R Z7148 u108 108),(R Z4394 u93 93),(R Z4394 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4450,(R Z7247 u88 88),(R u65 Z19 65)⟩,⟨Z1191,Z4988,Z1191,Z1191⟩,⟨Z2260,(R (R Z5505 u117 117) u127 127),Z2260,Z2260⟩,⟨Z3498,(R (R Z5976 u68 68) u82 82),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z315 7),(R Z4644 u109 109),(R Z7787 u108 108),(R u7 Z315 7)⟩,⟨(R u126 Z1539 126),(R Z5214 u109 109),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z5589,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3742,(R Z6384 u82 82),Z3742,Z3742⟩⟩,⟨⟨Z529,Z4800,Z529,Z529⟩,⟨Z1787,(R Z5312 u127 127),Z1787,Z1787⟩,⟨Z2848,Z5678,Z2848,Z2848⟩,⟨Z4004,(R Z6740 u68 68),Z4004,Z4004⟩⟩,⟨⟨(R u1 Z825 1),Z4887,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u71 Z2016 71),(R (R Z5414 u117 117) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z5798 u117 117),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,⟨(R Z4252 u127 127),Z6916,(R Z4252 u127 127),(R Z4252 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4494,(R Z7287 u108 108),(R u1 Z36 1)⟩,⟨(R u121 Z1265 121),(R Z5007 u102 102),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5523 u93 93),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3546,(R Z6060 u88 88),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z338 7),Z4686,(R Z7845 u108 108),(R u7 Z338 7)⟩,⟨Z1563,Z5235,Z1563,Z1563⟩,⟨(R u116 Z2642 116),(R Z5606 u102 102),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3787,Z6472,Z3787,Z3787⟩⟩,⟨⟨(R u92 Z575 92),(R Z4821 u93 93),(R u92 Z575 92),(R u92 Z575 92)⟩,⟨Z1823,(R (R Z5336 u93 93) u117 117),Z1823,Z1823⟩,⟨(R u116 Z2921 116),(R Z5698 u117 117),(R u116 Z2921 116),(R u116 Z2921 116)⟩,⟨Z4060,(R Z6761 u68 68),Z4060,Z4060⟩⟩,⟨⟨(R Z940 u20 20),Z4932,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2055,Z5437,Z2055,Z2055⟩,⟨Z3322,(R Z5817 u109 109),Z3322,Z3322⟩,⟨Z4306,(R Z7018 u108 108),Z4306,Z4306⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4535 u102 102),(R (R Z7548 u82 82) u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1352,(R Z5033 u109 109),Z1352,Z1352⟩,⟨Z2426,(R (R (R Z5541 u93 93) u102 102) u127 127),Z2426,Z2426⟩,⟨Z3595,Z6172,Z3595,Z3595⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4720 u117 117) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u92 (R u80 Z1638 80) 92),(R Z5262 u102 102),(R u92 (R u80 Z1638 80) 92),(R u92 (R u80 Z1638 80) 92)⟩,⟨(R u116 Z2704 116),(R (R Z5631 u109 109) u127 127),(R u116 Z2704 116),(R u116 Z2704 116)⟩,⟨Z3835,Z6584,Z3835,Z3835⟩⟩,⟨⟨(R u46 Z659 46),(R Z4841 u109 109),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1876,Z5357,Z1876,Z1876⟩,⟨(R u121 Z2963 121),(R (R Z5726 u102 102) u109 109),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4102,(R (R Z6825 u68 68) u108 108),Z4102,Z4102⟩⟩,⟨⟨(R (R Z1075 u93 93) u117 117),Z4953,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u106 Z2171 106),(R Z5457 u102 102),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3359,(R (R Z5833 u109 109) u117 117),Z3359,Z3359⟩,⟨(R Z4356 u117 117),(R (R Z7091 u82 82) u108 108),(R Z4356 u117 117),(R Z4356 u117 117)⟩⟩⟩,⟨⟨⟨Z247,Z4610,(R Z7656 u108 108),Z247⟩,⟨(R u92 (R u84 Z1429 84) 92),(R (R Z5053 u117 117) u127 127),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R u80 Z2500 80),(R Z5572 u93 93),(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3642,(R Z6252 u88 88),Z3642,Z3642⟩⟩,⟨⟨(R u106 Z481 106),Z4768,(R u106 Z481 106),(R u106 Z481 106)⟩,⟨Z1715,(R Z5289 u109 109),Z1715,Z1715⟩,⟨(R u126 Z2809 126),(R Z5652 u127 127),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3883,Z6680,Z3883,Z3883⟩⟩,⟨⟨(R u7 Z723 7),(R Z4868 u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u46 Z1935 46),Z5385,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R Z3069 u127 127),(R Z5744 u102 102),(R Z3069 u127 127),(R Z3069 u127 127)⟩,⟨Z4207,(R (R Z6870 u68 68) u108 108),Z4207,Z4207⟩⟩,⟨⟨Z1129,(R (R Z4971 u93 93) u109 109),Z1129,Z1129⟩,⟨Z2213,(R Z5485 u109 109),Z2213,Z2213⟩,⟨Z3427,Z5860,Z3427,Z3427⟩,⟨(R Z4402 u93 93),(R Z7163 u108 108),(R Z4402 u93 93),(R Z4402 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4458,Z7265,(R u65 Z23 65)⟩,⟨Z1202,(R Z4994 u109 109),Z1202,Z1202⟩,⟨(R u46 Z2296 46),(R Z5509 u93 93),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3505,(R Z5996 u68 68),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4648 u109 109) u127 127),(R Z7799 u108 108),(R u71 Z319 71)⟩,⟨(R u126 Z1545 126),Z5220,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u116 Z2598 116),Z5593,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3756,(R (R Z6408 u83 83) u88 88),Z3756,Z3756⟩⟩,⟨⟨Z543,(R Z4805 u109 109),Z543,Z543⟩,⟨Z1799,(R Z5316 u102 102),Z1799,Z1799⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z5682 u109 109),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨Z4022,(R Z6745 u68 68),Z4022,Z4022⟩⟩,⟨⟨(R (R Z859 u82 82) u83 83),Z4892,(R (R Z859 u82 82) u83 83),(R (R Z859 u82 82) u83 83)⟩,⟨(R u71 Z2022 71),(R (R Z5423 u93 93) u109 109),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3301 126),(R Z5803 u117 117),(R u126 Z3301 126),(R u126 Z3301 126)⟩,⟨Z4266,(R Z6921 u88 88),Z4266,Z4266⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4510 u127 127),(R Z7320 u83 83),(R u1 Z40 1)⟩,⟨(R u121 Z1277 121),(R (R Z5011 u102 102) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2401,(R (R Z5528 u93 93) u117 117),Z2401,Z2401⟩,⟨Z3564,Z6100,Z3564,Z3564⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4694 u117 117),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1574,Z5245,Z1574,Z1574⟩,⟨(R Z2665 u83 83),Z5619,(R Z2665 u83 83),(R Z2665 u83 83)⟩,⟨Z3805,Z6492,Z3805,Z3805⟩⟩,⟨⟨Z602,Z4826,Z602,Z602⟩,⟨Z1831,(R Z5341 u102 102),Z1831,Z1831⟩,⟨(R u57 Z2945 57),(R (R Z5704 u117 117) u127 127),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4068 u93 93),(R (R Z6775 u68 68) u108 108),(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩,⟨⟨Z1023,Z4937,Z1023,Z1023⟩,⟨(R Z2079 u102 102),Z5441,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z3326,(R Z5821 u109 109),Z3326,Z3326⟩,⟨(R Z4326 u102 102),Z7037,(R Z4326 u102 102),(R Z4326 u102 102)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4544 u102 102),(R (R Z7567 u83 83) u88 88),(R Z162 u20 20)⟩,⟨(R Z1363 u28 28),(R Z5038 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),(R Z5556 u93 93),(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3611,(R Z6192 u88 88),Z3611,Z3611⟩⟩,⟨⟨(R u65 Z431 65),(R Z4730 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u1 Z1663 1),(R (R Z5267 u102 102) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z5639 u117 117),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,⟨Z3859,(R Z6616 u108 108),Z3859,Z3859⟩⟩,⟨⟨(R u80 Z680 80),Z4846,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1893,(R Z5364 u102 102),Z1893,Z1893⟩,⟨(R u57 Z3020 57),(R (R Z5730 u102 102) u109 109),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨Z4114,(R Z6849 u68 68),Z4114,Z4114⟩⟩,⟨⟨Z1082,(R Z4958 u109 109),Z1082,Z1082⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R Z5461 u102 102),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨Z3382,(R (R Z5837 u109 109) u127 127),Z3382,Z3382⟩,⟨(R Z4367 u127 127),(R Z7107 u88 88),(R Z4367 u127 127),(R Z4367 u127 127)⟩⟩⟩,⟨⟨⟨Z270,(R Z4622 u109 109),(R Z7713 u88 88),Z270⟩,⟨(R u92 (R u84 Z1434 84) 92),(R Z5194 u93 93),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R u57 Z2512 57),(R (R Z5576 u93 93) u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3651,Z6272,Z3651,Z3651⟩⟩,⟨⟨(R u106 Z486 106),Z4778,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R Z1734 u42 42),(R Z5297 u127 127),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2826,(R Z5657 u102 102),Z2826,Z2826⟩,⟨Z3915,Z6708,Z3915,Z3915⟩⟩,⟨⟨(R u80 Z799 80),(R Z4872 u117 117),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u7 Z1986 7),(R Z5392 u109 109),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z5749 u102 102) u117 117) u127 127),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨Z4219,(R (R Z6878 u68 68) u108 108),Z4219,Z4219⟩⟩,⟨⟨(R u7 Z1139 7),(R (R Z4975 u93 93) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2237 u108 108),(R Z5490 u117 117),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3437,(R (R Z5865 u117 117) u127 127),Z3437,Z3437⟩,⟨(R Z4411 u93 93),(R Z7184 u108 108),(R Z4411 u93 93),(R Z4411 u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4426 u102 102),(R Z7214 u82 82),(R u1 Z6 1)⟩,⟨(R u7 Z1148 7),(R Z4980 u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2247,Z5496,Z2247,Z2247⟩,⟨Z3449,(R (R Z5870 u117 117) u127 127),Z3449,Z3449⟩⟩,⟨⟨(R Z296 u102 102),(R Z4631 u109 109),(R (R Z7729 u88 88) u108 108),(R Z296 u102 102)⟩,⟨(R u92 Z1443 92),Z5203,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u121 Z2541 121),(R (R Z5581 u93 93) u117 117),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3665,(R (R Z6352 u82 82) u83 83),Z3665,Z3665⟩⟩,⟨⟨Z499,Z4787,Z499,Z499⟩,⟨(R u106 Z1758 106),(R Z5303 u117 117),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2833,(R (R Z5662 u102 102) u127 127),Z2833,Z2833⟩,⟨Z3991,(R Z6724 u68 68),Z3991,Z3991⟩⟩,⟨⟨(R u80 (R Z807 u79 79) 80),(R Z4877 u109 109),(R u80 (R Z807 u79 79) 80),(R u80 (R Z807 u79 79) 80)⟩,⟨(R u7 Z1995 7),Z5397,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3197 126),(R Z5790 u109 109),(R u126 Z3197 126),(R u126 Z3197 126)⟩,⟨Z4231,Z6896,Z4231,Z4231⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4467 u127 127),Z7275,(R u65 Z29 65)⟩,⟨(R Z1208 u20 20),Z4999,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u46 Z2304 46),(R Z5515 u93 93),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3524,(R Z6020 u68 68),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z328 71),Z4666,(R Z7823 u108 108),(R u71 Z328 71)⟩,⟨Z1555,(R Z5226 u93 93),Z1555,Z1555⟩,⟨Z2631,(R Z5599 u102 102),Z2631,Z2631⟩,⟨Z3775,(R (R Z6436 u83 83) u108 108),Z3775,Z3775⟩⟩,⟨⟨Z550,(R Z4812 u127 127),Z550,Z550⟩,⟨Z1815,(R Z5323 u117 117),Z1815,Z1815⟩,⟨Z2878,Z5687,Z2878,Z2878⟩,⟨Z4039,(R (R Z6753 u68 68) u88 88),Z4039,Z4039⟩⟩,⟨⟨(R Z885 u20 20),(R Z4903 u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z2036,(R Z5428 u93 93),Z2036,Z2036⟩,⟨(R u126 Z3306 126),(R Z5810 u127 127),(R u126 Z3306 126),(R u126 Z3306 126)⟩,⟨(R Z4284 u109 109),Z6931,(R Z4284 u109 109),(R Z4284 u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4525 u102 102),Z7370,(R u65 Z66 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5025 u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2412,(R (R (R Z5534 u93 93) u102 102) u109 109),Z2412,Z2412⟩,⟨Z3574,(R Z6128 u88 88),Z3574,Z3574⟩⟩,⟨⟨(R u1 Z392 1),Z4704,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1604 u79 79) u127 127),Z5251,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u116 Z2697 116),(R Z5624 u127 127),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3826,(R Z6516 u88 88),Z3826,Z3826⟩⟩,⟨⟨Z623,Z4833,Z623,Z623⟩,⟨(R u116 Z1847 116),(R Z5348 u117 117),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u121 Z2955 121),(R Z5719 u102 102),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4086,(R (R Z6805 u68 68) u82 82),Z4086,Z4086⟩⟩,⟨⟨Z1044,(R Z4944 u109 109),Z1044,Z1044⟩,⟨(R u57 Z2097 57),Z5447,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3337,(R Z5826 u109 109),Z3337,Z3337⟩,⟨Z4342,Z7047,Z4342,Z4342⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4552 u102 102) u127 127),(R (R Z7614 u83 83) u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1393 u83 83),Z5044,(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨(R u46 Z2455 46),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3617,Z6216,Z3617,Z3617⟩⟩,⟨⟨Z452,Z4739,Z452,Z452⟩,⟨(R u65 Z1692 65),(R Z5281 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2713 116),Z5645,(R u116 Z2713 116),(R u116 Z2713 116)⟩,⟨Z3864,Z6644,Z3864,Z3864⟩⟩,⟨⟨(R u80 Z690 80),(R Z4852 u102 102),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R Z5369 u102 102) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R u57 Z3031 57),(R Z5735 u102 102),(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨Z4191,(R Z6856 u68 68),Z4191,Z4191⟩⟩,⟨⟨Z1112,Z4963,Z1112,Z1112⟩,⟨Z2198,Z5476,Z2198,Z2198⟩,⟨Z3390,(R Z5843 u117 117),Z3390,Z3390⟩,⟨(R Z4388 u93 93),Z7138,(R Z4388 u93 93),(R Z4388 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4442,(R Z7226 u83 83),(R u1 Z16 1)⟩,⟨(R u71 Z1175 71),Z4985,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2251,(R Z5502 u127 127),Z2251,Z2251⟩,⟨Z3491,(R Z5960 u68 68),Z3491,Z3491⟩⟩,⟨⟨(R u7 Z308 7),(R Z4640 u109 109),(R Z7778 u108 108),(R u7 Z308 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5209,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2556 u117 117),(R (R Z5585 u93 93) u127 127),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3719,(R Z6372 u82 82),Z3719,Z3719⟩⟩,⟨⟨Z517,Z4792,Z517,Z517⟩,⟨Z1773,(R (R Z5309 u117 117) u127 127),Z1773,Z1773⟩,⟨Z2839,Z5675,Z2839,Z2839⟩,⟨Z3998,(R Z6731 u68 68),Z3998,Z3998⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4882 u109 109) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u71 Z2010 71),Z5403,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3208 126),(R Z5794 u109 109),(R u126 Z3208 126),(R u126 Z3208 126)⟩,⟨Z4248,(R Z6906 u88 88),Z4248,Z4248⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4486,(R Z7283 u108 108),(R u65 Z33 65)⟩,⟨(R u57 Z1244 57),(R (R Z5004 u102 102) u109 109),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5519 u93 93),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3531,(R Z6048 u82 82),Z3531,Z3531⟩⟩,⟨⟨Z334,(R Z4679 u117 117),(R Z7829 u108 108),Z334⟩,⟨Z1559,(R Z5232 u93 93),Z1559,Z1559⟩,⟨(R Z2635 u52 52),(R Z5603 u102 102),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3783,Z6460,Z3783,Z3783⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R Z4817 u93 93),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨Z1819,(R (R Z5329 u93 93) u102 102),Z1819,Z1819⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z5692 u127 127),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨Z4055,(R Z6758 u68 68),Z4055,Z4055⟩⟩,⟨⟨Z932,(R Z4929 u109 109),Z932,Z932⟩,⟨Z2047,Z5434,Z2047,Z2047⟩,⟨Z3319,Z5814,Z3319,Z3319⟩,⟨Z4291,Z6976,Z4291,Z4291⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4531 u102 102),(R Z7503 u82 82),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u92 Z1326 92),(R Z5030 u109 109),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨Z2418,(R (R (R Z5538 u93 93) u102 102) u117 117),Z2418,Z2418⟩,⟨Z3591,Z6152,Z3591,Z3591⟩⟩,⟨⟨(R u1 Z402 1),(R Z4716 u117 117),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5257 u127 127),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R (R Z5628 u109 109) u117 117),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3830,Z6572,Z3830,Z3830⟩⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),(R Z4837 u127 127),(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨Z1871,Z5354,Z1871,Z1871⟩,⟨(R u121 Z2959 121),(R Z5723 u102 102),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z4093,(R (R Z6817 u68 68) u83 83),Z4093,Z4093⟩⟩,⟨⟨(R Z1072 u117 117),Z4950,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5453 u127 127),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3352,(R Z5830 u109 109),Z3352,Z3352⟩,⟨Z4350,(R Z7057 u88 88),Z4350,Z4350⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4598,(R (R Z7629 u83 83) u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u92 Z1426 92),(R Z5050 u127 127),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨Z2488,(R (R Z5568 u93 93) u117 117),Z2488,Z2488⟩,⟨Z3635,(R Z6240 u82 82),Z3635,Z3635⟩⟩,⟨⟨(R u106 Z473 106),Z4745,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u65 Z1700 65),(R Z5286 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z5649 u117 117) u127 127),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3880,Z6664,Z3880,Z3880⟩⟩,⟨⟨(R u7 Z719 7),(R Z4856 u102 102),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u46 Z1926 46),(R Z5382 u109 109),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u121 Z3047 121),(R Z5741 u102 102),(R u121 Z3047 121),(R u121 Z3047 121)⟩,⟨(R Z4197 u93 93),(R (R Z6865 u68 68) u108 108),(R Z4197 u93 93),(R Z4197 u93 93)⟩⟩,⟨⟨(R Z1126 u88 88),(R Z4967 u93 93),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2207,(R Z5482 u109 109),Z2207,Z2207⟩,⟨Z3422,Z5855,Z3422,Z3422⟩,⟨(R Z4396 u93 93),Z7153,(R Z4396 u93 93),(R Z4396 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4453 u117 117),Z7258,(R u65 Z20 65)⟩,⟨Z1196,(R Z4990 u127 127),Z1196,Z1196⟩,⟨Z2261,Z5506,Z2261,Z2261⟩,⟨Z3500,(R (R Z5980 u68 68) u83 83),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4645 u109 109) u127 127),(R Z7791 u108 108),(R u7 Z316 7)⟩,⟨(R u126 Z1541 126),Z5215,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z5590 u109 109),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3750,(R Z6392 u82 82),Z3750,Z3750⟩⟩,⟨⟨Z535,Z4801,Z535,Z535⟩,⟨Z1788,(R Z5313 u93 93),Z1788,Z1788⟩,⟨Z2850,(R Z5679 u127 127),Z2850,Z2850⟩,⟨Z4014,(R Z6741 u68 68),Z4014,Z4014⟩⟩,⟨⟨(R u1 Z827 1),Z4889,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u71 Z2018 71),(R Z5419 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3233 u61 61) u64 64),Z5800,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,⟨Z4256,(R Z6918 u82 82),Z4256,Z4256⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4498 u117 117),(R Z7289 u108 108),(R u1 Z37 1)⟩,⟨(R u121 Z1270 121),(R (R Z5008 u102 102) u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5525 u93 93),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3547,Z6068,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z340 7),Z4688,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1566,(R Z5236 u102 102),Z1566,Z1566⟩,⟨(R u116 Z2644 116),(R (R Z5607 u102 102) u127 127),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3789,Z6476,Z3789,Z3789⟩⟩,⟨⟨(R u92 (R u80 Z578 80) 92),(R (R Z4822 u93 93) u117 117),(R u92 (R u80 Z578 80) 92),(R u92 (R u80 Z578 80) 92)⟩,⟨Z1825,(R Z5338 u93 93),Z1825,Z1825⟩,⟨(R Z2928 u88 88),Z5699,(R Z2928 u88 88),(R Z2928 u88 88)⟩,⟨Z4062,(R Z6763 u68 68),Z4062,Z4062⟩⟩,⟨⟨(R Z941 u20 20),Z4934,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2061,Z5438,Z2061,Z2061⟩,⟨Z3323,(R Z5818 u109 109),Z3323,Z3323⟩,⟨(R Z4311 u127 127),(R Z7027 u108 108),(R Z4311 u127 127),(R Z4311 u127 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4539 u102 102) u117 117),(R (R Z7557 u82 82) u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1355,(R Z5034 u109 109),Z1355,Z1355⟩,⟨Z2427,(R (R Z5551 u93 93) u109 109),Z2427,Z2427⟩,⟨Z3596,(R Z6180 u82 82),Z3596,Z3596⟩⟩,⟨⟨(R u65 Z418 65),Z4722,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u92 (R u80 Z1644 80) 92),(R Z5263 u102 102),(R u92 (R u80 Z1644 80) 92),(R u92 (R u80 Z1644 80) 92)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z5636,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z3837,(R Z6588 u108 108),Z3837,Z3837⟩⟩,⟨⟨(R u46 Z670 46),Z4842,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1879,Z5358,Z1879,Z1879⟩,⟨(R (R u121 Z2964 121) u122 122),(R (R Z5727 u102 102) u109 109),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,⟨(R Z4108 u117 117),(R (R (R Z6835 u68 68) u88 88) u108 108),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩,⟨⟨Z1076,Z4954,Z1076,Z1076⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R Z5458 u102 102),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨Z3372,(R (R (R Z5834 u109 109) u117 117) u127 127),Z3372,Z3372⟩,⟨Z4358,(R Z7100 u83 83),Z4358,Z4358⟩⟩⟩,⟨⟨⟨Z267,Z4614,(R Z7704 u88 88),Z267⟩,⟨(R u92 Z1430 92),Z5054,(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R (R Z2501 u108 108) u110 110),(R (R Z5573 u93 93) u117 117),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3645,Z6260,Z3645,Z3645⟩⟩,⟨⟨(R u106 Z482 106),Z4772,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1718,(R Z5290 u109 109),Z1718,Z1718⟩,⟨(R u126 Z2813 126),(R Z5654 u102 102),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3884,Z6688,Z3884,Z3884⟩⟩,⟨⟨(R u7 Z725 7),Z4869,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1977,Z5387,Z1977,Z1977⟩,⟨Z3071,(R Z5745 u102 102),Z3071,Z3071⟩,⟨(R Z4210 u102 102),(R (R Z6874 u68 68) u108 108),(R Z4210 u102 102),(R Z4210 u102 102)⟩⟩,⟨⟨(R u7 Z1132 7),(R Z4972 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2214,(R Z5486 u109 109),Z2214,Z2214⟩,⟨Z3428,(R Z5862 u127 127),Z3428,Z3428⟩,⟨(R (R Z4406 u93 93) u117 117),(R Z7167 u108 108),(R (R Z4406 u93 93) u117 117),(R (R Z4406 u93 93) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4459,(R Z7268 u108 108),(R u65 Z25 65)⟩,⟨(R Z1203 u20 20),Z4995,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u46 Z2297 46),(R (R Z5510 u93 93) u102 102),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3517,(R Z6004 u68 68),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z321 71),Z4650,Z7800,(R u71 Z321 71)⟩,⟨(R u126 Z1546 126),(R Z5221 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2611 u82 82) u122 122),(R Z5594 u117 117),(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩,⟨Z3757,(R Z6416 u83 83),Z3757,Z3757⟩⟩,⟨⟨(R Z544 u79 79),Z4806,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1805,Z5318,Z1805,Z1805⟩,⟨(R Z2874 u117 117),(R (R Z5683 u109 109) u117 117),(R Z2874 u117 117),(R Z2874 u117 117)⟩,⟨Z4024,(R Z6747 u68 68),Z4024,Z4024⟩⟩,⟨⟨Z873,(R Z4893 u127 127),Z873,Z873⟩,⟨(R u71 Z2023 71),(R Z5424 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3302 126),Z5804,(R u126 Z3302 126),(R u126 Z3302 126)⟩,⟨Z4267,Z6924,Z4267,Z4267⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4518 u102 102),(R Z7332 u88 88),(R u1 Z41 1)⟩,⟨(R Z1282 u93 93),(R Z5021 u109 109),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2402,(R Z5529 u93 93),Z2402,Z2402⟩,⟨Z3566,Z6104,Z3566,Z3566⟩⟩,⟨⟨(R u71 Z364 71),(R Z4695 u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1579,(R Z5246 u127 127),Z1579,Z1579⟩,⟨(R u116 Z2693 116),Z5620,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3806,(R Z6500 u88 88),Z3806,Z3806⟩⟩,⟨⟨Z609,(R Z4827 u102 102),Z609,Z609⟩,⟨Z1833,Z5343,Z1833,Z1833⟩,⟨(R u57 Z2946 57),(R Z5706 u127 127),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4070,(R (R Z6794 u68 68) u82 82),Z4070,Z4070⟩⟩,⟨⟨Z1025,(R Z4938 u93 93),Z1025,Z1025⟩,⟨(R Z2080 u102 102),(R Z5442 u127 127),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z3327,(R (R Z5822 u109 109) u127 127),Z3327,Z3327⟩,⟨(R Z4328 u102 102),(R Z7040 u83 83),(R Z4328 u102 102),(R Z4328 u102 102)⟩⟩⟩,⟨⟨⟨Z163,(R Z4546 u102 102),(R Z7604 u83 83),Z163⟩,⟨(R Z1364 u28 28),Z5039,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R Z5558 u93 93) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,⟨Z3613,Z6200,Z3613,Z3613⟩⟩,⟨⟨Z440,(R Z4731 u127 127),Z440,Z440⟩,⟨(R u1 Z1666 1),(R Z5277 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2709 116),Z5640,(R u116 Z2709 116),(R u116 Z2709 116)⟩,⟨Z3860,Z6620,Z3860,Z3860⟩⟩,⟨⟨(R u80 Z681 80),Z4847,(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1894,(R (R Z5365 u102 102) u109 109),Z1894,Z1894⟩,⟨(R u57 Z3021 57),(R (R (R Z5731 u102 102) u109 109) u127 127),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨Z4115,(R Z6851 u68 68),Z4115,Z4115⟩⟩,⟨⟨Z1088,Z4959,Z1088,Z1088⟩,⟨Z2189,(R (R Z5463 u102 102) u127 127),Z2189,Z2189⟩,⟨Z3384,Z5838,Z3384,Z3384⟩,⟨(R Z4371 u93 93),(R Z7119 u88 88),(R Z4371 u93 93),(R Z4371 u93 93)⟩⟩⟩,⟨⟨⟨Z287,(R Z4623 u109 109),(R (R Z7714 u88 88) u108 108),Z287⟩,⟨(R u92 (R u84 Z1435 84) 92),Z5195,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R u57 Z2515 57),(R (R Z5577 u93 93) u117 117),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3656,Z6276,Z3656,Z3656⟩⟩,⟨⟨Z487,(R Z4780 u117 117),Z487,Z487⟩,⟨(R u106 Z1740 106),(R Z5299 u117 117),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2827,(R Z5658 u102 102),Z2827,Z2827⟩,⟨Z3939,(R Z6714 u68 68),Z3939,Z3939⟩⟩,⟨⟨(R u80 Z800 80),Z4873,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u7 Z1987 7),(R (R Z5393 u109 109) u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z5750 u102 102),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨Z4220,(R (R Z6880 u68 68) u108 108),Z4220,Z4220⟩⟩,⟨⟨(R u7 Z1141 7),(R Z4976 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2238 u108 108),Z5492,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3443,Z5866,Z3443,Z3443⟩,⟨(R Z4414 u93 93),(R Z7203 u82 82),(R Z4414 u93 93),(R Z4414 u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4427 u102 102),(R Z7220 u83 83),(R u1 Z7 1)⟩,⟨(R u7 Z1149 7),Z4982,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2248,(R Z5498 u127 127),Z2248,Z2248⟩,⟨Z3454,(R (R Z5871 u117 117) u127 127),Z3454,Z3454⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4635 u109 109) u117 117),Z7769,(R Z298 u102 102)⟩,⟨Z1458,(R Z5204 u117 117),Z1458,Z1458⟩,⟨(R u121 Z2542 121),(R (R Z5582 u93 93) u117 117),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3689,(R Z6356 u82 82),Z3689,Z3689⟩⟩,⟨⟨Z503,(R Z4788 u102 102),Z503,Z503⟩,⟨(R Z1761 u102 102),Z5305,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2834,(R Z5672 u109 109),Z2834,Z2834⟩,⟨Z3992,(R Z6726 u68 68),Z3992,Z3992⟩⟩,⟨⟨(R u80 (R Z808 u79 79) 80),(R (R Z4879 u109 109) u117 117),(R u80 (R Z808 u79 79) 80),(R u80 (R Z808 u79 79) 80)⟩,⟨(R u7 Z1996 7),Z5398,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3199 126),(R Z5791 u109 109),(R u126 Z3199 126),(R u126 Z3199 126)⟩,⟨(R Z4240 u117 117),(R Z6897 u108 108),(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4470 u102 102),Z7277,(R u65 Z30 65)⟩,⟨Z1235,Z5000,Z1235,Z1235⟩,⟨Z2308,(R Z5516 u93 93),Z2308,Z2308⟩,⟨Z3527,(R Z6028 u68 68),Z3527,Z3527⟩⟩,⟨⟨(R u71 Z329 71),Z4668,Z7824,(R u71 Z329 71)⟩,⟨Z1556,(R (R Z5227 u93 93) u109 109),Z1556,Z1556⟩,⟨Z2632,(R (R Z5600 u102 102) u109 109),Z2632,Z2632⟩,⟨Z3776,(R Z6440 u83 83),Z3776,Z3776⟩⟩,⟨⟨Z555,(R Z4813 u93 93),Z555,Z555⟩,⟨Z1816,(R Z5326 u127 127),Z1816,Z1816⟩,⟨Z2888,Z5688,Z2888,Z2888⟩,⟨Z4042,(R Z6755 u68 68),Z4042,Z4042⟩⟩,⟨⟨(R Z886 u20 20),Z4925,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z2041,(R Z5429 u93 93),Z2041,Z2041⟩,⟨(R Z3315 u127 127),(R Z5811 u117 117),(R Z3315 u127 127),(R Z3315 u127 127)⟩,⟨Z4285,(R Z6959 u83 83),Z4285,Z4285⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4526 u102 102),(R Z7379 u108 108),(R u65 Z68 65)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5026,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2413,(R (R Z5535 u93 93) u102 102),Z2413,Z2413⟩,⟨Z3575,Z6136,Z3575,Z3575⟩⟩,⟨⟨(R u1 Z396 1),(R Z4706 u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),Z5253,(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R u116 Z2698 116),(R Z5625 u109 109),(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3827,(R (R Z6520 u88 88) u108 108),Z3827,Z3827⟩⟩,⟨⟨Z625,(R Z4834 u117 117),Z625,Z625⟩,⟨(R u116 Z1850 116),Z5349,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u121 Z2956 121),(R Z5720 u102 102),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4087,(R (R Z6811 u68 68) u83 83),Z4087,Z4087⟩⟩,⟨⟨Z1046,Z4945,Z1046,Z1046⟩,⟨(R u57 Z2099 57),Z5448,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3339,(R (R Z5827 u109 109) u127 127),Z3339,Z3339⟩,⟨Z4344,(R Z7049 u108 108),Z4344,Z4344⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4589 u109 109),(R Z7615 u83 83),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u92 Z1421 92),Z5045,(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨(R u46 Z2456 46),(R (R Z5563 u93 93) u109 109),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3619,(R Z6220 u108 108),Z3619,Z3619⟩⟩,⟨⟨Z454,(R Z4740 u102 102),Z454,Z454⟩,⟨(R u65 Z1694 65),Z5283,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2735,(R Z5646 u127 127),Z2735,Z2735⟩,⟨Z3866,Z6652,Z3866,Z3866⟩⟩,⟨⟨(R u80 Z692 80),(R Z4853 u102 102),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R Z5370 u102 102),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R u57 Z3032 57),(R Z5736 u102 102),(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨Z4192,(R Z6858 u68 68),Z4192,Z4192⟩⟩,⟨⟨(R (R Z1123 u82 82) u88 88),Z4964,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2202,(R Z5477 u117 117),Z2202,Z2202⟩,⟨Z3412,(R (R Z5849 u117 117) u127 127),Z3412,Z3412⟩,⟨(R (R Z4390 u93 93) u109 109),(R Z7141 u108 108),(R (R Z4390 u93 93) u109 109),(R (R Z4390 u93 93) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4447,(R Z7227 u88 88),(R u1 Z17 1)⟩,⟨(R (R Z1177 u83 83) u88 88),Z4986,(R (R Z1177 u83 83) u88 88),(R (R Z1177 u83 83) u88 88)⟩,⟨Z2252,(R Z5503 u117 117),Z2252,Z2252⟩,⟨Z3493,(R Z5964 u68 68),Z3493,Z3493⟩⟩,⟨⟨(R u7 Z311 7),(R Z4642 u109 109),Z7779,(R u7 Z311 7)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5210,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2560,(R (R Z5586 u93 93) u127 127),Z2560,Z2560⟩,⟨Z3725,(R Z6376 u82 82),Z3725,Z3725⟩⟩,⟨⟨Z518,Z4796,Z518,Z518⟩,⟨Z1779,Z5310,Z1779,Z1779⟩,⟨Z2842,(R Z5676 u117 117),Z2842,Z2842⟩,⟨Z3999,(R (R Z6735 u68 68) u83 83),Z3999,Z3999⟩⟩,⟨⟨(R u1 Z817 1),Z4883,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u71 Z2012 71),Z5405,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),(R (R Z5795 u109 109) u127 127),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩,⟨(R Z4249 u127 127),Z6910,(R Z4249 u127 127),(R Z4249 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4488,Z7284,(R u65 Z34 65)⟩,⟨(R u57 Z1245 57),(R Z5005 u102 102),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R (R Z5520 u93 93) u127 127),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3534,(R Z6052 u83 83),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z335 7),Z4682,(R Z7837 u108 108),(R u7 Z335 7)⟩,⟨Z1560,(R Z5233 u93 93),Z1560,Z1560⟩,⟨(R Z2637 u52 52),(R (R Z5604 u102 102) u117 117),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3784,Z6464,Z3784,Z3784⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R Z4818 u93 93) u109 109),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1820,(R (R Z5332 u93 93) u109 109),Z1820,Z1820⟩,⟨(R u116 Z2910 116),Z5696,(R u116 Z2910 116),(R u116 Z2910 116)⟩,⟨Z4056,(R Z6759 u68 68),Z4056,Z4056⟩⟩,⟨⟨Z935,Z4930,Z935,Z935⟩,⟨Z2052,(R Z5435 u109 109),Z2052,Z2052⟩,⟨Z3320,(R Z5815 u127 127),Z3320,Z3320⟩,⟨(R Z4300 u117 117),(R Z6983 u88 88),(R Z4300 u117 117),(R Z4300 u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4532 u102 102),(R Z7538 u82 82),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1339 u82 82) u122 122),(R Z5031 u109 109),(R (R Z1339 u82 82) u122 122),(R (R Z1339 u82 82) u122 122)⟩,⟨Z2423,(R (R Z5539 u93 93) u102 102),Z2423,Z2423⟩,⟨Z3593,Z6160,Z3593,Z3593⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4718 u117 117) u127 127),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R Z5260 u102 102) u109 109),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z5629 u109 109),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,⟨Z3832,Z6576,Z3832,Z3832⟩⟩,⟨⟨Z652,(R Z4838 u102 102),Z652,Z652⟩,⟨Z1873,(R Z5355 u109 109),Z1873,Z1873⟩,⟨(R u121 Z2960 121),(R (R Z5724 u102 102) u127 127),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z4095,(R (R Z6818 u68 68) u88 88),Z4095,Z4095⟩⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R Z4951 u127 127),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5455 u102 102),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3353,(R (R Z5831 u109 109) u127 127),Z3353,Z3353⟩,⟨(R Z4354 u117 117),(R Z7083 u82 82),(R Z4354 u117 117),(R Z4354 u117 117)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4602,(R Z7634 u88 88),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u92 Z1427 92),(R Z5051 u117 117),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u80 Z2489 80),(R Z5570 u93 93),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3639,(R Z6244 u83 83),Z3639,Z3639⟩⟩,⟨⟨(R u106 Z476 106),Z4746,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u65 Z1701 65),(R Z5287 u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2743 u54 54) u61 61),Z5650,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3881,Z6672,Z3881,Z3881⟩⟩,⟨⟨(R u7 Z720 7),(R Z4857 u102 102),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1928,Z5383,Z1928,Z1928⟩,⟨(R u121 Z3058 121),(R (R Z5742 u102 102) u127 127),(R u121 Z3058 121),(R u121 Z3058 121)⟩,⟨(R Z4199 u93 93),(R Z6866 u68 68),(R Z4199 u93 93),(R Z4199 u93 93)⟩⟩,⟨⟨(R Z1127 u82 82),(R (R Z4968 u93 93) u102 102),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2210,(R Z5483 u109 109),Z2210,Z2210⟩,⟨Z3424,(R Z5857 u117 117),Z3424,Z3424⟩,⟨(R Z4398 u93 93),(R Z7154 u108 108),(R Z4398 u93 93),(R Z4398 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4455 u117 117),(R Z7261 u108 108),(R u65 Z21 65)⟩,⟨Z1197,(R Z4991 u102 102),Z1197,Z1197⟩,⟨Z2262,(R Z5507 u127 127),Z2262,Z2262⟩,⟨Z3501,(R Z5984 u68 68),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4646 u109 109) u127 127),(R Z7793 u108 108),(R u7 Z317 7)⟩,⟨(R u126 Z1542 126),Z5216,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z5591,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3752,(R Z6400 u82 82),Z3752,Z3752⟩⟩,⟨⟨(R Z540 u79 79),(R Z4802 u102 102),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1790,Z5314,Z1790,Z1790⟩,⟨Z2851,(R Z5680 u109 109),Z2851,Z2851⟩,⟨(R Z4017 u109 109),(R Z6743 u68 68),(R Z4017 u109 109),(R Z4017 u109 109)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4890 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2019 71),(R (R Z5420 u93 93) u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z5801 u127 127),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,⟨(R Z4260 u93 93),(R Z6919 u83 83),(R Z4260 u93 93),(R Z4260 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4502,(R Z7308 u82 82),(R u1 Z38 1)⟩,⟨(R u121 Z1271 121),(R Z5009 u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5526 u93 93),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3550,Z6080,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z341 7),(R Z4690 u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1568,(R Z5239 u109 109),Z1568,Z1568⟩,⟨(R u116 Z2645 116),(R Z5617 u109 109),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3801,(R Z6480 u108 108),Z3801,Z3801⟩⟩,⟨⟨(R u92 (R u80 Z584 80) 92),(R Z4824 u93 93),(R u92 (R u80 Z584 80) 92),(R u92 (R u80 Z584 80) 92)⟩,⟨Z1827,(R (R Z5339 u93 93) u127 127),Z1827,Z1827⟩,⟨(R u57 Z2939 57),(R Z5701 u127 127),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4064,(R Z6772 u68 68),Z4064,Z4064⟩⟩,⟨⟨(R Z942 u20 20),Z4935,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2074,(R Z5439 u117 117),Z2074,Z2074⟩,⟨Z3324,(R (R Z5819 u109 109) u117 117),Z3324,Z3324⟩,⟨(R Z4316 u93 93),(R Z7031 u108 108),(R Z4316 u93 93),(R Z4316 u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4542 u102 102),(R (R Z7561 u82 82) u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1358,Z5036,Z1358,Z1358⟩,⟨Z2432,(R Z5554 u93 93),Z2432,Z2432⟩,⟨Z3608,(R Z6184 u83 83),Z3608,Z3608⟩⟩,⟨⟨(R u65 Z424 65),(R Z4727 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u92 (R u80 Z1651 80) 92),(R (R Z5264 u102 102) u117 117),(R u92 (R u80 Z1651 80) 92),(R u92 (R u80 Z1651 80) 92)⟩,⟨(R u116 Z2706 116),(R Z5637 u127 127),(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3854,Z6592,Z3854,Z3854⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),Z4843,(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨Z1885,Z5361,Z1885,Z1885⟩,⟨Z3018,(R (R (R Z5728 u102 102) u109 109) u117 117),Z3018,Z3018⟩,⟨Z4111,(R (R Z6838 u68 68) u88 88),Z4111,Z4111⟩⟩,⟨⟨Z1077,(R Z4955 u102 102),Z1077,Z1077⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R Z5459 u102 102),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨Z3373,(R Z5835 u109 109),Z3373,Z3373⟩,⟨Z4359,(R Z7102 u83 83),Z4359,Z4359⟩⟩⟩,⟨⟨⟨Z268,(R Z4618 u127 127),(R Z7705 u88 88),Z268⟩,⟨(R u92 (R u84 Z1431 84) 92),(R Z5056 u127 127),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨Z2507,(R Z5574 u93 93),Z2507,Z2507⟩,⟨Z3647,Z6264,Z3647,Z3647⟩⟩,⟨⟨(R u106 Z484 106),Z4775,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1724,(R (R Z5291 u109 109) u127 127),Z1724,Z1724⟩,⟨(R u126 Z2816 126),(R (R Z5655 u102 102) u109 109),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3886,(R Z6692 u108 108),Z3886,Z3886⟩⟩,⟨⟨(R u80 Z796 80),Z4870,(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R u7 Z1981 7),(R Z5390 u109 109),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z5746 u102 102) u127 127),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨(R Z4211 u102 102),(R Z6875 u68 68),(R Z4211 u102 102),(R Z4211 u102 102)⟩⟩,⟨⟨(R u7 Z1135 7),(R Z4973 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2233,(R (R Z5487 u109 109) u127 127),Z2233,Z2233⟩,⟨Z3430,(R Z5863 u117 117),Z3430,Z3430⟩,⟨(R (R Z4407 u93 93) u117 117),(R Z7169 u108 108),(R (R Z4407 u93 93) u117 117),(R (R Z4407 u93 93) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4462,Z7271,(R u65 Z26 65)⟩,⟨(R Z1205 u20 20),Z4996,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u46 Z2299 46),(R Z5512 u93 93),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3519,(R Z6008 u68 68),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z322 71),Z4654,(R Z7808 u108 108),(R u71 Z322 71)⟩,⟨(R Z1547 u93 93),(R Z5222 u93 93),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2613,Z5595,Z2613,Z2613⟩,⟨Z3762,(R Z6424 u83 83),Z3762,Z3762⟩⟩,⟨⟨(R Z545 u79 79),Z4807,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1808,(R Z5319 u109 109),Z1808,Z1808⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z5684 u109 109),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,⟨Z4027,(R Z6748 u68 68),Z4027,Z4027⟩⟩,⟨⟨Z882,(R Z4894 u117 117),Z882,Z882⟩,⟨Z2024,(R Z5425 u93 93),Z2024,Z2024⟩,⟨(R u126 Z3303 126),(R Z5806 u127 127),(R u126 Z3303 126),(R u126 Z3303 126)⟩,⟨(R Z4270 u102 102),Z6925,(R Z4270 u102 102),(R Z4270 u102 102)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4521 u102 102) u109 109),Z7334,(R u1 Z43 1)⟩,⟨Z1288,Z5022,Z1288,Z1288⟩,⟨Z2404,(R Z5530 u93 93),Z2404,Z2404⟩,⟨Z3568,Z6108,Z3568,Z3568⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4696 u117 117),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R (R Z1600 u79 79) u93 93),(R Z5247 u102 102),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R u116 Z2694 116),(R Z5621 u117 117),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3821,(R Z6504 u88 88),Z3821,Z3821⟩⟩,⟨⟨Z615,Z4829,Z615,Z615⟩,⟨Z1836,(R Z5344 u109 109),Z1836,Z1836⟩,⟨(R u57 Z2947 57),(R Z5707 u127 127),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4071,(R (R (R Z6795 u68 68) u82 82) u88 88),Z4071,Z4071⟩⟩,⟨⟨Z1028,Z4939,Z1028,Z1028⟩,⟨Z2081,(R Z5443 u102 102),Z2081,Z2081⟩,⟨Z3328,(R Z5823 u109 109),Z3328,Z3328⟩,⟨Z4334,Z7041,Z4334,Z4334⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4547 u102 102),(R Z7605 u83 83),(R Z164 u20 20)⟩,⟨(R Z1365 u28 28),Z5040,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2452 u79 79) u127 127),(R (R Z5559 u93 93) u109 109),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3614,Z6204,Z3614,Z3614⟩⟩,⟨⟨Z441,(R Z4732 u127 127),Z441,Z441⟩,⟨(R u1 Z1668 1),Z5278,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z5641,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z3861,Z6628,Z3861,Z3861⟩⟩,⟨⟨Z683,(R Z4848 u127 127),Z683,Z683⟩,⟨Z1897,(R Z5366 u102 102),Z1897,Z1897⟩,⟨(R u57 Z3022 57),(R Z5732 u102 102),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨Z4116,(R (R Z6852 u68 68) u108 108),Z4116,Z4116⟩⟩,⟨⟨(R (R Z1100 u30 30) u54 54),Z4960,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2191,(R Z5473 u109 109),Z2191,Z2191⟩,⟨Z3385,(R Z5839 u117 117),Z3385,Z3385⟩,⟨(R Z4374 u93 93),(R Z7121 u88 88),(R Z4374 u93 93),(R Z4374 u93 93)⟩⟩⟩,⟨⟨⟨Z290,(R Z4627 u109 109),(R Z7715 u88 88),Z290⟩,⟨(R u92 (R u84 Z1437 84) 92),Z5196,(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R u57 Z2518 57),(R Z5578 u93 93),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3658,(R Z6280 u108 108),Z3658,Z3658⟩⟩,⟨⟨Z493,Z4782,Z493,Z493⟩,⟨(R u106 Z1746 106),Z5300,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2828,(R (R Z5659 u102 102) u117 117),Z2828,Z2828⟩,⟨Z3947,(R (R Z6717 u68 68) u82 82),Z3947,Z3947⟩⟩,⟨⟨(R u80 Z803 80),Z4874,(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R u7 Z1990 7),(R Z5394 u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u116 (R u92 Z3106 92) 116),(R (R Z5751 u102 102) u127 127),(R u116 (R u92 Z3106 92) 116),(R u116 (R u92 Z3106 92) 116)⟩,⟨(R Z4223 u109 109),Z6885,(R Z4223 u109 109),(R Z4223 u109 109)⟩⟩,⟨⟨(R u7 Z1143 7),(R Z4977 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2239 u108 108),(R Z5493 u127 127),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3445,(R Z5867 u127 127),Z3445,Z3445⟩,⟨(R Z4416 u93 93),(R (R Z7204 u82 82) u88 88),(R Z4416 u93 93),(R Z4416 u93 93)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27183 ok27183)
