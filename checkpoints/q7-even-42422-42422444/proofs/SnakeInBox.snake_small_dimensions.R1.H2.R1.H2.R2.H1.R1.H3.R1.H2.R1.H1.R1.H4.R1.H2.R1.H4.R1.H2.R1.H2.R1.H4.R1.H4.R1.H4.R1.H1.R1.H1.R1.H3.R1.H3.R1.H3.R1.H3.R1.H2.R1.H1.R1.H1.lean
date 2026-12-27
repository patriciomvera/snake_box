import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s39092 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391811) (lf 8191246172719034187814) (lf 57349)) (node (lf 55528894341157) (lf 105558753935384) (lf 55528894341157) (lf 55528894341157)) (node (lf 42336097181763) (lf 1080983764853276748) (lf 42336097181763) (lf 42336097181763)) (node (lf 15504007335) (lf 7453205258689818394636) (lf 15504007335) (lf 15504007335))) (node (node (lf 1188989884648439812) (lf 3473779) (lf 7674737355146901635140) (lf 1188989884648439812)) (node (lf 26941055082509) (lf 1053928081825824796) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921869) (lf 134702523662358) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175194319) (lf 7674593213570546450452) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013723795) (lf 1116978478823964700) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 1035926877187293236) (lf 1466419) (lf 1466419)) (node (lf 5704933445) (lf 6493884492663606050824) (lf 5704933445) (lf 5704933445)) (node (lf 25233924214) (lf 7305703369191469744150) (lf 25233924214) (lf 25233924214))) (node (node (lf 1946378253) (lf 131950455947340) (lf 1946378253) (lf 1946378253)) (node (lf 12953559221) (lf 5637734458) (lf 12953559221) (lf 12953559221)) (node (lf 12913148743045081579550) (lf 7674638242969750470664) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3195157) (lf 7453277327278972731424) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1204357) (lf 3293515) (lf 7674737340853250474026) (lf 1204357)) (node (lf 1368103) (lf 1035947767908483096) (lf 1368103) (lf 1368103)) (node (lf 125357547602052) (lf 1026940568519524436) (lf 125357547602052) (lf 125357547602052)) (node (lf 1892581) (lf 891813890684928012) (lf 1892581) (lf 1892581))) (node (node (lf 9887797121271134789642) (lf 100064618266635) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 8707709974640019669132) (lf 9150566931048665137180) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449731143) (lf 134702523777060) (lf 7449731143) (lf 7449731143)) (node (lf 16175194321) (lf 936849887495585812) (lf 16175194321) (lf 16175194321))) (node (node (lf 99516339626117) (lf 963869285364187188) (lf 99516339626117) (lf 99516339626117)) (node (lf 101716973740181) (lf 1008905279020630068) (lf 101716973740181) (lf 101716973740181)) (node (lf 16577650887) (lf 7305577260705321746440) (lf 16577650887) (lf 16577650887)) (node (lf 16040845503) (lf 8781532967083465801750) (lf 16040845503) (lf 16040845503))) (node (node (lf 846764701413228684) (lf 1008923973604081750) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 106115691372719) (lf 981890277923455040) (lf 106115691372719) (lf 106115691372719)) (node (lf 17248821471) (lf 7674737322161552801800) (lf 17248821471) (lf 17248821471)) (node (lf 3178785) (lf 8191264183819008819232) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2483101701) (lf 3277151) (lf 8191237171017337569328) (lf 2483101701)) (node (lf 12416508041) (lf 810733699934355484) (lf 12416508041) (lf 12416508041)) (node (lf 118211393151171) (lf 9150666047623862812768) (lf 118211393151171) (lf 118211393151171)) (node (lf 130307900137643) (lf 828744804740546580) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1433745) (lf 9060286488) (lf 1433745) (lf 1433745)) (node (lf 16040468655) (lf 94563637608492) (lf 16040468655) (lf 16040468655)) (node (lf 53331750412361) (lf 1103492971191943216) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023669) (lf 6272586621870053474326) (lf 2023669) (lf 2023669))) (node (node (lf 84023517546408279781031942) (lf 9328820282) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015777091763) (lf 1026920777309962294) (lf 105015777091763) (lf 105015777091763)) (node (lf 1794139) (lf 5903651732698609958920) (lf 1794139) (lf 1794139)) (node (lf 3162371) (lf 6272631660065350516762) (lf 3162371) (lf 3162371))) (node (node (lf 53330676293661) (lf 774704900767711256) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115557171377) (lf 123151745384520) (lf 106115557171377) (lf 106115557171377)) (node (lf 15369789635) (lf 7010429357724455305228) (lf 15369789635) (lf 15369789635)) (node (lf 3244331) (lf 936849888569327652) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221666949) (lf 3391851) (lf 936857586492899398) (lf 13221666949)) (node (lf 58827831877675) (lf 981870486714007580) (lf 58827831877675) (lf 58827831877675)) (node (lf 1663051) (lf 1103469879031496716) (lf 1663051) (lf 1663051)) (node (lf 1080994218402152620) (lf 828750302298767380) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 14027071633) (lf 774704907143184412) (lf 14027071633) (lf 14027071633)) (node (lf 106114751783085) (lf 1116987273641623596) (lf 106114751783085) (lf 106114751783085)) (node (lf 1080987069898670224) (lf 1103503967650562116) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8121147479) (lf 6272631657866327261206) (lf 8121147479) (lf 8121147479))) (node (node (lf 50031738740763) (lf 117653516124167) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115288719541) (lf 1035927976699134006) (lf 106115288719541) (lf 106115288719541)) (node (lf 745549) (lf 7453223270889304653832) (lf 745549) (lf 745549)) (node (lf 3260681) (lf 7453340374375221149722) (lf 3260681) (lf 3260681))) (node (node (lf 2885984291) (lf 98961147199512) (lf 2885984291) (lf 2885984291)) (node (lf 5570601027) (lf 1117018059967332424) (lf 5570601027) (lf 5570601027)) (node (lf 125909316706469) (lf 7674521151578461880332) (lf 125909316706469) (lf 125909316706469)) (node (lf 3506487) (lf 7453277330577507614758) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 548869) (lf 3342661) (lf 7453277332776530870314) (lf 548869)) (node (lf 10773348927598900822020) (lf 125351037042712) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 55531042021443) (lf 1053965465221333068) (lf 55531042021443) (lf 55531042021443)) (node (lf 16577781959) (lf 828753600296828940) (lf 16577781959) (lf 16577781959))) (node (node (lf 221195) (lf 3375481) (lf 8191291225207982391364) (lf 221195)) (node (lf 103915460059301) (lf 1008892084881096732) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436448837) (lf 1103496267982045206) (lf 5436448837) (lf 5436448837)) (node (lf 16040943791) (lf 7453250299084138692628) (lf 16040943791) (lf 16040943791))) (node (node (lf 7748434236364146507923) (lf 94567060373548) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282405043) (lf 8043645206227906461748) (lf 12282405043) (lf 12282405043)) (node (lf 47834326425623) (lf 7453115184498247565320) (lf 47834326425623) (lf 47834326425623)) (node (lf 2039993) (lf 891813891356016662) (lf 2039993) (lf 2039993))) (node (node (lf 88521223397525) (lf 119856096297044) (lf 88521223397525) (lf 88521223397525)) (node (lf 12685058205) (lf 119852807847994) (lf 12685058205) (lf 12685058205)) (node (lf 123710025162959) (lf 909828288926007304) (lf 123710025162959) (lf 123710025162959)) (node (lf 3211543) (lf 909828290536620064) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335431) (lf 3244369) (lf 855785096081817648) (lf 1335431)) (node (lf 10847144912193109417990) (lf 1080989262411497496) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 56629748359235) (lf 1117012562409111636) (lf 56629748359235) (lf 56629748359235)) (node (lf 1974501) (lf 7453340366678639755276) (lf 1974501) (lf 1974501))) (node (node (lf 6346382602072256233604) (lf 123154362793995) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288719399) (lf 9150638988642703196188) (lf 3288719399) (lf 3288719399)) (node (lf 14966989007) (lf 1103503965503078436) (lf 14966989007) (lf 14966989007)) (node (lf 16175177905) (lf 7674701299961603538964) (lf 16175177905) (lf 16175177905))) (node (node (lf 98966046916740) (lf 1053941278180196404) (lf 98966046916740) (lf 98966046916740)) (node (lf 9002857885867424759972) (lf 1080962874132299828) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 118211661586583) (lf 8781316786604770230280) (lf 118211661586583) (lf 118211661586583)) (node (lf 140753462083774) (lf 7674755344256643710998) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 2214846487) (lf 1117010363385823243) (lf 2214846487) (lf 2214846487)) (node (lf 105565935550638) (lf 1008911876090396736) (lf 105565935550638) (lf 105565935550638)) (node (lf 17248821457) (lf 8191264170624869285896) (lf 17248821457) (lf 17248821457)) (node (lf 3293473) (lf 7453232293481722200100) (lf 3293473) (lf 3293473)))) (node (node (node (lf 4630618117) (lf 3375461) (lf 7674755358550294872112) (lf 4630618117)) (node (lf 11879620745) (lf 8412526031313100505116) (lf 11879620745) (lf 11879620745)) (node (lf 1035941177349128326) (lf 1103469878763061256) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 129207851638955) (lf 7453160227091591118868) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1433735) (lf 9060384792) (lf 1433735) (lf 1433735)) (node (lf 12819226791) (lf 864785692092792876) (lf 12819226791) (lf 12819226791)) (node (lf 62127843418185) (lf 134703329247300) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023651) (lf 7305604289999667413014) (lf 2023651) (lf 2023651))) (node (node (lf 963870385950048390) (lf 105557948629003) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 135802505339063) (lf 8855301946572114755638) (lf 135802505339063) (lf 135802505339063)) (node (lf 52232909840411) (lf 6493974564656153624584) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260675) (lf 6272640667264605274138) (lf 3260675) (lf 3260675))) (node (node (lf 10625756967207516225560) (lf 85767544340504) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 141300197695665) (lf 131948912148552) (lf 141300197695665) (lf 141300197695665)) (node (lf 15504007331) (lf 7674512144379207122956) (lf 15504007331) (lf 15504007331)) (node (lf 3211569) (lf 7305793448880598712356) (lf 3211569) (lf 3211569)))) (node (node (node (lf 73735) (lf 3244399) (lf 999910180299456586) (lf 73735)) (node (lf 90068884532267569981440010) (lf 864776895999770652) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99740291233317385788735498) (lf 1103490769752735756) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856897071) (lf 7453205263087864905748) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1543675923) (lf 85771235688476) (lf 1543675923) (lf 1543675923)) (node (lf 132504104607919) (lf 8265123224305089069100) (lf 132504104607919) (lf 132504104607919)) (node (lf 6107603027) (lf 1103512763877933126) (lf 6107603027) (lf 6107603027)) (node (lf 7986667575) (lf 7453223278585886048278) (lf 7986667575) (lf 7986667575))) (node (node (lf 85232590957989897410068490) (lf 5637767179) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 136902151184567) (lf 8265123229802647207990) (lf 136902151184567) (lf 136902151184567)) (node (lf 794653) (lf 7453232278088559411208) (lf 794653) (lf 794653)) (node (lf 3195149) (lf 7453376403172240179226) (lf 3195149) (lf 3195149))) (node (node (lf 6644129827) (lf 1080962874132037656) (lf 6644129827) (lf 6644129827)) (node (lf 97322144410151951708749891) (lf 123151745450060) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 130307497435301) (lf 6272586616372495335436) (lf 130307497435301) (lf 130307497435301)) (node (lf 3440955) (lf 909828290939273254) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 286731) (lf 3260743) (lf 936849888971980842) (lf 286731)) (node (lf 125906229436579) (lf 119852807913496) (lf 125906229436579) (lf 125906229436579)) (node (lf 55531042086981) (lf 1080989262411497548) (lf 55531042086981) (lf 55531042086981)) (node (lf 127008828350631) (lf 6494019602851450667020) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1269899) (lf 3473785) (lf 8191291226307494019142) (lf 1269899)) (node (lf 130304007577765) (lf 1080949679992766492) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436465227) (lf 134702523744288) (lf 5436465227) (lf 5436465227)) (node (lf 1974385) (lf 7010555462912068419604) (lf 1974385) (lf 1974385))) (node (node (lf 29139004497941) (lf 1026915282100977708) (lf 29139004497941) (lf 29139004497941)) (node (lf 12282388627) (lf 963869282075770932) (lf 12282388627) (lf 12282388627)) (node (lf 12618104422856248672278) (lf 5682263782215928414216) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2007277) (lf 1071957876451164182) (lf 2007277) (lf 2007277))) (node (node (lf 103914386186389) (lf 125351037141003) (lf 103914386186389) (lf 103914386186389)) (node (lf 35738356244535) (lf 119852807913530) (lf 35738356244535) (lf 35738356244535)) (node (lf 14967070935) (lf 7305766411889671651336) (lf 14967070935) (lf 14967070935)) (node (lf 3326231) (lf 7305793446681575456800) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597579) (lf 3277139) (lf 936849889374634032) (lf 1597579)) (node (lf 15503581351) (lf 774704901707366428) (lf 15503581351) (lf 15503581351)) (node (lf 47834057990211) (lf 1080987063388209236) (lf 47834057990211) (lf 47834057990211)) (node (lf 1925227) (lf 7453376395475658784780) (lf 1925227) (lf 1925227))) (node (node (lf 774704907278172292) (lf 94567060045848) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 4228243499) (lf 8486313016404165951532) (lf 4228243499) (lf 4228243499)) (node (lf 16040714443) (lf 1103489671985922086) (lf 16040714443) (lf 16040714443)) (node (lf 141303419117745) (lf 8191237155624174780436) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 30238247673875) (lf 963870384875814966) (lf 30238247673875) (lf 30238247673875)) (node (lf 9002857885867424645268) (lf 8634058110177997701172) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798001593970114710) (lf 6124994647185017716744) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105569) (lf 6051252716781923729434) (lf 2105569) (lf 2105569))) (node (node (lf 4228112411) (lf 1080983766665396314) (lf 4228112411) (lf 4228112411)) (node (lf 175926223028256) (lf 1080969471202066496) (lf 175926223028256) (lf 175926223028256)) (node (lf 1153045214564843680) (lf 5534689831825006821388) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3162407) (lf 7453250307880231714852) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9463472261) (lf 3506533) (lf 909831590682116158) (lf 9463472261)) (node (lf 1351817) (lf 819740899725983772) (lf 1351817) (lf 1351817)) (node (lf 44535120453701) (lf 134702523547656) (lf 44535120453701) (lf 44535120453701)) (node (lf 1062978719843958954) (lf 6493947549655459119124) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 9731940489) (lf 119856096296984) (lf 9731940489) (lf 9731940489)) (node (lf 35737416622125) (lf 981879282807177260) (lf 35737416622125) (lf 35737416622125)) (node (lf 12396716465226540220488) (lf 134705074077790) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 1859763) (lf 6051252714582900473878) (lf 1859763) (lf 1859763))) (node (node (lf 18143619768329) (lf 1008911878707740736) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015642742935) (lf 981884780365316150) (lf 105015642742935) (lf 105015642742935)) (node (lf 120410684874907) (lf 7453205256490795139080) (lf 120410684874907) (lf 120410684874907)) (node (lf 3350935) (lf 828755800259641370) (lf 3350935) (lf 3350935))) (node (node (lf 123708011454609) (lf 1080949679992307736) (lf 123708011454609) (lf 123708011454609)) (node (lf 9445602264933595545776) (lf 123151745450056) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1876069) (lf 5903633720499123699724) (lf 1876069) (lf 1876069)) (node (lf 3375413) (lf 7674737337554715590692) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1122439) (lf 3375473) (lf 1071978769453793374) (lf 1122439)) (node (lf 8633859947400709554314) (lf 85767544700956) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129207314768067) (lf 1103472078591655956) (lf 129207314768067) (lf 129207314768067)) (node (lf 13503521126143398363182) (lf 828752501322055700) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1812127763) (lf 85771235786780) (lf 1812127763) (lf 1812127763)) (node (lf 106114751766673) (lf 9150611975841031946284) (lf 106114751766673) (lf 106114751766673)) (node (lf 6107586627) (lf 1103503968455868496) (lf 6107586627) (lf 6107586627)) (node (lf 2023655) (lf 7305658333195195957270) (lf 2023655) (lf 2023655))) (node (node (lf 981870491076804746) (lf 119856096297036) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 16711622837) (lf 8634085132875273601078) (lf 16711622837) (lf 16711622837)) (node (lf 1826911) (lf 828755799051681800) (lf 1826911) (lf 1826911)) (node (lf 3326221) (lf 7453223284083444187168) (lf 3326221) (lf 3326221))) (node (node (lf 11476983971) (lf 5100748824) (lf 11476983971) (lf 11476983971)) (node (lf 15235326147) (lf 131948912214092) (lf 15235326147) (lf 15235326147)) (node (lf 61029808365607) (lf 7231817308207136849932) (lf 61029808365607) (lf 61029808365607)) (node (lf 3277119) (lf 7305766428382346068006) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 548899) (lf 3490121) (lf 8781505956480817807402) (lf 548899)) (node (lf 12148056197) (lf 136347495596056) (lf 12148056197) (lf 12148056197)) (node (lf 15302435010) (lf 981902372551442516) (lf 15302435010) (lf 15302435010)) (node (lf 135805189808295) (lf 7231916387398939181068) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 42334217805837) (lf 3219847) (lf 42334217805837) (lf 42334217805837)) (node (lf 6936768500368374268044) (lf 8855401011470265925660) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5302214727) (lf 1103496268653133856) (lf 5302214727) (lf 5302214727)) (node (lf 202317723467824) (lf 855785094202769428) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 83417800140907063963435012) (lf 98961147199499) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 169328347856932) (lf 1053941275965358132) (lf 169328347856932) (lf 169328347856932)) (node (lf 14430134423) (lf 6493920521460625080328) (lf 14430134423) (lf 14430134423)) (node (lf 17248936127) (lf 7305793441184017317910) (lf 17248936127) (lf 17248936127))) (node (node (lf 103914654638221) (lf 136348502523988) (lf 103914654638221) (lf 103914654638221)) (node (lf 96111964126363120197550110) (lf 105558217130048) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1843297) (lf 7674728314962298044424) (lf 1843297) (lf 1843297)) (node (lf 3244315) (lf 8781532972581023940640) (lf 3244315) (lf 3244315)))) (node (node (node (lf 7158066364012550996100) (lf 3359063) (lf 7453340386469849055280) (lf 7158066364012550996100)) (node (lf 12416508069) (lf 7895981168451274506268) (lf 12416508069) (lf 12416508069)) (node (lf 98531217785703672605851654) (lf 1080990361923141716) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1630361895557480490) (lf 8781559983183671934988) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 647215) (lf 100064618266648) (lf 647215) (lf 647215)) (node (lf 7449600047) (lf 819749695819005996) (lf 7449600047) (lf 7449600047)) (node (lf 1712209) (lf 1103492970789290026) (lf 1712209) (lf 1712209)) (node (lf 811091) (lf 7674755343157132083220) (lf 811091) (lf 811091))) (node (node (lf 84022336846697872777953286) (lf 1026920779927552054) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 65424633159703) (lf 864791188308705334) (lf 65424633159703) (lf 65424633159703)) (node (lf 16644833494) (lf 7305586267904576503816) (lf 16644833494) (lf 16644833494)) (node (lf 17249018049) (lf 7010483408616565243930) (lf 17249018049) (lf 17249018049))) (node (node (lf 6375858207) (lf 1080987064931844192) (lf 6375858207) (lf 6375858207)) (node (lf 106115691389089) (lf 8855419045659984740416) (lf 106115691389089) (lf 106115691389089)) (node (lf 7181492323) (lf 6124985642184786214924) (lf 7181492323) (lf 7181492323)) (node (lf 3309863) (lf 855785095276511268) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000375941) (lf 3424615) (lf 936856486981271620) (lf 10000375941)) (node (lf 1515657) (lf 8855256896282189807644) (lf 1515657) (lf 1515657)) (node (lf 1477224663142154308) (lf 1103496267042521096) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 15906726061) (lf 7305604288900155785236) (lf 15906726061) (lf 15906726061))) (node (node (lf 10805715081) (lf 128651921014808) (lf 10805715081) (lf 10805715081)) (node (lf 1369155862660497452) (lf 981879282807242796) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 132506252353681) (lf 1103496270666399806) (lf 132506252353681) (lf 132506252353681)) (node (lf 2007269) (lf 7231844335302459260950) (lf 2007269) (lf 2007269))) (node (node (lf 32437673631771) (lf 5637734407) (lf 32437673631771) (lf 32437673631771)) (node (lf 9076653869361651925142) (lf 1080963973643862070) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 120410617757850) (lf 6493992579054663139336) (lf 120410617757850) (lf 120410617757850)) (node (lf 3547567) (lf 891813891624452122) (lf 3547567) (lf 3547567))) (node (node (lf 1008911880453062800) (lf 94563637493784) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 9445602263833815416992) (lf 131948912214088) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1603336999258325028) (lf 828744804203675660) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3522869) (lf 828755801064947750) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1122313) (lf 3482023) (lf 7674755366246876266558) (lf 1122313)) (node (lf 1417261) (lf 981870486714155036) (lf 1417261) (lf 1417261)) (node (lf 1053962173196812426) (lf 1103496267847827476) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 132507192090831) (lf 828753600833699860) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10403094675) (lf 1008892084880637963) (lf 10403094675) (lf 10403094675)) (node (lf 16174817457) (lf 8855256909476329340980) (lf 16174817457) (lf 16174817457)) (node (lf 14430134419) (lf 5682227753418909384712) (lf 14430134419) (lf 14430134419)) (node (lf 16577781943) (lf 828755799991205910) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143888236557) (lf 125351037075467) (lf 18143888236557) (lf 18143888236557)) (node (lf 32439015923739) (lf 8855464076158700388406) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232909938767) (lf 828759097586614280) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260687) (lf 7453232291282698944544) (lf 3260687) (lf 3260687))) (node (node (lf 1351717) (lf 125351036928024) (lf 1351717) (lf 1351717)) (node (lf 14161633475) (lf 1008926169741606988) (lf 14161633475) (lf 14161633475)) (node (lf 13208400242012121219142) (lf 828750301761896460) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3408193) (lf 7674728331454972461094) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 90117) (lf 3457347) (lf 7674755353052736733222) (lf 90117)) (node (lf 55528894275589) (lf 5100863512) (lf 55528894275589) (lf 55528894275589)) (node (lf 46734143692867) (lf 1117012562409111628) (lf 46734143692867) (lf 46734143692867)) (node (lf 16577847527) (lf 828752500785184780) (lf 16577847527) (lf 16577847527))) (node (node (lf 1188989885655097350) (lf 3506547) (lf 8191246189211708604484) (lf 1188989885655097350)) (node (lf 97318390292645) (lf 1080949679992700956) (lf 97318390292645) (lf 97318390292645)) (node (lf 5167996997) (lf 1103489670912180246) (lf 5167996997) (lf 5167996997)) (node (lf 16175194287) (lf 6494019607249497178132) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161207443) (lf 810742500255236140) (lf 14161207443) (lf 14161207443)) (node (lf 3691421747) (lf 1080962874132086836) (lf 3691421747) (lf 3691421747)) (node (lf 5704818709) (lf 828739306377019400) (lf 5704818709) (lf 5704818709)) (node (lf 25233924214) (lf 7453277321781414592534) (lf 25233924214) (lf 25233924214))) (node (node (lf 18143888187405) (lf 136347495530507) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953559213) (lf 131948912115770) (lf 12953559213) (lf 12953559213)) (node (lf 123710025195735) (lf 8191147077034557440008) (lf 123710025195735) (lf 123710025195735)) (node (lf 3227925) (lf 855785095008075808) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1335429) (lf 3342667) (lf 7674755355251759988778) (lf 1335429)) (node (lf 56628540137507) (lf 1080983764853276696) (lf 56628540137507) (lf 56628540137507)) (node (lf 15302434948) (lf 1035947767908483156) (lf 15302434948) (lf 15302434948)) (node (lf 16712081639) (lf 909828289194442764) (lf 16712081639) (lf 16712081639))) (node (node (lf 95117487743109) (lf 9060286475) (lf 95117487743109) (lf 95117487743109)) (node (lf 8707709976289488437388) (lf 9150593952646429409308) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449862223) (lf 1103489671851704356) (lf 7449862223) (lf 7449862223)) (node (lf 16175194289) (lf 1071957876316946452) (lf 16175194289) (lf 16175194289))) (node (node (lf 810733704834072708) (lf 981883684142137396) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 99517816152213) (lf 1026919677798547508) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430036119) (lf 7453151213295266594824) (lf 14430036119) (lf 14430036119)) (node (lf 140753999085790) (lf 7453376400973216923670) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 846763051944411276) (lf 1035945571099918422) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953575607) (lf 1008911876090331200) (lf 12953575607) (lf 12953575607)) (node (lf 15101321377) (lf 8191246156226359771144) (lf 15101321377) (lf 15101321377)) (node (lf 3211553) (lf 8781559994178788212768) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630585349) (lf 3318163) (lf 7453376415266868084784) (lf 4630585349)) (node (lf 1515687) (lf 810733700471226396) (lf 1515687) (lf 1515687)) (node (lf 127008023044291) (lf 1103458883646619656) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407411962059) (lf 7010438369321756573716) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1695889) (lf 9060319256) (lf 1695889) (lf 1695889)) (node (lf 11745452199) (lf 981879282807029804) (lf 11745452199) (lf 11745452199)) (node (lf 62127843434569) (lf 1103496269726875696) (lf 62127843434569) (lf 62127843434569)) (node (lf 2007267) (lf 828747003898052630) (lf 2007267) (lf 2007267))) (node (node (lf 118209782145171) (lf 117656804573242) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107957911) (lf 864791189114060854) (lf 101717107957911) (lf 101717107957911)) (node (lf 6376087579) (lf 7305604282303086018568) (lf 6376087579) (lf 6376087579)) (node (lf 3187075) (lf 6493992588950267789338) (lf 3187075) (lf 3187075))) (node (node (lf 10625612834976808796184) (lf 864776894657298456) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 106115557171361) (lf 125351037075528) (lf 106115557171361) (lf 106115557171361)) (node (lf 15369789603) (lf 7231790286609372577804) (lf 15369789603) (lf 15369789603)) (node (lf 3260715) (lf 1071957877390688292) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221798021) (lf 3441003) (lf 999907981276201030) (lf 13221798021)) (node (lf 90067113590792198824411146) (lf 1026906483658801180) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 58829979623499) (lf 1103472078054785036) (lf 58829979623499) (lf 58829979623499)) (node (lf 1957999) (lf 7010483405318030360596) (lf 1957999) (lf 1957999))) (node (node (lf 14027202705) (lf 810733704162213916) (lf 14027202705) (lf 14027202705)) (node (lf 132503030849709) (lf 8043744281021662281772) (lf 132503030849709) (lf 132503030849709)) (node (lf 131956429430928) (lf 1103512763743715396) (lf 131956429430928) (lf 131956429430928)) (node (lf 8121147447) (lf 6493992586751244533782) (lf 8121147447) (lf 8121147447))) (node (node (lf 85231410240267290920763402) (lf 123154362794056) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12416639157) (lf 1053942375477051446) (lf 12416639157) (lf 12416639157)) (node (lf 745501) (lf 828753600028393480) (lf 745501) (lf 745501)) (node (lf 3293449) (lf 8191210137324945391642) (lf 3293449) (lf 3293449))) (node (node (lf 2886000675) (lf 98961684070424) (lf 2886000675) (lf 2886000675)) (node (lf 5033746499) (lf 1117024657037197384) (lf 5033746499) (lf 5033746499)) (node (lf 15906676933) (lf 5903651734897633214476) (lf 15906676933) (lf 15906676933)) (node (lf 3522871) (lf 855785095410728998) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 286727) (lf 3162439) (lf 882806693443436586) (lf 286727)) (node (lf 11611185315) (lf 5637767192) (lf 11611185315) (lf 11611185315)) (node (lf 46734412161093) (lf 1080987063388209228) (lf 46734412161093) (lf 46734412161093)) (node (lf 15503777959) (lf 7231871351402665394188) (lf 15503777959) (lf 15503777959))) (node (node (lf 352267) (lf 3408249) (lf 8781650085962545086532) (lf 352267)) (node (lf 95119232770189) (lf 1026906483659014172) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388872717) (lf 1103503964563554326) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911055) (lf 7674611227969055965204) (lf 16040911055) (lf 16040911055))) (node (node (lf 1220629) (lf 94563637493771) (lf 1220629) (lf 1220629)) (node (lf 12148170915) (lf 98961147363380) (lf 12148170915) (lf 12148170915)) (node (lf 52232641372183) (lf 7674476113383164837896) (lf 52232641372183) (lf 52232641372183)) (node (lf 2105589) (lf 909828289865531414) (lf 2105589) (lf 2105589))) (node (node (lf 88521223397517) (lf 123154362794068) (lf 88521223397517) (lf 88521223397517)) (node (lf 12684992669) (lf 123151745384506) (lf 12684992669) (lf 12684992669)) (node (lf 15101321431) (lf 936849886690279432) (lf 15101321431) (lf 15101321431)) (node (lf 3227927) (lf 936849888300892192) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597575) (lf 3260753) (lf 882806693846089776) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 1053968763756265496) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 47834058006599) (lf 1026943867054456916) (lf 47834058006599) (lf 47834058006599)) (node (lf 2040037) (lf 7305793435686459179020) (lf 2040037) (lf 2040037))) (node (node (lf 702640716170477700) (lf 125353386082315) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 4228259887) (lf 810742496027377708) (lf 4228259887) (lf 4228259887)) (node (lf 16040730831) (lf 1103512761596231716) (lf 16040730831) (lf 16040730831)) (node (lf 132507057660081) (lf 7305793440084505690132) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 810733704834072708) (lf 100064886734902) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9002857885867424759956) (lf 1116991671688134708) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122609976533143) (lf 5682272789415183171592) (lf 122609976533143) (lf 122609976533143)) (node (lf 135255903944894) (lf 8191264178321450680342) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 4228128799) (lf 1008926172627337306) (lf 4228128799) (lf 4228128799)) (node (lf 1581121) (lf 1026926274868314176) (lf 1581121) (lf 1581121)) (node (lf 15101206689) (lf 8781559980984648679432) (lf 15101206689) (lf 15101206689)) (node (lf 3178789) (lf 828755800930730020) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483200005) (lf 3391845) (lf 8191264192615101841456) (lf 2483200005)) (node (lf 1450149) (lf 8855247889082935050268) (lf 1450149) (lf 1450149)) (node (lf 1035945575395639430) (lf 1103472077786349576) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1071986469458690250) (lf 7674521155976508391444) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1695879) (lf 9328820248) (lf 1695879) (lf 1695879)) (node (lf 16040452263) (lf 94563100852268) (lf 16040452263) (lf 16040452263)) (node (lf 62128917192781) (lf 134703463465030) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023635) (lf 7453178242589612261398) (lf 2023635) (lf 2023635))) (node (node (lf 117659959222406) (lf 105562176585792) (lf 117659959222406) (lf 117659959222406)) (node (lf 101717107859607) (lf 100060658991158) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245066955) (lf 828750301493461000) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293443) (lf 828753601236353050) (lf 3293443) (lf 3293443))) (node (node (lf 106113677893777) (lf 981870486713761816) (lf 106113677893777) (lf 106113677893777)) (node (lf 141300197695649) (lf 136347495530568) (lf 141300197695649) (lf 141300197695649)) (node (lf 15772442819) (lf 8191020978444014092300) (lf 15772442819) (lf 15772442819)) (node (lf 3244337) (lf 7453367401470543560740) (lf 3244337) (lf 3244337)))) (node (node (node (lf 188423) (lf 3285391) (lf 1071967774337515594) (lf 188423)) (node (lf 129204361732267) (lf 8043645193033766928412) (lf 129204361732267) (lf 129204361732267)) (node (lf 120410416439491) (lf 1103496267310956556) (lf 120410416439491) (lf 120410416439491)) (node (lf 61030076833839) (lf 7674566191972782178324) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1812111379) (lf 85767007469579) (lf 1812111379) (lf 1812111379)) (node (lf 12953460909) (lf 8486484153190006341676) (lf 12953460909) (lf 12953460909)) (node (lf 5704933443) (lf 1103496271471706186) (lf 5704933443) (lf 5704933443)) (node (lf 2040055) (lf 8191093041535610290198) (lf 2040055) (lf 2040055))) (node (node (lf 120407060603027) (lf 9328820300) (lf 120407060603027) (lf 120407060603027)) (node (lf 16711622839) (lf 8634058111277509328950) (lf 16711622839) (lf 16711622839)) (node (lf 696397) (lf 7674593206973476683784) (lf 696397) (lf 696397)) (node (lf 3244301) (lf 7674755346455666966554) (lf 3244301) (lf 3244301))) (node (node (lf 11476967587) (lf 1116991671687872536) (lf 11476967587) (lf 11476967587)) (node (lf 13356277955) (lf 125351037141068) (lf 13356277955) (lf 13356277955)) (node (lf 9003074083391570215076) (lf 6493947545257412608012) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3473723) (lf 936849888703545382) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 548875) (lf 3293511) (lf 999900283755282474) (lf 548875)) (node (lf 12148121765) (lf 125351037141016) (lf 12148121765) (lf 12148121765)) (node (lf 55530505150469) (lf 1117018059967332428) (lf 55530505150469) (lf 55530505150469)) (node (lf 135805726941383) (lf 828755799320117260) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1400971) (lf 3506553) (lf 8781587036667273412678) (lf 1400971)) (node (lf 130304007577741) (lf 1116978477548601372) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465223) (lf 1103489671583268896) (lf 5436465223) (lf 5436465223)) (node (lf 62129856716849) (lf 7231916391796985692180) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 46731190542357) (lf 1116987274916986924) (lf 46731190542357) (lf 46731190542357)) (node (lf 819754100241744018) (lf 981883680853688372) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 12618104419007622332438) (lf 5903624711100845686792) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2007229) (lf 7305766419586253045782) (lf 2007229) (lf 2007229))) (node (node (lf 103914386186381) (lf 126450682986507) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738356211743) (lf 123151745450042) (lf 35738356211743) (lf 35738356211743)) (node (lf 14967070927) (lf 7453340364479616499720) (lf 14967070927) (lf 14967070927)) (node (lf 3490073) (lf 7453367399271520305184) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1335443) (lf 3473749) (lf 999900284157935664) (lf 1335443)) (node (lf 15503646887) (lf 7084324429206577840156) (lf 15503646887) (lf 15503646887)) (node (lf 56630151012419) (lf 1117015860944044116) (lf 56630151012419) (lf 56630151012419)) (node (lf 61030076604459) (lf 7674737324360576057356) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 385031) (lf 94567328481304) (lf 385031) (lf 385031)) (node (lf 7449468971) (lf 8855247897879028072492) (lf 7449468971) (lf 7449468971)) (node (lf 14966972615) (lf 1103490771497566246) (lf 14966972615) (lf 14966972615)) (node (lf 9445818464107209818288) (lf 7453376399873705295892) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 30238650343447) (lf 981884783653765174) (lf 30238650343447) (lf 30238650343447)) (node (lf 1499191) (lf 8855419039062914973748) (lf 1499191) (lf 1499191)) (node (lf 16711950551) (lf 6493929528659879837704) (lf 16711950551) (lf 16711950551)) (node (lf 2105537) (lf 6272613645666841002010) (lf 2105537) (lf 2105537))) (node (node (lf 6375596059) (lf 1117012563684425818) (lf 6375596059) (lf 6375596059)) (node (lf 106115691421881) (lf 1116998268757901376) (lf 106115691421881) (lf 106115691421881)) (node (lf 1859683) (lf 5682263784414951669772) (lf 1859683) (lf 1859683)) (node (lf 3211559) (lf 828759099465662500) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000343173) (lf 3539301) (lf 936853188446388286) (lf 10000343173)) (node (lf 12416589961) (lf 7896026204447548293148) (lf 12416589961) (lf 12416589961)) (node (lf 40136939708425) (lf 1103489669972656136) (lf 40136939708425) (lf 40136939708425)) (node (lf 1071985919098699946) (lf 828747003763834900) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 10805715085) (lf 123154362794008) (lf 10805715085) (lf 10805715085)) (node (lf 62126769446959) (lf 1008900880974053420) (lf 62126769446959) (lf 62126769446959)) (node (lf 12396716473473078771788) (lf 134706147819630) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 1728691) (lf 6125039690877872898070) (lf 1728691) (lf 1728691))) (node (node (lf 18143619751945) (lf 9060319304) (lf 18143619751945) (lf 18143619751945)) (node (lf 135802505322647) (lf 1008906378532192310) (lf 135802505322647) (lf 135802505322647)) (node (lf 122060489244874) (lf 7674566185375712411656) (lf 122060489244874) (lf 122060489244874)) (node (lf 3449251) (lf 7010528444612839030810) (lf 3449251) (lf 3449251))) (node (node (lf 105563922071696) (lf 1116978477548142616) (lf 105563922071696) (lf 105563922071696)) (node (lf 9445602264933595545760) (lf 125351037141064) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 195719848542276) (lf 6051207673089068548108) (lf 195719848542276) (lf 195719848542276)) (node (lf 3391797) (lf 8191246171619522560036) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1237127) (lf 3408241) (lf 7305793463174249873470) (lf 1237127)) (node (lf 1053937981860438154) (lf 1116978477548503068) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 981897982089117834) (lf 1103489670777962516) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13503516619794991923246) (lf 7453223277486374420500) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 3422740499) (lf 963856091493089308) (lf 3422740499) (lf 3422740499)) (node (lf 132504104607917) (lf 819754093328646196) (lf 132504104607917) (lf 132504104607917)) (node (lf 102157552558725185994768402) (lf 1103512765488545886) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2023639) (lf 7453232285785140805654) (lf 2023639) (lf 2023639))) (node (node (lf 119857170497674) (lf 123151745384459) (lf 119857170497674) (lf 119857170497674)) (node (lf 16711688377) (lf 8855446061760190873654) (lf 16711688377) (lf 16711688377)) (node (lf 53332690034775) (lf 7231889363602151653384) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162383) (lf 828753601639006240) (lf 3162383) (lf 3162383))) (node (node (lf 12013887651) (lf 5637619736) (lf 12013887651) (lf 12013887651)) (node (lf 13624729795) (lf 136347495596108) (lf 13624729795) (lf 13624729795)) (node (lf 56631493189671) (lf 7305604284502109274124) (lf 56631493189671) (lf 56631493189671)) (node (lf 3309887) (lf 7453340380972290916390) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162443) (lf 7305793452179133595690) (lf 77978150488493595035746308)) (node (lf 15369412773) (lf 981902372551442456) (lf 15369412773) (lf 15369412773)) (node (lf 13222035588) (lf 1035945568885194836) (lf 13222035588) (lf 13222035588)) (node (lf 9076870067985174806694) (lf 7453277316283856453644) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9887652997285959254020) (lf 3416479) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 8707709976289488486564) (lf 8265123215508996046876) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6375989323) (lf 1103503965234642976) (lf 6375989323) (lf 6375989323)) (node (lf 16175194349) (lf 882806691967041556) (lf 16175194349) (lf 16175194349))) (node (node (lf 83418980732527781374738436) (lf 98965375254580) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 169328347856916) (lf 1080962874132234292) (lf 169328347856916) (lf 169328347856916)) (node (lf 14967038151) (lf 828743704423596040) (lf 14967038151) (lf 14967038151)) (node (lf 16577847519) (lf 7453367393773962166294) (lf 16577847519) (lf 16577847519))) (node (node (lf 103914386137229) (lf 136347495596043) (lf 103914386137229) (lf 103914386137229)) (node (lf 11732417495893935505438) (lf 105558754000960) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 53332689952801) (lf 8191237149027105013768) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277083) (lf 7453376406470775062560) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1089541) (lf 3490135) (lf 7305793455477668479024) (lf 1089541)) (node (lf 1368229) (lf 8043555121041219354652) (lf 1368229) (lf 1368229)) (node (lf 98531217821732469624815622) (lf 1117019159478976596) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407546245347) (lf 5682272796012252938260) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 9961593105864873558022) (lf 100064886702104) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 11879702699) (lf 8043600165833586163756) (lf 11879702699) (lf 11879702699)) (node (lf 44535523156041) (lf 134702523875376) (lf 44535523156041) (lf 44535523156041)) (node (lf 811059) (lf 8191264177221939052564) (lf 811059) (lf 811059))) (node (node (lf 84023517438318590189256710) (lf 1053942377691824182) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11437512784544503578662) (lf 100060658876470) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 2031830) (lf 7453160220494521352200) (lf 2031830) (lf 2031830)) (node (lf 17248952545) (lf 7231844337501482516506) (lf 17248952545) (lf 17248952545))) (node (node (lf 1318945) (lf 1117015861950873696) (lf 1318945) (lf 1318945)) (node (lf 141300197744825) (lf 5637767240) (lf 141300197744825) (lf 141300197744825)) (node (lf 6913024067) (lf 6272559594774731063308) (lf 6913024067) (lf 6913024067)) (node (lf 3326247) (lf 882806693040783396) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074117765) (lf 3457383) (lf 999906881764573252) (lf 11074117765)) (node (lf 828759099600830600) (lf 85767007715356) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1477220814650114056) (lf 1103503963624030216) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16175177957) (lf 7453178241490100633620) (lf 16175177957) (lf 16175177957))) (node (node (lf 11879456905) (lf 128652189450264) (lf 11879456905) (lf 11879456905)) (node (lf 11216124835161333678124) (lf 1008900880974118956) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 131956429430990) (lf 1103490773510832196) (lf 131956429430990) (lf 131956429430990)) (node (lf 2007221) (lf 7305631311597431685142) (lf 2007221) (lf 2007221))) (node (node (lf 32437539397651) (lf 9060384840) (lf 32437539397651) (lf 32437539397651)) (node (lf 9076626847213796245654) (lf 963870381587464246) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 999919527894007962) (lf 828752500516749320) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3178761) (lf 909828290133966874) (lf 3178761) (lf 3178761))) (node (node (lf 123158188531856) (lf 981879282806915096) (lf 123158188531856) (lf 123158188531856)) (node (lf 1597507) (lf 136347495596104) (lf 1597507) (lf 1597507)) (node (lf 195719848296484) (lf 7231799293808627335180) (lf 195719848296484) (lf 195719848296484)) (node (lf 3359031) (lf 7453250308979743342630) (lf 3359031) (lf 3359031)))) (node (node (node (lf 40133852209157) (lf 3359091) (lf 8191264200311683235902) (lf 40133852209157)) (node (lf 26941055131685) (lf 1008892084881031196) (lf 26941055131685) (lf 26941055131685)) (node (lf 8634058124478159274122) (lf 1103469879702585366) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507192090799) (lf 7231871355800711905300) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12013707411) (lf 1026906486276390940) (lf 12013707411) (lf 12013707411)) (node (lf 16174686353) (lf 98961147248692) (lf 16174686353) (lf 16174686353)) (node (lf 14698569923) (lf 5903588682303826657288) (lf 14698569923) (lf 14698569923)) (node (lf 16577650871) (lf 7305676347593705472022) (lf 16577650871) (lf 16577650871))) (node (node (lf 2214830107) (lf 126450682920971) (lf 2214830107) (lf 2214830107)) (node (lf 1414164371814629418) (lf 105558217064506) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 105784551419033653416149022) (lf 7231916385199915925512) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293455) (lf 828755800662294560) (lf 3293455) (lf 3293455))) (node (node (lf 29140078338083) (lf 128649974464536) (lf 29140078338083) (lf 29140078338083)) (node (lf 15235375299) (lf 1026940568519524428) (lf 15235375299) (lf 15235375299)) (node (lf 13208400242012121219110) (lf 7010483400919983849484) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3440961) (lf 8191237165519779430438) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 155653) (lf 3195205) (lf 8191264187117543702566) (lf 155653)) (node (lf 10773132750418740527108) (lf 5637734424) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 46734412128323) (lf 1026943867054456908) (lf 46734412128323) (lf 46734412128323)) (node (lf 16040911047) (lf 7010501415318493364236) (lf 16040911047) (lf 16040911047))) (node (node (lf 79174032212100) (lf 3539315) (lf 8781541999571487998020) (lf 79174032212100)) (node (lf 97318390292621) (lf 1116978477548535836) (lf 97318390292621) (lf 97318390292621)) (node (lf 42336231399437) (lf 1103490770423824406) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943847) (lf 828755799856988180) (lf 16040943847) (lf 16040943847))) (node (node (lf 12013756563) (lf 819749699509993516) (lf 12013756563) (lf 12013756563)) (node (lf 3959857203) (lf 1116991671687921716) (lf 3959857203) (lf 3959857203)) (node (lf 1531270608053633044) (lf 7231754255613330292744) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3080313) (lf 855785094336987158) (lf 3080313) (lf 3080313))) (node (node (lf 2214830101) (lf 136348770959436) (lf 2214830101) (lf 2214830101)) (node (lf 12953559197) (lf 5637767226) (lf 12953559197) (lf 12953559197)) (node (lf 123710025195727) (lf 882806691161735176) (lf 123710025195727) (lf 123710025195727)) (node (lf 3277077) (lf 882806692772347936) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597573) (lf 3178833) (lf 8191264189316566958122) (lf 1597573)) (node (lf 10846928735012479320070) (lf 1035953265466703896) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1630279) (lf 1053962166686400596) (lf 1630279) (lf 1630279)) (node (lf 1974503) (lf 936849886958714892) (lf 1974503) (lf 1974503))) (node (node (lf 95118293082253) (lf 9060319243) (lf 95118293082253) (lf 95118293082253)) (node (lf 1433647) (lf 8855464061865049227292) (lf 1433647) (lf 1433647)) (node (lf 14027448523) (lf 1103490771363348516) (lf 14027448523) (lf 14027448523)) (node (lf 132507191877809) (lf 7305766418486741418004) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 85771907383428) (lf 1008905281637974068) (lf 85771907383428) (lf 85771907383428)) (node (lf 103916265447573) (lf 1035926877187506228) (lf 103916265447573) (lf 103916265447573)) (node (lf 16577650839) (lf 7674512142180183867400) (lf 16577650839) (lf 16577650839)) (node (lf 140753999085758) (lf 7674737329858134196246) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 846764701413179532) (lf 1080981567373705302) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12953575599) (lf 963875879145603136) (lf 12953575599) (lf 12953575599)) (node (lf 141302345490641) (lf 8781541966586139164680) (lf 141302345490641) (lf 141302345490641)) (node (lf 3244321) (lf 828753601907441700) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1409392645) (lf 3342687) (lf 7674737344151785357360) (lf 1409392645)) (node (lf 1368201) (lf 7896017197248293535772) (lf 1368201) (lf 1368201)) (node (lf 127008023109831) (lf 1103463281693196296) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407411962027) (lf 7231799298206673846292) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1433739) (lf 5100470283) (lf 1433739) (lf 1433739)) (node (lf 12819226795) (lf 1116987273641410604) (lf 12819226795) (lf 12819226795)) (node (lf 62128917192783) (lf 1103503966308384816) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007251) (lf 7010456384819777716246) (lf 2007251) (lf 2007251))) (node (node (lf 100065692762246) (lf 123154631229498) (lf 100065692762246) (lf 100065692762246)) (node (lf 105015777091751) (lf 864791189650931766) (lf 105015777091751) (lf 105015777091751)) (node (lf 6107521051) (lf 7453178234893030866952) (lf 6107521051) (lf 6107521051)) (node (lf 3195139) (lf 828752501724708890) (lf 3195139) (lf 3195139))) (node (node (lf 10625756950164884652056) (lf 85766739034136) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 106115557105825) (lf 126450682921032) (lf 106115557105825) (lf 106115557105825)) (node (lf 15772475619) (lf 7305577262904345001996) (lf 15772475619) (lf 15772475619)) (node (lf 3309867) (lf 7305766427282834440228) (lf 3309867) (lf 3309867)))) (node (node (node (lf 7231862348606289805445) (lf 3457387) (lf 1071965575314260038) (lf 7231862348606289805445)) (node (lf 90068884478223274941366282) (lf 1116978477548388380) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99739700883462732043010058) (lf 1103473177566429196) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129856929895) (lf 7231844334202947633172) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7674638256168252833928) (lf 819740903416971292) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12953460911) (lf 8412679162496524402732) (lf 12953460911) (lf 12953460911)) (node (lf 1728595) (lf 1103496271203270726) (lf 1728595) (lf 1728595)) (node (lf 7986798679) (lf 828752501456273430) (lf 7986798679) (lf 7986798679))) (node (node (lf 85232590831888008332066826) (lf 125353386082376) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 136901614297269) (lf 1080963973643927606) (lf 136901614297269) (lf 136901614297269)) (node (lf 794709) (lf 7231871349203642138632) (lf 794709) (lf 794709)) (node (lf 3326217) (lf 7305793443383040573466) (lf 3326217) (lf 3326217))) (node (node (lf 3422871587) (lf 981883680853491736) (lf 3422871587) (lf 3422871587)) (node (lf 5570617411) (lf 117653516222540) (lf 5570617411) (lf 5570617411)) (node (lf 15906676901) (lf 6051225687487578062860) (lf 15906676901) (lf 15906676901)) (node (lf 3359035) (lf 882806693175001126) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 548871) (lf 3211591) (lf 891813892698193962) (lf 548871)) (node (lf 12148056227) (lf 119852807847960) (lf 12148056227) (lf 12148056227)) (node (lf 55530505183301) (lf 1117015860944044108) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407143526599) (lf 7305658327697637818380) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 614411) (lf 3424633) (lf 7674755370644922777670) (lf 614411)) (node (lf 130303739125901) (lf 1035913683047972892) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436448781) (lf 1103472079396962336) (lf 5436448781) (lf 5436448781)) (node (lf 16040911023) (lf 8781415872393642328084) (lf 16040911023) (lf 16040911023))) (node (node (lf 15944596496403) (lf 94567328809004) (lf 15944596496403) (lf 15944596496403)) (node (lf 12148170899) (lf 98961684234292) (lf 12148170899) (lf 12148170899)) (node (lf 65426780905495) (lf 8190984947447971807240) (lf 65426780905495) (lf 65426780905495)) (node (lf 2105581) (lf 936849887629803542) (lf 2105581) (lf 2105581))) (node (node (lf 103914654638235) (lf 123154631229524) (lf 103914654638235) (lf 103914654638235)) (node (lf 864795044384964764) (lf 131948912148538) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15101321423) (lf 999900281473581064) (lf 15101321423) (lf 15101321423)) (node (lf 3277079) (lf 999900283084193824) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1204363) (lf 3293521) (lf 891813893100847152) (lf 1204363)) (node (lf 12282290339) (lf 6641602571436743295004) (lf 12282290339) (lf 12282290339)) (node (lf 56630151028807) (lf 1035951066443415636) (lf 56630151028807) (lf 56630151028807)) (node (lf 2040049) (lf 7453367388276404027404) (lf 2040049) (lf 2040049))) (node (node (lf 774698310208405636) (lf 85770966892568) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7449485359) (lf 810742496564248620) (lf 7449485359) (lf 7449485359)) (node (lf 13893198023) (lf 1103478676869480486) (lf 13893198023) (lf 13893198023)) (node (lf 17248952529) (lf 7453367392674450538516) (lf 17248952529) (lf 17248952529))) (node (node (lf 98966516703364) (lf 100064886882358) (lf 98966516703364) (lf 98966516703364)) (node (lf 9002839869819446395028) (lf 8043744285419708792884) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804653068439) (lf 5903633718300100444168) (lf 135804653068439) (lf 135804653068439)) (node (lf 2105593) (lf 8781559988681230073878) (lf 2105593) (lf 2105593))) (node (node (lf 6375612447) (lf 1026940571136852058) (lf 6375612447) (lf 6375612447)) (node (lf 35738356162593) (lf 1035933474257272896) (lf 35738356162593) (lf 35738356162593)) (node (lf 17248821409) (lf 8191291192222633558024) (lf 17248821409) (lf 17248821409)) (node (lf 3195173) (lf 7010528450110397169700) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630683653) (lf 3424613) (lf 8781560002974881234992) (lf 4630683653)) (node (lf 12416491657) (lf 9150395794262824747036) (lf 12416491657) (lf 12416491657)) (node (lf 1035945575865442438) (lf 1103473177297993736) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1071986469458690218) (lf 6051225691885624573972) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1695919) (lf 117656804573208) (lf 1695919) (lf 1695919)) (node (lf 16040583343) (lf 94563637723180) (lf 16040583343) (lf 16040583343)) (node (lf 62128917192777) (lf 134703731900490) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023603) (lf 7674539171474529533974) (lf 2023603) (lf 2023603))) (node (node (lf 18143619768341) (lf 105562445086784) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015642841255) (lf 100061195862070) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610245066907) (lf 7231844327605877866504) (lf 122610245066907) (lf 122610245066907)) (node (lf 3318163) (lf 7453232287984164061210) (lf 3318163) (lf 3318163))) (node (node (lf 123705863938193) (lf 1026906483658555416) (lf 123705863938193) (lf 123705863938193)) (node (lf 141300197630113) (lf 117653516222536) (lf 141300197630113) (lf 141300197630113)) (node (lf 15772442787) (lf 8781316788803793485836) (lf 15772442787) (lf 15772442787)) (node (lf 3260721) (lf 7674728330355460833316) (lf 3260721) (lf 3260721)))) (node (node (node (lf 319495) (lf 3309935) (lf 999913478834339920) (lf 319495)) (node (lf 129204227498147) (lf 8412580074508629049372) (lf 129204227498147) (lf 129204227498147)) (node (lf 129206509461699) (lf 1103464382010146836) (lf 129206509461699) (lf 129206509461699)) (node (lf 110620845065368920025317422) (lf 6272631656766815633428) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 3422724115) (lf 85771235721244) (lf 3422724115) (lf 3422724115)) (node (lf 11879686289) (lf 8855419034664868462636) (lf 11879686289) (lf 11879686289)) (node (lf 6107619411) (lf 1103503968053215306) (lf 6107619411) (lf 6107619411)) (node (lf 16712130775) (lf 828753600967917590) (lf 16712130775) (lf 16712130775))) (node (node (lf 85772310036618) (lf 117657073008716) (lf 85772310036618) (lf 85772310036618)) (node (lf 12953526453) (lf 8855419040162426601526) (lf 12953526453) (lf 12953526453)) (node (lf 696349) (lf 8191102041038283653128) (lf 696349) (lf 696349)) (node (lf 3260685) (lf 8191264180520473935898) (lf 3260685) (lf 3260685))) (node (node (lf 12013838499) (lf 100061195714584) (lf 12013838499) (lf 12013838499)) (node (lf 13624713411) (lf 126450682986572) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 828747003226963980) (lf 1892455) (lf 1892455)) (node (lf 3211583) (lf 999900283486847014) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 286739) (lf 3342663) (lf 1071957877793341482) (lf 286739)) (node (lf 11611185285) (lf 126450682986520) (lf 11611185285) (lf 11611185285)) (node (lf 97926090784102505085681668) (lf 1117019159478976588) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805726941351) (lf 7453250294686092181516) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1663115) (lf 3539321) (lf 8191291228506517274698) (lf 1663115)) (node (lf 103915460010125) (lf 8043744272225569259548) (lf 103915460010125) (lf 103915460010125)) (node (lf 6376005711) (lf 1103490771094913056) (lf 6376005711) (lf 6376005711)) (node (lf 202317723713616) (lf 7305703368091958116372) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 46732801155093) (lf 819754097556504628) (lf 46732801155093) (lf 46732801155093)) (node (lf 1482805) (lf 1008905279020564532) (lf 1482805) (lf 1482805)) (node (lf 14967038163) (lf 6051198663690790535176) (lf 14967038163) (lf 14967038163)) (node (lf 1941693) (lf 7453340372176197894166) (lf 1941693) (lf 1941693))) (node (node (lf 88521223348365) (lf 128649974677515) (lf 88521223348365) (lf 88521223348365)) (node (lf 34638576148527) (lf 131948912214074) (lf 34638576148527) (lf 34638576148527)) (node (lf 14967038159) (lf 7305793433487435923464) (lf 14967038159) (lf 14967038159)) (node (lf 3162395) (lf 7674728328156437577760) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597587) (lf 3490133) (lf 1071957878195994672) (lf 1597587)) (node (lf 8486322024707295297670) (lf 774704902915325980) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 56630687883331) (lf 1080989262411497556) (lf 56630687883331) (lf 56630687883331)) (node (lf 1630363545429098570) (lf 7674755338759085572108) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 385055) (lf 98965106622488) (lf 385055) (lf 385055)) (node (lf 4228243495) (lf 9150395803058917769260) (lf 4228243495) (lf 4228243495)) (node (lf 16040714439) (lf 1103496269055787046) (lf 16040714439) (lf 16040714439)) (node (lf 974947) (lf 7674737328758622568468) (lf 974947) (lf 974947))) (node (node (lf 47830836387863) (lf 1008906381149601846) (lf 47830836387863) (lf 47830836387863)) (node (lf 30239992635415) (lf 8634112153373526245428) (lf 30239992635415) (lf 30239992635415)) (node (lf 16644833494) (lf 828744803935240200) (lf 16644833494) (lf 16644833494)) (node (lf 17249018097) (lf 6493974574551758274586) (lf 17249018097) (lf 17249018097))) (node (node (lf 4228112407) (lf 1026943869403299936) (lf 4228112407) (lf 4228112407)) (node (lf 106115691421857) (lf 8043744292016778559552) (lf 106115691421857) (lf 106115691421857)) (node (lf 6913040483) (lf 5903624713299868942348) (lf 6913040483) (lf 6913040483)) (node (lf 3227943) (lf 7010555471708161441828) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074084997) (lf 3359079) (lf 891820490707484740) (lf 11074084997)) (node (lf 1515697) (lf 8043600157037493141532) (lf 1515697) (lf 1515697)) (node (lf 44535120453641) (lf 1103490769484300296) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175177963) (lf 7010456383720266088468) (lf 16175177963) (lf 16175177963))) (node (node (lf 11879456909) (lf 125353654517784) (lf 11879456909) (lf 11879456909)) (node (lf 62126769446957) (lf 1116987273641558060) (lf 62126769446957) (lf 62126769446957)) (node (lf 12396716473473078771784) (lf 1103490773108179006) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 1108019663920054450) (lf 6493974572352735019030) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1261025489527668744) (lf 5100863499) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 7010591510958326464662) (lf 1035927976699068470) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122060489244826) (lf 8191075019440519381000) (lf 122060489244826) (lf 122060489244826)) (node (lf 3482023) (lf 7453250302382673575962) (lf 3482023) (lf 3482023))) (node (node (lf 123156108116112) (lf 810742494416699416) (lf 123156108116112) (lf 123156108116112)) (node (lf 9445602264933595480224) (lf 126450682986568) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 195719848542244) (lf 6272568601973985820684) (lf 195719848542244) (lf 195719848542244)) (node (lf 3424565) (lf 7674755351953225105444) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1368199) (lf 3441009) (lf 7453367415764194721854) (lf 1368199)) (node (lf 1053936882281627786) (lf 85767544733724) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1053955576127045770) (lf 1103490770289606676) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 132507192090855) (lf 7674584206371291693076) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 5570224147) (lf 981870486713761803) (lf 5570224147) (lf 5570224147)) (node (lf 132503030833297) (lf 819754093865517108) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698602707) (lf 5460866824533992112136) (lf 14698602707) (lf 14698602707)) (node (lf 2023607) (lf 8191102048734865047574) (lf 2023607) (lf 2023607))) (node (node (lf 1286173) (lf 123154631229516) (lf 1286173) (lf 1286173)) (node (lf 1116998273120780468) (lf 8486529194683838267446) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 53332690034767) (lf 7305676339897124077576) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211535) (lf 7231871362397781671968) (lf 3211535) (lf 3211535))) (node (node (lf 15235113123) (lf 117653516009496) (lf 15235113123) (lf 15235113123)) (node (lf 14161600707) (lf 981902372551442508) (lf 14161600707) (lf 14161600707)) (node (lf 61029808136231) (lf 7453178237092054122508) (lf 61029808136231) (lf 61029808136231)) (node (lf 3350935) (lf 7305793449980110340134) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1106053) (lf 3195211) (lf 7453367404769078444074) (lf 1106053)) (node (lf 125906229436549) (lf 1026938369496236056) (lf 125906229436549) (lf 125906229436549)) (node (lf 125357547602052) (lf 1080981565829988436) (lf 125357547602052) (lf 125357547602052)) (node (lf 16175128805) (lf 855785093665898508) (lf 16175128805) (lf 16175128805))) (node (node (lf 9887797112474035109892) (lf 3383707) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 8707655931444491223180) (lf 8412697168098940895260) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449731147) (lf 1103512761327796256) (lf 7449731147) (lf 7449731147)) (node (lf 132507192107217) (lf 891813891221798932) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 83418980840616371454885892) (lf 98961684070411) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1387137825643986964) (lf 963869282075836468) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16577716439) (lf 7010429355525432049672) (lf 16577716439) (lf 16577716439)) (node (lf 16577847487) (lf 7674728322658879438870) (lf 16577847487) (lf 16577847487))) (node (node (lf 720662262378037388) (lf 136348770959444) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11732417495893667069982) (lf 105558754033728) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6510223393) (lf 8781532959386884407304) (lf 6510223393) (lf 6510223393)) (node (lf 3293467) (lf 7674737335355692335136) (lf 3293467) (lf 3293467)))) (node (node (node (lf 872488965) (lf 3162463) (lf 7453367408067613327408) (lf 872488965)) (node (lf 12416589991) (lf 8412490002516081475612) (lf 12416589991) (lf 12416589991)) (node (lf 98531217821735768226848774) (lf 8486529212276024311894) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407546245323) (lf 5903633724897170210836) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1187979) (lf 9328607256) (lf 1187979) (lf 1187979)) (node (lf 11879702695) (lf 8412535047308448284716) (lf 11879702695) (lf 11879702695)) (node (lf 53331750412365) (lf 1103489672657010736) (lf 53331750412365) (lf 53331750412365)) (node (lf 679987) (lf 8781559987581718446100) (lf 679987) (lf 679987))) (node (node (lf 84023517546404981246148614) (lf 5100748811) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11437512784544503578646) (lf 100061195747382) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16644833494) (lf 7674521149379438624776) (lf 16644833494) (lf 16644833494)) (node (lf 17248952513) (lf 7305631313796454940698) (lf 17248952513) (lf 17248952513))) (node (node (lf 53330676293663) (lf 1117018060974129252) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115691323553) (lf 117653516157000) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504023779) (lf 6493920523659648335884) (lf 15504023779) (lf 15504023779)) (node (lf 3162411) (lf 891813892295540772) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221601413) (lf 3539303) (lf 1071964475802632260) (lf 13221601413)) (node (lf 1400875) (lf 85767544586268) (lf 1400875) (lf 1400875)) (node (lf 1477224663142154248) (lf 1103512759717183496) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 16175177901) (lf 6051252713483388846100) (lf 16175177901) (lf 16175177901))) (node (node (lf 14026940553) (lf 131950455947288) (lf 14026940553) (lf 14026940553)) (node (lf 1369155863667154990) (lf 1035922479140995116) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 123159329751184) (lf 1103492972534120516) (lf 123159329751184) (lf 123159329751184)) (node (lf 2023543) (lf 7453205264187376533526) (lf 2023543) (lf 2023543))) (node (node (lf 50031738724379) (lf 5637734411) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076653869361651826838) (lf 981884780365381686) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794715) (lf 7231862342004387381256) (lf 794715) (lf 794715)) (node (lf 3211529) (lf 936849887898239002) (lf 3211529) (lf 3211529))) (node (node (lf 1335331) (lf 1026915279751708696) (lf 1335331) (lf 1335331)) (node (lf 4765294659) (lf 1117012562409111624) (lf 4765294659) (lf 4765294659)) (node (lf 15906676963) (lf 7305586270103599759372) (lf 15906676963) (lf 15906676963)) (node (lf 3408183) (lf 828759099599880230) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1188963496369373188) (lf 3391859) (lf 8781560010671462629438) (lf 1188963496369373188)) (node (lf 26941055131661) (lf 1026906483658948636) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388921925) (lf 1103472078725873686) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175194343) (lf 7305658332095684329492) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161191059) (lf 1053928084040663068) (lf 14161191059) (lf 14161191059)) (node (lf 132504104607889) (lf 98961684119604) (lf 132504104607889) (lf 132504104607889)) (node (lf 14698569875) (lf 6051162634893771505672) (lf 14698569875) (lf 14698569875)) (node (lf 2039929) (lf 7453250300183650320406) (lf 2039929) (lf 2039929))) (node (node (lf 15944730714125) (lf 128649974611979) (lf 15944730714125) (lf 15944730714125)) (node (lf 1414164371814629402) (lf 105558753935418) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 12913153249393756454942) (lf 7305703361494888349704) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326223) (lf 7453250305681208459296) (lf 3326223) (lf 3326223))) (node (node (lf 55528894275619) (lf 105557948629016) (lf 55528894275619) (lf 55528894275619)) (node (lf 8338874188302428700867) (lf 1035947767908483148) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16040911075) (lf 7231844329804901122060) (lf 16040911075) (lf 16040911075)) (node (lf 3522881) (lf 7453376409769309945894) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 286725) (lf 3227973) (lf 828759099868315690) (lf 286725)) (node (lf 10773348923200854310916) (lf 123151745351704) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 55530505150531) (lf 1035951066443415628) (lf 55530505150531) (lf 55530505150531)) (node (lf 16040911015) (lf 7453223273088327909388) (lf 16040911015) (lf 16040911015))) (node (node (lf 106507) (lf 3252619) (lf 7674755369545411149892) (lf 106507)) (node (lf 130304007577771) (lf 981870486714220572) (lf 130304007577771) (lf 130304007577771)) (node (lf 5167996941) (lf 1103492969447112726) (lf 5167996941) (lf 5167996941)) (node (lf 16040943823) (lf 7010528441314304147476) (lf 16040943823) (lf 16040943823))) (node (node (lf 14161240211) (lf 94567060308012) (lf 14161240211) (lf 14161240211)) (node (lf 3959873587) (lf 864790090139303988) (lf 3959873587) (lf 3959873587)) (node (lf 1761367) (lf 7305541231908302716936) (lf 1761367) (lf 1761367)) (node (lf 2040055) (lf 882806692101259286) (lf 2040055) (lf 2040055))) (node (node (lf 2214830093) (lf 117657073008724) (lf 2214830093) (lf 2214830093)) (node (lf 12685058221) (lf 117653516156986) (lf 12685058221) (lf 12685058221)) (node (lf 15101321435) (lf 891813890416492552) (lf 15101321435) (lf 15101321435)) (node (lf 3162391) (lf 891813892027105312) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1204359) (lf 3211601) (lf 8781559999676346351658) (lf 1204359)) (node (lf 10847144907794593103878) (lf 1053967664244621336) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 43435608825923) (lf 1080983764853276756) (lf 43435608825923) (lf 43435608825923)) (node (lf 2040039) (lf 1071957875780075532) (lf 2040039) (lf 2040039))) (node (node (lf 95118293049477) (lf 117656804573195) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288719403) (lf 8855473069064303984668) (lf 3288719403) (lf 3288719403)) (node (lf 14027448519) (lf 1103496268921569316) (lf 14027448519) (lf 14027448519)) (node (lf 16175177937) (lf 7453340371076686266388) (lf 16175177937) (lf 16175177937))) (node (node (lf 98966516703378) (lf 1026919680415924276) (lf 98966516703378) (lf 98966516703378)) (node (lf 101716973625493) (lf 1053941275965423668) (lf 101716973625493) (lf 101716973625493)) (node (lf 122609976631495) (lf 8191020976244990836744) (lf 122609976631495) (lf 122609976631495)) (node (lf 140753998954686) (lf 8191246163922941165590) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 2214846491) (lf 1117010364392734806) (lf 2214846491) (lf 2214846491)) (node (lf 12819292335) (lf 981890277923520576) (lf 12819292335) (lf 12819292335)) (node (lf 123710025113761) (lf 7674755336560062316552) (lf 123710025113761) (lf 123710025113761)) (node (lf 3277089) (lf 7305658340891777351716) (lf 3277089) (lf 3277089)))) (node (node (node (lf 2483134469) (lf 3514795) (lf 8191246178216592326704) (lf 2483134469)) (node (lf 12416589989) (lf 8043591149838238384156) (lf 12416589989) (lf 12416589989)) (node (lf 963883583311200390) (lf 1103464381204840456) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 131407411765419) (lf 7305586274501646270484) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1695883) (lf 9328754712) (lf 1695883) (lf 1695883)) (node (lf 16040452267) (lf 864785691555921964) (lf 16040452267) (lf 16040452267)) (node (lf 53331750395977) (lf 1103512762401538096) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007219) (lf 7231817313704694988822) (lf 2007219) (lf 2007219))) (node (node (lf 117657878806662) (lf 136348770959418) (lf 117657878806662) (lf 117657878806662)) (node (lf 105015777091735) (lf 8043645207327418089526) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232909905947) (lf 6125039683181291503624) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227907) (lf 7453223280784909303834) (lf 3227907) (lf 3227907))) (node (node (lf 10625756967207516225564) (lf 85767007469592) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115288670369) (lf 128649974612040) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504007363) (lf 7453151215494289850380) (lf 15504007363) (lf 15504007363)) (node (lf 3178801) (lf 7453340379872779288612) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1105927) (lf 3162479) (lf 936859785516154954) (lf 1105927)) (node (lf 90068884532267570048622602) (lf 864776895462899740) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 99740291179273090748661770) (lf 134702523580428) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856897103) (lf 7305631310497920057364) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1204243) (lf 85771235573788) (lf 1204243) (lf 1204243)) (node (lf 16174686383) (lf 9150548925446248644652) (lf 16174686383) (lf 16174686383)) (node (lf 5839167571) (lf 1103503967784779846) (lf 5839167571) (lf 5839167571)) (node (lf 7986798647) (lf 7305649325995941199894) (lf 7986798647) (lf 7986798647))) (node (node (lf 85232590957989897477251082) (lf 9060384844) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953526455) (lf 8412679167994082541622) (lf 12953526455) (lf 12953526455)) (node (lf 794701) (lf 7305658325498614562824) (lf 794701) (lf 794701)) (node (lf 3178765) (lf 7674728324857902694426) (lf 3178765) (lf 3178765))) (node (node (lf 6644097059) (lf 1026919677798285336) (lf 6644097059) (lf 6644097059)) (node (lf 6644359235) (lf 119852807913548) (lf 6644359235) (lf 6644359235)) (node (lf 15369543845) (lf 6125012663782550487052) (lf 15369543845) (lf 15369543845)) (node (lf 3391803) (lf 891813892429758502) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 155659) (lf 3227975) (lf 909828291207708714) (lf 155659)) (node (lf 15369281699) (lf 136347495530520) (lf 15369281699) (lf 15369281699)) (node (lf 55531042054213) (lf 1035953265466703948) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143526567) (lf 7453232280287582666764) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1155211) (lf 3449251) (lf 8191264204709729747014) (lf 1155211)) (node (lf 97318390243469) (lf 1053928081825890332) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 1103478676466827296) (lf 1695823) (lf 1695823)) (node (lf 8855513644349823500462) (lf 828759098391920660) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 29139004465171) (lf 963864887317676076) (lf 29139004465171) (lf 29139004465171)) (node (lf 12282388643) (lf 98961684267060) (lf 12282388643) (lf 12282388643)) (node (lf 12618104422856248672326) (lf 5534689829625983565832) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2105533) (lf 999900282413105174) (lf 2105533) (lf 2105533))) (node (node (lf 86322065875085) (lf 125353386082388) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564735) (lf 117653516222522) (lf 1564735) (lf 1564735)) (node (lf 122610245099727) (lf 1071957875511640072) (lf 122610245099727) (lf 122610245099727)) (node (lf 3293463) (lf 7453340377673756033056) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1335435) (lf 3342673) (lf 909828291610361904) (lf 1335435)) (node (lf 12282355879) (lf 6715389547731715719196) (lf 12282355879) (lf 12282355879)) (node (lf 56630687899719) (lf 1053965465221333076) (lf 56630687899719) (lf 56630687899719)) (node (lf 136355549855972) (lf 8781532961585907662860) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 774704907479523466) (lf 85771235328024) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 3154468903) (lf 8043591158634331406380) (lf 3154468903) (lf 3154468903)) (node (lf 14966972619) (lf 134702523793446) (lf 14966972619) (lf 14966972619)) (node (lf 16174948529) (lf 7674728321559367811092) (lf 16174948529) (lf 16174948529))) (node (node (lf 1237015) (lf 100064886947894) (lf 1237015) (lf 1237015)) (node (lf 9002857884217955877012) (lf 8486484157588052852788) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116066455) (lf 6051207670890045292552) (lf 135804116066455) (lf 135804116066455)) (node (lf 2105585) (lf 8191291199919214952470) (lf 2105585) (lf 2105585))) (node (node (lf 2080595991) (lf 1053962168901124186) (lf 2080595991) (lf 2080595991)) (node (lf 175926223028272) (lf 1053947873035190336) (lf 175926223028272) (lf 175926223028272)) (node (lf 141302345375905) (lf 8781650052977196253192) (lf 141302345375905) (lf 141302345375905)) (node (lf 3227941) (lf 7231889378995314442276) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630814725) (lf 3457381) (lf 891817192172601406) (lf 4630814725)) (node (lf 1515685) (lf 819740899189112860) (lf 1515685) (lf 1515685)) (node (lf 8486466157489704943750) (lf 1103478674856214536) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1071986469458493610) (lf 6272586620770541846548) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 927837190414745734) (lf 119855827861528) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 1450033) (lf 94563637755948) (lf 1450033) (lf 1450033)) (node (lf 12396644407632502292552) (lf 134704134553680) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1859795) (lf 8191048005539336503318) (lf 1859795) (lf 1859795))) (node (node (lf 13745439023113) (lf 963875882433953856) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015642841239) (lf 100061195894838) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245001371) (lf 7305631303900850290696) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326211) (lf 6494019610548032061466) (lf 3326211) (lf 3326211))) (node (node (lf 123708011454621) (lf 1035913683047514136) (lf 123708011454621) (lf 123708011454621)) (node (lf 7121298999747529801888) (lf 119852807913544) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 8634112179769926238370) (lf 5682272791614206427148) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3309873) (lf 7453376408669798318116) (lf 3309873) (lf 3309873)))) (node (node (node (lf 581639) (lf 3342703) (lf 1071971072872398928) (lf 581639)) (node (lf 783720904639398026) (lf 85767007830044) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 129207314800843) (lf 1103469879568367636) (lf 129207314800843) (lf 129207314800843)) (node (lf 13503521126143666798638) (lf 6493992585651732906004) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 5570207763) (lf 85767544340491) (lf 5570207763) (lf 5570207763)) (node (lf 16174686381) (lf 9150566939844758159404) (lf 16174686381) (lf 16174686381)) (node (lf 5839151123) (lf 1103512764146368586) (lf 5839151123) (lf 5839151123)) (node (lf 16712130743) (lf 7231871356900223533078) (lf 16712130743) (lf 16712130743))) (node (node (lf 119857237680266) (lf 119852807847947) (lf 119857237680266) (lf 119857237680266)) (node (lf 136902151184565) (lf 9150566945342316298294) (lf 136902151184565) (lf 136902151184565)) (node (lf 630813) (lf 6494019600652427411464) (lf 630813) (lf 630813)) (node (lf 3293453) (lf 7305649331493499338784) (lf 3293453) (lf 3293453))) (node (node (lf 15235063971) (lf 981884780365135896) (lf 15235063971) (lf 15235063971)) (node (lf 14161584323) (lf 128649974677580) (lf 14161584323) (lf 14161584323)) (node (lf 61029808365639) (lf 7010456379322219577356) (lf 61029808365639) (lf 61029808365639)) (node (lf 3244351) (lf 1071957877524906022) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 548883) (lf 3457353) (lf 7453340383171314171946) (lf 548883)) (node (lf 15369347237) (lf 131948912214040) (lf 15369347237) (lf 15369347237)) (node (lf 97926681079912863791333380) (lf 1117024657037197388) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407143297191) (lf 828759097855049740) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1155085) (lf 3187075) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 8486466129995403804700) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449747535) (lf 1103492970118201376) (lf 7449747535) (lf 7449747535)) (node (lf 202317723713584) (lf 7453277320681902964756) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 46732801187861) (lf 98965375107124) (lf 46732801187861) (lf 46732801187861)) (node (lf 29140480991253) (lf 1035926877187440692) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430134471) (lf 6124985639985762959368) (lf 14430134471) (lf 14430134471)) (node (lf 140753864851644) (lf 8191210135125922136086) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 103914654638229) (lf 128652189450324) (lf 103914654638229) (lf 103914654638229)) (node (lf 34638576148511) (lf 1026938369496236090) (lf 34638576148511) (lf 34638576148511)) (node (lf 1008928926708973774) (lf 7453367386077380771848) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3195163) (lf 8191237162221244547104) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597603) (lf 3539285) (lf 7305766433879904206896) (lf 1597603)) (node (lf 11879637157) (lf 774704903452196892) (lf 11879637157) (lf 11879637157)) (node (lf 98530627489893313900199942) (lf 1117018059967332436) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1630363545429098538) (lf 8191264172823892541452) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 647199) (lf 98965375057944) (lf 647199) (lf 647199)) (node (lf 7449468967) (lf 819749695282135084) (lf 7449468967) (lf 7449468967)) (node (lf 16040845519) (lf 1103512761730449446) (lf 16040845519) (lf 16040845519)) (node (lf 974899) (lf 8191246162823429537812) (lf 974899) (lf 974899))) (node (node (lf 47832447000599) (lf 1008906381418037302) (lf 47832447000599) (lf 47832447000599)) (node (lf 34638307581975) (lf 9150639001836842729524) (lf 34638307581975) (lf 34638307581975)) (node (lf 1835222) (lf 7231799291609604079624) (lf 1835222) (lf 1835222)) (node (lf 17249018081) (lf 828750302701420570) (lf 17249018081) (lf 17249018081))) (node (node (lf 6375596055) (lf 1035951068658057312) (lf 6375596055) (lf 6375596055)) (node (lf 106115691389105) (lf 8855401031261475225664) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181475939) (lf 6051198665889813790732) (lf 7181475939) (lf 7181475939)) (node (lf 3260711) (lf 7453277329477995986980) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221568645) (lf 3408231) (lf 909834889216999492) (lf 13221568645)) (node (lf 1450121) (lf 8486322014807327686684) (lf 1450121) (lf 1450121)) (node (lf 44535120437257) (lf 1103492968507588616) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726117) (lf 7231817312605183361044) (lf 15906726117) (lf 15906726117))) (node (node (lf 14026940557) (lf 126452897726488) (lf 14026940557) (lf 14026940557)) (node (lf 1369129474381430828) (lf 963864884029325356) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 132506252353743) (lf 1103492972131467326) (lf 132506252353743) (lf 132506252353743)) (node (lf 2040053) (lf 828750302432985110) (lf 2040053) (lf 2040053))) (node (node (lf 1269787) (lf 9328754760) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925158) (lf 1053942375476985910) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122060489179290) (lf 6272631650169745866760) (lf 122060489179290) (lf 122060489179290)) (node (lf 3514795) (lf 7453277323980437848090) (lf 3514795) (lf 3514795))) (node (node (lf 123158188531868) (lf 94563100622872) (lf 123158188531868) (lf 123158188531868)) (node (lf 9445602264933327044768) (lf 128649974677576) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1603336999258325028) (lf 6493929530858903093260) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3473717) (lf 8191291207615796346916) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1630343) (lf 3457393) (lf 7453376422963449479230) (lf 1630343)) (node (lf 1053937981793255562) (lf 963856087936237596) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1053962173398212746) (lf 1103492969312894996) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16175194347) (lf 6272640663966070390804) (lf 16175194347) (lf 16175194347))) (node (node (lf 10134659219) (lf 981870490002604060) (lf 10134659219) (lf 10134659219)) (node (lf 12953460881) (lf 8043600170231632674868) (lf 12953460881) (lf 12953460881)) (node (lf 14430134467) (lf 5534653800828964536328) (lf 14430134467) (lf 14430134467)) (node (lf 16577781975) (lf 6494019608349008805910) (lf 16577781975) (lf 16577781975))) (node (node (lf 18143888236565) (lf 125353386082380) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638576050203) (lf 8634103147273783115830) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690001951) (lf 7453250292487068925960) (lf 53332690001951) (lf 53332690001951)) (node (lf 3244303) (lf 7305658338692754096160) (lf 3244303) (lf 3244303))) (node (node (lf 8338730055520019054755) (lf 119852807700504) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15235342531) (lf 1008923970718318668) (lf 15235342531) (lf 15235342531)) (node (lf 65427854647335) (lf 6272613637970259607564) (lf 65427854647335) (lf 65427854647335)) (node (lf 3375425) (lf 7453367402570055188518) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138821) (lf 3244363) (lf 7453376411968333201450) (lf 1138821)) (node (lf 8412526040113556504708) (lf 1008926169741606936) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125357547602052) (lf 1008926169741606996) (lf 125357547602052) (lf 125357547602052)) (node (lf 16711999717) (lf 882806691430170636) (lf 16711999717) (lf 16711999717))) (node (node (lf 9887797121270128132100) (lf 9059893259) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8707709976289488486540) (lf 8855419025868775440412) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6375989319) (lf 1103478676735262756) (lf 6375989319) (lf 6375989319)) (node (lf 132507192107185) (lf 909828289731313684) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 99516339626131) (lf 98965375320116) (lf 99516339626131) (lf 99516339626131)) (node (lf 169328347742228) (lf 981883680853753908) (lf 169328347742228) (lf 169328347742228)) (node (lf 14967038103) (lf 7231790284410349322248) (lf 14967038103) (lf 14967038103)) (node (lf 16577716415) (lf 8191237156723686408214) (lf 16577716415) (lf 16577716415))) (node (node (lf 846764701413228692) (lf 981902375839809622) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 11732412989545260630046) (lf 963875879145537600) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101321425) (lf 7453376393276635529224) (lf 15101321425) (lf 15101321425)) (node (lf 3326235) (lf 7674755349754201849888) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1409359877) (lf 3244383) (lf 7674728336952530599984) (lf 1409359877)) (node (lf 1450151) (lf 9150359765465805717532) (lf 1450151) (lf 1450151)) (node (lf 98531217821735768159698950) (lf 9150639022727563657306) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407546245291) (lf 6272568606372032331796) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1187975) (lf 105562176487448) (lf 1187975) (lf 1187975)) (node (lf 12819243183) (lf 94563100737580) (lf 12819243183) (lf 12819243183)) (node (lf 62127843434573) (lf 1103490772168654896) (lf 62127843434573) (lf 62127843434573)) (node (lf 1666396739890462770) (lf 5903651740395191353366) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 84023517546408279848181766) (lf 5637619723) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11437512780695877238806) (lf 981884780365168694) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 2031840) (lf 8191029983444245594120) (lf 2031840) (lf 2031840)) (node (lf 17248821441) (lf 7453205266386399789082) (lf 17248821441) (lf 17248821441))) (node (node (lf 35736342732825) (lf 1117021359777448042) (lf 35736342732825) (lf 35736342732825)) (node (lf 141300197744801) (lf 119852807848008) (lf 141300197744801) (lf 141300197744801)) (node (lf 15772459235) (lf 828743704692031500) (lf 15772459235) (lf 15772459235)) (node (lf 3195179) (lf 909828290805055524) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11074183301) (lf 3359083) (lf 909835988728627270) (lf 11074183301)) (node (lf 32438747504683) (lf 963856087936090140) (lf 32438747504683) (lf 32438747504683)) (node (lf 1477224663142137864) (lf 1103463281961631756) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 15906676909) (lf 6272613642368306118676) (lf 15906676909) (lf 15906676909))) (node (node (lf 11879587985) (lf 136348502523928) (lf 11879587985) (lf 11879587985)) (node (lf 11879702701) (lf 1080958476085788716) (lf 11879702701) (lf 11879702701)) (node (lf 131955422773392) (lf 1103496271069052996) (lf 131955422773392) (lf 131955422773392)) (node (lf 8121147495) (lf 8191075027137100775446) (lf 8121147495) (lf 8121147495))) (node (node (lf 32437673615379) (lf 9328820296) (lf 32437673615379) (lf 32437673615379)) (node (lf 9076653868811560468630) (lf 1008906378532257846) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 745557) (lf 7305649318299359805448) (lf 745557) (lf 745557)) (node (lf 3227913) (lf 999900282681540634) (lf 3227913) (lf 3227913))) (node (node (lf 2617548835) (lf 1116987273641295896) (lf 2617548835) (lf 2617548835)) (node (lf 5033730115) (lf 1117015860944044104) (lf 5033730115) (lf 5033730115)) (node (lf 15369789637) (lf 7453160222693544607756) (lf 15369789637) (lf 15369789637)) (node (lf 3424567) (lf 7305703377987562766374) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9740205143286557491204) (lf 3424627) (lf 7453376426261984362564) (lf 9740205143286557491204)) (node (lf 24741897609229) (lf 1035913683047907356) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436448843) (lf 1103478675795738646) (lf 5436448843) (lf 5436448843)) (node (lf 132507192058031) (lf 7453232284685629177876) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10403111059) (lf 1080949681804935196) (lf 10403111059) (lf 10403111059)) (node (lf 8855301943827497320592) (lf 981883680853540916) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 981902380672499858) (lf 6272523563778688778248) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 25233924214) (lf 8191120063133374562326) (lf 25233924214) (lf 25233924214))) (node (node (lf 1946378261) (lf 128652189450316) (lf 1946378261) (lf 1946378261)) (node (lf 1414162721943142426) (lf 5100863546) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12913153249393488019486) (lf 7453277314084833198088) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3178773) (lf 7231916398394055458848) (lf 3178773) (lf 3178773))) (node (node (lf 29140078338053) (lf 105558217064472) (lf 29140078338053) (lf 29140078338053)) (node (lf 1613893) (lf 1053962166686400588) (lf 1613893) (lf 1613893)) (node (lf 15504007367) (lf 7305631306099873546252) (lf 15504007367) (lf 15504007367)) (node (lf 3547567) (lf 7674737338654227218470) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p39092 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x203c03f8009086d490e05d87730eee225c443875b101e490c21b447b812a11ea923c075057a033a922c457099d48fe0d88089247d490e0048080a4830cdc89e523f81e248f619b91aaa47709a400a8162a47300f404f5237a35e1f02919c49100d20f8c919523580d248ce22a8438a4632094268512fa25e02ea917c60b089948b62d584dc8efb1df405d522b81761dcc44b875b010148a603481510275489e0b1856302d148963198468a4470e440e150bd8b3642f2910d1af1051487e3b980baa25344a41135207a40e02ea43ec89b10fa1afa8efc09b23be1ee290ec3eb0835483e034920ea4370ddc1cc5219a35e1f2a90bc59909b948561f58446a42701a4041521180b202aa907c04100f948360a882a92279482e0349156a4130eb416e51738b36135289ec06922e6210c3dc8225002a001c89e517380d21d8c3c79172a2cb459411452078ef21fc643587f0a40b03c40d7808b06ee0cdc0b191eb22d21e628a2c01b017645143a2520390861f12900c0f723ff01cc28f8146a3f706c404491fa900f221c40351fd81ee470a40ac7f5102947ee1cc816323f31fcc8fbc8430f39462e8c580baa3eb1dd405d514786ee02ec8a38162a17b02ec26a90bd0ee547ce01f806902ee01fc8e48118a3e346c40e151ef80d2026c03f91eda35e1daa8f5c0f10271098e1bb8262a3d3022c13147e791361f9a8f3c86b0f85479641787f50ee1478e04d91e18f8a477e421876ea3bb023c06a828f2339476e44687fa8e9b1d344175141a282071a446c88f111947663bd80baa3af0c1418d50f58f7a43d416b51d583c646668cc9124a3a708dc1ab5117a22e0c628e8c1cf07a9473e1828318a39b1f643ff88952141472e0698876a3931e0444c875ca38f12ac06751c581a2461a8e1c073068e05128e0c3b921b146a618291a8a37f02ec8a287bea37b225c3de51bb82a201f28dcc3ab05b946de0f185f5045546d605d9165224946ce44387b4a3631e948d7c8870ebd468603691a0a35b05440e151ab80d602ec8b38140a3530c643f2837ca34f445c38051a58f7e45bc16c51a380a643328d0c03f00f91da644c8768a243448416c40ad811e02b20b0c7730f7a02ec0b08268a2631afc8988848a33f035c8cec05b0151466e045806d03c645f48ccc265232f1ecc8cac8990f7d45968b287b4a327073c1ec5191811e016c056c0d70159463e036917c88ef025423b518d834e05e405d809d23171dcc44b8766a3130a0416c5187811e0144054516180a2014c0d14751902a1d3605d87510ef91d0e3d887b90e861d343ad881322c146163bb80baa2c345840405183910e203a8c0c7b122f945fe3dc8843102545f60f18226a2f709948bcc279015945de07091758b56076a8b9c07d000a04e28b8c09b05ae1da48b7c8990f9145b604a916b894a033a8b1d163017545a6443878aa2cf1e2c8b2c8870eed458e3bc90e902711f3e3a687cea2c3002421c515f80b6457604780ac90ef023c0ca8876a2b7225c3c3515980d601040a8915780fa447e05d911f0eb54556435879aa2a743dc16b5151811e02aa89cd1390f61453e0d78138a29b225c3d8514b91321e5a405c8971015452605d91478f2e451644c8774a2871e840e2512fa25e1dea8a0c0bb223e1e820b7c09102dd44fe07b81448f1b1e3443587b6a27b04e403e913b8f0e44e644b875aa26f070c08c91358f4644ce44c8780a263227443d51278126449a86fc09521bd44be112912d8e9a1ee2895c1cf0b61218644d8860a2531ee405d874d0ef5449e162827282e702440b9512583c608920b9c0ff02e5448e16b912181761f1c88fc8970ee521de02c80a88eab1d5443b4aef95c2157c57750fb843643ea886c09102e51f8e397867d0e491d663ac87e28fcb44343f2511d8dbe1bfa88dc30522331c0c18d911791161f4e44d87d2a2271b6c8894753911a1d4c3fd83aea22b0e2438b450f8dca10bc287511386120caa888c1ef00711fde3fb87db913a1f6a887c6bd0679443644e87d0a2170c0c18d5109826e0cf243fc87f0d7d1e4e37587248eaf1d5c3c94839913a20e23eac88f0fa90ba617e82e9019d441e01980350b9d441637481370a21138e162826e89b7136c06184e2a2070084880c03508350a260f5828904dd43fe25990fe8a4f14ac2938108a1770fcc85d50ff8a36165a87ec095095a0fcc23d50fb8db60db41c08328a1f303dc09150f78f6243d644b87c6a1e712cc2958596a1e31ccc877c3830e2d43b603b84490dee111a875c81121d321ac3c650e7889243962ff86090da9438e06380cb007107be0f681ef0da9438603b84ad088d437e257847aa1bb0c9c09150db8e1214fa86cc0d903a5435e25b80cea1ab03f427f50d38952165a868c49109a5433e06c81d4a19b0364042c0710109432e193812c907b225c41e50c981ee0492863c5a7218b12a427050c3878a430606f82fea17f133c40590bd912e209285dc095095a11ca85cc5af0e2d16962d28716a15f02541f690aea16f129c85ac07707d61122859c4a709c142c603880dd010942be2528472a15b129c2234211843a084401c50ab870a1c5a854c2c704e5429e0f8826ea14b1c042ea90a39116212e44d884aa1431b8c38146b78e061adc18c509f85aa1a6284ec30707220dea84dc1f1058608d284cc4c9099a303284bc42f08b1) (ReplayFast.packedGroup 6 0x22643af87750f9201f404180bb05b2010c2168b46a1bb023c13c827b1f8e016c058444f80da4374227875b0bda225c8c050dd80fa010c90a9074967f054407881af011201b40b287990f2e221c44c875f0f161ed43ba87a300fa020c914822701760714021842b0bda130459f4795835e078c04482a900da034c3ca814f1d4e21de0ca8877080209e483d82650f7e22643ba87c924fa0b5c8cb90788f2b03c40d781e301120aa40368795233609942f687c10f7e1f14443889910861d7c3c587750f3a4684907807d010604ec05d81651d4e3f1c01d842b091e05d486e90772377009c01a84488f2b034c044808f04f209ec8e58fc71d4e016c8d080a90eb605d444b879502c92aee0448aba8dbb0f2c36e8fe11fb635a47a68ef301160ddc0d880f12376489a8cec08b011e09a413381e104f246747d451bb80d20ddc04582ab0f321e6c443886b0ebe1f0c1348267000e09e490891bb1ef1484603491cb24c639fa8ead1d502821e3c903d28f073d47562bc9207073d1b761e582b50dba0cdc7658f031dfa02240d8837703c609a43df87c51132210c3f6879d23aa3b748fcc3ad073547560d880d323aa0eac0e9808902ea06540b180eb1c91475615a839a8fe716ac27046dd856a01b436e8d451eae3d54765808b03c606d49069125227a3cfc3da814f110e396c3e091cb04f2099236ec2b500da02243f981b1056a023c8048efd1aee48347be913d01a6053c7448195242110062d181d4879710041e586dd1fc23f6c6b48f4d1c1e0aac0458377036200f413e82670f7e1f1444c88430eea1fb43b7809b02ea05e47bc91d5200a47e41d58b72a3f30aac1cd51d580d20aac93e90030736465e1d58b398b56075a36ec33725223b2a1e5c401167210041e5808903621b747f08fdb1c1e0aac1bb827d04ce43fe3df88990fda0e7a5b9c5a303ad1b760d8808900da0ad436e8d7f20123c0c70d837703c603c401e82690f821efc44388990e8e1e2c3da87750036050411580bb16e30f6c21985070bda123c5b7d04316d701dc22746dd856a01b404486dd0fe70ddc0f187ab84d21f0444387b522491b7615a81b10112150477e8d771c2a48347be8b6b0f56168c36e81db21fe165c070901f0a0e408c249923e8f5706c415a913d029e3a24807920d1efa00f40368089204a1fcc2d685ab0e4e408c375927d06ea1dcc18a8327112e3ec43d581df050208123f9d0250fe60ad403681b10112075c0ba8b6f247e123c2ba849516e2408c94b80e109c12dbe2bc857301762dc43b99297112e2dcc3b382d501352dae07882b500da06c4044854107561fcc81285a30dba165c283839d028245a43f747f381e20ad403681b101120e743f787f3110e210c3c5877b028215e405d44019fe640e47b090171b263c54714806d055202240f181af01e200f413e826523361f043df87c50bda221c44c88430e8e1d7c3ba87c90ede006c04080bb05b2027c2008427168f130c59fd07520ee42dc83c43cba52a0f2c59ccf4d1eae37d47aa806d056a021c13e91d487974a54946808903624a4c0d88089056a0f2c8048f0306ee078c0788abb82d20f5e8f3826887970ad403681b115760eac59c83d7168e03c4906913d1efa053c1e585a3073a1fbc443878b0282141c384853c8dbb01b424784b3096e459480f85f5204d0f2e1e58557167e0db41b98af716de475c3ec87ff112a1c9c36e8702967306c40448d771a760ddc90d80f123f205a255dc2b50362022455d8b6b16720f5c5a380f1241a3df42d181d702ea05943cb88990fda0e7259ccd7706ee2ce25b5c2b500da06c404483ad168e03c45b58d771c2a3df401e85a303ae076c0ba80e102ca408c3cc87970f2a221c44c88970ebe1dd43b38081017612ec04e4b6b856a01b40d8808906ee4a2a5a3c2b500da022477e8ddf06ee449413e919704cd2aee2ab8b6b168e4a5c5b682d515761964328829f0d921c3c39352978cee1cbc3945295a52a3d3419b8ecaa52b02240d8929125273f847ed8ef31c1e0aac1bb80f104fa05a413391e7a3ce1e6a948c1b1011201b415a83371e0634ec77e8ddf06ee078c01e827d04d21f043df87c5110e2264421875f0eea1f243b7807d010202ec16c82d7013606fc247869109863b7479480e109bd4a367ad905125124a347f4528f90861fca1ebc2b500da06c490d83d722494a3615a806d036202248078f0b06ee03c4945d12502d247de8fb87b887af1ed444387ee879f0f5c38783cea5133fa4943c3371e15208e3fa8822a50b225c3ca51df8552449413e91dea507021c140804701354a0603a834b028946fe8df8268a153024c85450b180ae42c292ec07724b949fe0368226a4fb125405d527b8b5607523bcc779017549e602880d122b948160369204a4ef038c25380cea4eb038c939c4a9019d49c68c5809e85cf0b9c067478590d61e12937c45524db1a4c268526b875a070a934c0d70349499e19b9124a4cb022c8d55263829e01f2930c80b0eb51d46034808d0ea248ca92fc62509bd4976291814aa4b705d40e9522f80ea48ba92cc69109bd495e06084dea4ab17e443e8856a4a705d4055525187c648928b2d1650175493e1579124a49b038c924524b901a207644c881ca493024c15d80cea2cf037c06742f585ea033a407c0bb22ce04ea3bbc0bb0ee61ddc44b88870eb6)) (q (ReplayFast.packedGroup 6 0xfc03681e304fa09943e087bf0f8a221c44c88430ebe1ed43e4876f2342449416b809b021a0e4c0a2803524f944fe8cf82ab00e606c41bb913f028a0aac045837703c609a43df88990eea1f0444387b50e8e01b40d8803501ce0f5c94580bb22fa123c2f6928d02fa00fc00d8433089238c2946c5ed091e371c01e801b08661124759528b9a4605f4684513f8116383c73f827d01d605f413391e702c51e5e04187971eae3f84804808903620ddc15a81e304d21f14421879d227e3e048bc919f1d2d45e604480eb02ee058a89fc073028a0084073916e8f2f1e6c04187971eaa3f6c6bb81b1227e3df41d69179233e3a228fcc5cb0071467e07b923aa2f3054c0bb91f1234144fe0698cb91fb601cc0a2814b0042040407b8161033244fc1d5900f03b614cc1ba824f065d44fe03981450042052c069806d03620224155808f0a46147c80f9025093e45e489147bd8abe046a3cbc79b01061e5c039928b23f2351479f87bd227e396a3dec3ad0356078c036808b0556023c0a991a10eb61d7c44b88870ee61ef43d287cb017609940e481c3241209e413d84c502ea3d1c8cf8f6aa3f301cc946913f23f14a36155808b03c60ddc13487bf11321dd43e088870f6a1d7c3a381b100da03ac1eb81771aa200fc05d917d0036020424785ed07b610a42248f9aa3f30aac04581e306ee09a43df88990fda06c48fc8e68a5170aac0398d691e9a3de40d88377075a45ec89f8e7ea2f7054c0bb90d303851e5e3cd80830f2e078c1558073028a052c010803501ce03dc8b78e5b22f606e428f8f6ca2f7351401f81e301a6022c155808f00e645ec93ec1e300da022c3e087bf110e22643a3875f0f6a1dd400d808122fa02ec21485ed091e11247b4525387060a6a8b7c0d3011e494c1eb47978f36020c6b48f4d06ee06c40698073028a052c07380f71cfe1e5c01f806901160eac0e981db02ea058c3cc88870ebe020429185ab1ffa11548014797807e039c0108377036201a4069808b055605840ba81630f321e5c44388990ebe1dd43e4808101760b74247869109861fcc801479b8f3645ba8ccc08901ce03dc0b1817d1d2d45be12c902e8f37020c3cd916f2429461e1268fb0a2df0aac04581e3233245bc8c38df51e7e09f413287bf11321f2490d518783c60aac8c38e231f1209f40bc925aa4cf039c07b83d724c7498c0bc81771b8d498e700817d1cd1461e0f1918704fa09ec1268e06a30f0aac045837704d21efc44c87c90f82221c3d7921b1c02496c0be918700a639a292dc08b06ee09a43e288430ede0f5c002809aa4370aac90d518782ea38040be8e6901ee048c18a83271ee2011c102516fa2de078c04582ab06ee09a48c383d701ce48ee0398144a30f03440ba918704f209643df88990f920aac7c4921b875a0b5a8ccc1e301160aac03980d9028a039c07b9199243637d472d827d008a489e13287bf0f8a226442187c90ede0b5c04d83ab24b5486e0f1808b05560ddc1eb826902ea1efc86c88990f92486c711817d1d3d486e1d5824d05ae478e13e827b1c0d466603981450042039c01681e3055602ac0ba83d722df09647ad43d7811606c41bb83d702c502ae06c80aa8f370aac7ed8f4d03620ddc3cd8f79215b0eb41bb82ab215a3fa2869c08b0f4e1e8c43588990f861e5c91d50ad811609347d481e104f643d413447b9a2de1efa3cdc08b00e60514016802101ce03dc73f879b1c1e09f4022817d23c6099a3cdc0d901561e1e06c808b02ea058c3cd886b0f8645e4133408381061e1c3c547ab9f8e0934828478b84b241423c3c7871eae3f848048f03011206c41bb80f1056a078c19b82690f821efc3e288871132210c3c587ed0f3a21dc90d8163075606fc0ba90d91f011e1e1558787244e1eac7aa8efd1c2a02240d880f1066e1dec3d8cfb1049a403a3bdc06d00e2077c1408047044a1ee43d88843112e1dec3a5876f0f1e1f1c05d801b013e050416c83db086212fc283901f215a408a3d5d0d3066e078c045806d05561eac6fa827d23311eae19b81e3011601b415583770f55489e1558fdb1e9a3bcc707808b03620ddc078827d04ce1efc3e2889910861f243ce816302ea05e47bc80d905ae47ae1d581d28f0f1e1c8f5921584b2403a8f5c2ab23d63b2c19b81e3011601b489287b5110e1f04132827b24233d1c1268f5aa3d7078c045806d05560ddc13487c1110e1ed493390d384b23c2a5a3c05122a121de0d8806d066e47aa3c3c7871e991e562d390d28f0f3bcc07881b11fb60ddc04582ab079605d40b1879b10d61f0c13481e11f521b761268fe887970144068915081070f2c36e8ff320723d8480b8d931e2a01b4154808920a2078c0d7808302a2053c7c78ea701a621da041c795035e078c04482a900da020c5a34161811e034c055408382c23a9c02c81af03c60224154806d02ea06547c790dd241e01f404187871f8e010c06b907520f2115483b919787d646062f3841ca1bb06bc3af88870f4a2cfe2ae81c48f0f020c11382650f7e22643ba87a30f9202ec0e282d9091e1664260869109c241e2113c08f22f1058607881af03c60224154806d007e46843ad88970e821e1c3d88161003604ec113848f07b610cc283907700ee113a3cac1af03c60224154806d0f2a3e3c0a88b3f02ea2d1e86e919b04ca17b43e087bf110e) (q (ReplayFast.packedGroup 6 0x1b411287b7225a43a43b191d90282123c28380810e9610ac1ed8447203d1dee154824d0ef63ec28afc0f722f90d7605581e30552099c041833306ba37d413e90ad84ca1f048d9919886bb078c154835d04d209941bb827d1c51099e05580830666099c856477382a2453a133c2670156020c8af8f55202e35dc0d887731efa0eb48f88e89066621ec77e8059202e0aa480791df044a077c8f78fb0a3bf0eb43db87f107391dce15491df202e06c404483330f8a3a24075877323e548462d185ab204a1254811520d891e17b4216901f0a461132904d1a1240f1d6c3ae928522661ef63de8164a3e71f14744803f055201b411287b3225a1d8c8ec848f01021d141ed8427233a407a8efd01703620ccc77e913d029e3a243e2c0590f89457e05582a904ce020c19981e322be477c6c98f611f1e21ec3af91991e2a3a9c3d9919504ca09ec7e3805920a247be07b832702511fb613491950fd9477e0f182a9066646643d987b7232a1fc413483771e7e0eb40d5839ca2f71bec1ab515f83c60aa419980d322f646643d9919504ca09e413d915f1f8d46762918446a2f70ccc06981e3055246643d9919504d209941bb827904f6457c7a350f581d60f5a133c0ab01060ccc13390ada0723d5c8048ff385620ddc0f1878b84d20d763e091b304490d561aa86cd06b9099e13392148f0f089c16c426781560aa4041833303c646643d9919504d2099413d878b06ee4842055c08306663d347f98fdb1fc20ddc15880ab1c1e09f413387c10f86465490191af0fe21f243b7922f07560eb47bc8fe90f0e35a401e886f013605d40e980e120060b6426480808f0f383c7ed827d1e9a093486c8fa902ea07848db40ab9e9a3fcc0d88fdb05620ddc7f08083066602ac6b487871ef20eb41cc917b0fda39fc8ca805904d2099c00a827923f605d405847879e9a06c41bb90ad0f0e065473f47879e9a0ddc0d88787215b034c15881d3233a0eac3e187f107311e1e7a680eb03620ac41bb817502c6481c3ce40ab811e3d347f981b11fb60ac41bb8fe1215a01447bc80ab21ea39fc0758786a3ab06e48ea517b834e45ea3cdc2a70f3546de158925aa2e3021c8b8519b810e477a8b9c08724e144a60369128a2cb01b48b250e780ee439a3a8c4990ea11d0e0378742a2b306a48ac43d785620f5a131c08b04c5432e24a9172913b0aac904489b811a489244cc08d24a1225e2518580911f0ad491f488780de46da442c0eb23e5220e04391ee910301dc93b487f835248a243dc1a9241921e6249923490df021c91c486d855e466a435c05f21950206034808080fb01a403e407f80d201fa0b1c08902c508960368224813f021c04f4265811609920b2c08902c905a60448168887701bc21d443980de10e204dc0870135119e0468466886f01bc21b443f80de10fa21ec06f0879059e0448166845701b4115422980da08a20a0c06b028104ee035813a827b01ac09e413f80d604fa09cc06b027111960468464813b021c04e40a1810e0282134c08b04d111a6046846884cf022c1334867911e21fa42cc88f10b11f7e44787de909b223c426474f91361d3a3a3c8870e8d1ebe44387ae8f07221c3c14847912e487a3a0c8970e81206e44b88668fff225c40d47fd8ffe1ff23ecc7ff0fb120ee423883a906b211c41a4819908e20621f4c87907d1219643c886490b721e442d481790f2205a427c879109d200644e880090bf227442f4855913a21523fac7f510dd21163fa8844905f1fd441748098fea2022421c84310d913ce43584f2908321ac42047a790d61e9a3a2c8990e89201644c88048f5b22643d646bf910a1afa418c8830d7d200e44086be900321ec35f44f3906213ca1f4c80307d11d3e40083e880371d3c00d474b8e96006a3a4c74900351d1e3a3801a8e8b1d1400d47418e82006a3bac0690ee948be1bb81b105620e628f8c069034e054c01f81770ee94666036924ea29f03c4035914ea2fb0c9c02f8122a2f3069c8bc513f894e48ba271c09309c50a260498288a167037485950c781c2431a239c09508e502c604780b0865b1b6c196432f8db60cba23ac09508e911e604a8478846b01d411a4277812609da137c09304dd09c6049827084e7024c13950a78126429a13ac09304e9112603b8448829701cc0a540a9811e02a2057c08f015d05260398148828f01cc0a345eb8db217aa195c6db06550cc636d833086531b6c194416d812205b20b8c09102e1112e03b844a889b01dc226444780ee111a870c3f321c1449602b90cca13701d484d50f580a21f160ca81608f2f1cc438b410d859a471a041c083021a1e5c7f947bfa33e3a9a3cdd0f504c91e0624f879a8ebf069c075815302ee00fc8d0875d0ebe226444387810f4a046c2b281c48f37148c83b4797a33e3a9c7b0878b1b2640e480b807302961e5c0d9851f20f51e5e01f80eb03c60224154806d0a46147c83b80bb20f50436041879b0f2e04347ab8fe12012386c04481b1056a0ddc0f182690f8a210c3ce919924751ed6193805f01ee04a23bad1f100f905162918e30821b04347aa8fdb1aee467c7448073029605143b9c1df1f62093c807414580da06c4044803f01d60aac291851f203e409405dc49f017644a43b98775112e22643ad8745010210a400d410da33e0aac039808b227e396c7a68d451bea) (ReplayFast.packedGroup 6 0x321e914871698ef05848b892a11ee2016c00581e300da0a9c04580831cd203ac8d0803f0eb61d748a691bd0e8244cc112918f04ca09a42dd86e704f20de43e8817502b202a442380d710bb3e7c24b874f892a0cee7d187211f4105868b8800b03c6022c04180d302c21d3c8f580d303c60e3c74f80eb199a0cec7df805b1f5231dc42e81da98ef016c069808b0756089c3cd474f81a60ee40ed81d3032a06643a7915f190e016c63b4c8781a6053c64385ad23e21c5a756d1af010131de0698c7710bb16b48c387168e9f034c1dc81d3032a076c0f182a70e9e1d6c8a691bd044a0994199827b1ce60ea40a782cd0e623ba40a585a30a4a1c8a3a7c0d30772074c0ca81db0b560e3c75680eb007e053c040929f08ae1d3c22a827b1dd23f3c1a3925c8e9f078c03682a7011621b413291a50f8246cc3a382250b7610a437386930bf2215c42e874f0eb2443a94fc33b1fa93ab60f18e731d7209ec020886d234a02042f6869308ae115475e8ead1d6612d485a47d182321f4408d5291844e09920b0d29f2546016c95081e300da0a9c04587c502c23a7c0ba9290a5474a7c7df92a1854e09ec90f529f81a6078c15383b903b6074c0ba81950332493c8f8929f0eb6453411283330e621c5c36d86d706e94a7e06991f103a606640ca81db234231dc94ec5ad0e2d493e0f1806d054e022c927827b1ce64a4607591a1007e1d6c3ae914d237a1d048998225231e09a42dd811902361b9c1bc87d1a39e13ac40087d0a49f078c153921f04ca39cc3e091af234145c69279170a3c7205421c5171854e478c684827d22e24a42946c24f1ac1478e12c8251054e478c71191711f7d493e946924ea5370ea43799299859a1c8a946c08300160e3c94687c51a4603ac19d9291a522358294ac59903b54a4e16680cf091e12dc8ec81b31b51457e1a3915ea523093c6c4433b83c601b4153808b04f60cec025886d04ca1f043d791b30e8e081c10282250b760c0c37383b10ff2212c43e83e10ba54a36069927d80a2021293bc3dd087149c606683a8a4b71c64835429d8de61c8a14cc29d0e2a0a62927d24f1aa147ae8e5819504f247ac3cd51a5854e46941325251891e199c06782cd1f450c5e0f182a704f621b418b8264a49f09647c451df904a133a7d4c05b01a60a547bcc19901510c5e0f182a70f8246cc11286e70f5e1e0c901806d01160c5a779c0d322b939fe24f91d89c1f46643c6914e9ad30b340674409859a0ea218bc04b0e960814103811b0b760c5c20485d309d644c2418c83b1061099e1d583a88017002c7bc808304ce35a47d48e0f04fa05e401e809b0ed63fa48d791df00fa39fc0a891fd1de53ea67d48fe8a46b072426282dca0070a9c04582d70f361f2c0038ffda35e01f27fbc1a702ee00fc3ba4fa9a3be39fc8fe8ef302a2016491a827904f63ea491c817521ba01f490980431fee3ff405690029ffb11548cb8ffca47f0fac20f50dd81e205440d3875b250a43740b2523980b202c291ac15100d2069c153808b02f648d400382650f8246548d787c923ea484c16c848f09861a44801923781ae137a91ac1a702a203c459fc07d0eb61d8494287a7167e0592914c3bb0e5a0dd290fc1e10082481e132923700f9477e0d3817702a603ac01f920700f9401632c829e90d7011c0f086dd81364784132433b811609ec0f0879a8017020c19d8e0f04fa0a9c04591df1f5221ac73f817d008a026c3b58767235e46f4132800b0dba35a403e814f1fd23bcc1a3814b0a3e148c8028ffd0366127c423486b9fd2383c8ef8fa904fa0a9c04583b923fa09347798d6900d606bc01e921f01c2400c435817501361dac3b3876f235e211c3e7808109860b62912d13b00f9487e01e806b04fa0a9c04581d303b605d404d876b0ece1dbc8d788470f9e020416c84c30b56400a8efc27d054e45c602381e104ca480c3b791de86770cec04191711fd148561f883ef0da948360d98846a3e3016c8c3c29722b945c619983470f8a3bcc73f82591ad2053c01f878b80fa44ec8a7433b9fd2099c6b4808307721e2c19d87c51cfd0cee1dc80d3071e074c0ed817506763bcc8afc14b20730ea416690178e621bcc2c58722867700fc07581af029e01f43ad875d22b644cc09c813b02320c0c374831906761ed63ed87d08f170a9c020827b03c209943e087af040a0c543bdc70906e9099e12c8fe881571ebc3e04083810602ac1338f57201240e40f182b106ee0ccc3c5435d82fa43d2133c2670156020c3bd835d202e403c70a8f7d075a3d540bc915f1f620ccc8b88d7710f647c477e87b51d1145c670a8f7d075a3d540bc918722bf0aa43d8c047050245c23bdc08301560d747aa82671c2a1dec80b83330f6235dc8af900ea3e7038426e511fa23e46828bed17b028d457e01e81b101120aa4036917d0f6644b43b4876323b2020424791f31f62457c04e84bb2046038490884dca3e700f43d987690502477e0c0809aa2fb06c41548333044a08a400a81df1f62457c01e8089055201b48be91f50ed2452c8ef517d807a45f43ad875d250a1da48ef517da41a02028afc17502fa457c74447b18f620aa402381df050208943d9914d0ed21f1c04d82d702ea0eac86c477ba02e0d5477e8333055206c404480f10ef635dc01e917d03be47be1278fb0a3bf02742b08164a2fb)))) (q (q (ReplayFast.packedGroup 6 0x3f2c90e8fce9fab09e491c45e9a3fa493c13c92a100b233ac7ea8f29064e21ec91c833302ea066c86e807d2452010c38b90870bd2087c94fc03708394a460d3806d054e022c948923102a6054472483470296148c2838eb309261154921529981763cfa949c227249f069c0f1806d054e022c132886d249e1f048ca85ed1e5246bc8b491f501e2484c43f848f085a141c226908ca5231d7c75c474fa30e0964041838f244e1d3c6a28e7324bb396c8fe8ecb02a24a841278f469ce7078c1538153007e4684950875b0eba3d1c8a691bd2266016c112918f04ca09a4373827923520c1c054837d02ea1fa408c87df01d20cf23a7d227230e020c18b874f0042016402d91c31ce6054c0a88e488e9f069c0f1806d0e9e47f492e928d82a23ca4946824f1dd14a36153808b04f6010413291a50f8246548d791f50986020292ec1e300da093c95081a71faa089c92752518e1214ea927c2a7011609948d287c1232a46bc8fa84c324251d3e0d3806d054e022c047923102a6054475c8e4900e60d1c0a5874f0a0e148c423877d1d661d6c40a84550102002421b5231849e39ce950924f02ee39ca913d18703c60a9c12c8083071e02ec6a28f3f0772076c0e987c502ea396c8af803f1d96053c07492a123421d6c3ae91bd226609a48d48118a40f456c3bf518780163d32826c48f092e033c166904ca2e3211c8a150ad908e48c2643c48f092e033c16690268ef7047c1068038862f02ec0058083062e321c06080d101ae369c0d381e300da0a9c045877b23b2211c89692030f9e1e841128265066609e41d483ab24720b740ba8693038e36ac2cd9170990f020c00580bb062e096402c81a703c601b4153808b240e489c6d391fd1a7603c462b8059054e49446b08327215a066c1138c5703c60a9c13287c1236608941998c86a15b01640f180a9230e09e419990aca4a3123c0f1806d054e022c13d886d04ca46942f687c10cce36ac3908da9093e367c85b8d970892013c1ed8746a44f016404781e300da0a9c0459207091e124c24b8d9f1b5601dc6b45207a3b2480c94851b98b3e146c2cb844707ea15628a0c1a70f821f0c8ca916922aa1e9c8fa8165038a123c2a085750b3236a439085971b56141c250813b1b3e14ac69d47a9908619ba3a7c48f1d72125c6b48ebc862f069c03682a701160c5c06080d101ae348c6d381770e9e053469d834702960ea4291851f0756367c6d4849f0b3645023a7c0c1034e01b4153808b1c6e0ea41d581c30f421ea44238693092a1d3a8b8c7211b5138de19983471c1e34ea3d4c0c1054e1ea43d087cf237247aa18bc1bb03c60a9c18b8e3704ca09e413d927d1a4635840a6805b1a7602a41a3814b0a3e14940cf870f070a39fe94c83a89c6f023c0d381e300da0a9c04587c1232a480c8d991f5044a0ccc93e8d23029a34ec039814b0a3e4a4c6d484a31b5538d628f814a862f49f4691817701d60c5c946477b892a125c3a7cda90e4236aa0b0c3eb16d5051619991aa8177002c0f182a722e202ec0a28e0104fa00f413292030ede38d20a2c0bb22e2002c0418161018203840f182a70ef605148338e2304fa00f413291a50f82480c8d7876f010213244374145828a0a9c1dc91fd23d61d9c3a7827d007a38d6437856f01351d3e036808b1c6a377c0d783a90666466489691d9092a125c3a78e36828b078c15381451c4609f473f91bd04c905160f182a7077247ac3ad8e7f1b8e38d401f814f0102377c22a8347028a052a73fc75b0ece09f401e886f01364694040817d09923ae23bdc1e3054e1dec73f4e3980fa00f4711477ba5420a9c1dc91eb0eb601f471c803d23fa377c7038e0f064e0ccc3bd51eb83c64534801c2251f270ccc1d44e39a34201f401e8dc682c302ec8b8800b010638e40b04e7f9c4609f401e92069c73078c153833b1c72388c734c1e300da022c1dc91fd03b6377c2cc81af0b56168c71a8e37092a47643bc912d1082089409b857e9c73078c19d92a11c0e093c7114c978a52439a3a7c7211c7115e62958b6a82c3020c05d91710016078c19d8dc702c20ccc8cc912d0ec64684711814f068e377a0b0c00b03c645c4041833b01760584711433b854e022c13e803d244d05861dc81db03a6068c387838907520dd416686eb0b461c8a05dd1710016078c153808b0106058419d80bb1cd23e242bc80d70e9e3e7a3cdc5410f351d3e8fe8edd035e1d3c13d824f1ee11d3e0f1806d054e022c13291a5232a1a4c3a791f498ef44b473f457982c2020c04582a70016078c8b8833b017615e4734479b82ea05922bcd1fd1dba03c40d7805903c601b4153808b0f360ccc8cc87b30f6e44b48a5919521d247641328141091e09e428380a902ea05942a085791f421c842cb8fa30b3e125c7cf479ba3fa3b7402c808f044e06bc0f1806d054e022c43682650f3646948ca83ab23ea494406483a8817701b4075803f029e3b747c483470296148c28f8f9b1f4206cc05d433b82c245c4005808318ee3e2403691fd1dba383c19991fd1dba03c40d792a11ee2016c153808b192e030406b8f9f200605d47c9875b22b64a14423813b02ca15e424b833a9f2701f40218f930bce108a801d23904f2099c8014c97864e016c64b91870336321e643915ca3cf058c8f38268990f0a5c6435187864e48e4887c297052a) (ReplayFast.packedGroup 6 0x75c7ad800b03c60aa4041827d04ca480c3b7808b00da075c05d81a702f21f7c8ec86dd014201246c490572162419c25f91a48107075c7ad81d71c4602ec0d3808b00160aa403681d701060c5c6c4822702a6054474f8f0b01ee48ec0a391ff0666148c83485e9a33231dc82f4227834e17a41138f0b01ee199c06080d720ce1d7c9098455028e148c82f4667a5423efc02c915d199a078c04582a900da09e414a8265234a21b48ca91f50cce496a3cdd1b10389089e2f480592542069c7df82270182035c833875f00fa484c021845520ae465c82f475f81160aa40369228844f17a402c81a7044e04bc94945e98ebe3a7a18bc0d124f9075e04183170bd23f847ab90091c3602240eb8f81034e21ac6bf879b007a1f4474b91fd16e23c0a3e8c79b0fa121ae70d8fe1055e3d5c7c081790e9e09347db41d7a012078c7ab8089055e386c1dc886b1afe00f470a8e9723fa3c0c0d780f103ae05d436e827f16dd075e0f182af00da075c0e985ab0b4603040619049209647ac24a875b230a44a404087470bda10a41ed8449208538561dc8089055e01b43e8814f1e060d1c0a585070a3e148c82590430366127c3bc88410752030494a857e9aef481c08c46dd807a1b723e8c17d01d600f40f18089055e01b403e875b0eba45348de8741226646648c7826504d21b9c2dd827f06f21f42435d009055e386c12691c11f6e05d43a7c27f10d517a618b808300160aa42f48d771eaa37d40f1827d04ca1f048d7874f1cb647f476582591a8a00f40a8807c8e9f060c022874e9aef35dc7398e151efa054c0a88e8923fa3bf27bec03d02f2069c03e875d0ec21da43d38f6b813a3d362b381c49d770c141bd4e738552078c739803d0fbd39ce3af8dc723fa377c0a892a1049e381a6bbce7304b235da759c48b013939ce7598e731d7639cc01d82a9029a09646848d2304fa05e443580491ac2365c1938ebda20204a2759ceb31ce63aee12c8d091a7601148fe8d229d67078c154806d04b203c40448d0904fa05e48a082649ce7078c15487df04b234223efc1790e9f09f436e45e980160aa418b80830bd23d546fa8f3f03c609f413287c1240646bc3b7874f1a8a00f4040886f234a132419d80e11ed51d3e12691c11e8e05d443545e980160aa403683170106022405d8e151efa09646bb803d0bd21f7c77e834723fa052c744817d0a3e148c812901f0366127c42387670e9d1f7e1dc8089035e053c74491771c2a00f481187df108e1d6c040845708aa407480f87bd80c248722f4c2591aee00f4154807d0eba1da42f48efd23fa3a240be874f81360a048f745e9807a01f43ad83b9011201b40d788470fbe408c070921103b5002e7a6800b1fb50c5e0418259062e3f847ab90091afe1d3c7c0879b0bd21ef48244e0f894e111a3dec79b034e0224707807d0eb61d7494291331ce63c0c8fe8e9701d605dc3de4e7381122dc60788b709c1f035c15781e300da00ec021903d22ba09e4132886d0f8246542f691af23ea42dc909842d20852dc615781e300da01f43ad915b229a211c3a0813b16e2463a3cdc15302a23a5c8fe8f028bd3069c047879b1e0647f474b803f034e02241578ff700fa0eac3ad85e9018247aa3cdc0f101121e6c0208b6f849e3eda3cdc2af03c601b403e875b22b6453442387410276463c247849307b6141c5b7474f9eae40243a787c51e063a5c0a7803f0f3532e609d90e90e911e6e04481af0f36383c1998cb896df17b45b74cb987723304739819924e232e2739c0d303a532e66438cb89c93129c26e4cb981a6137a643c6ad0d4e1c5a3cdc3b901a6023c82485e9855e01b403e875b23d6211c064904c862f096404183171fb63d546bb806d055202242f48e8923fa3bf40d780f10f8a3df443d83330f36408c6438fb1064e016465c910f0159321e0a8806d03be483c02091590eb61d743a2848f22b645341ed813b24fe141c21a85ed16d6407a3cdd1fd1dfa3d540d7805901121f7c0a8884722b21d6c7d8807d2426010c22a901d232e407a2f4cf5501d600fc2f48f7d034e05dc0a992088bd317a481180d71eaa03ac04482a900da023c1dc874f1dfa06bc0a791a10eb6456c94288470276141c6439027094640942d387950f360762643c48f059a033c03b8721203e127c81245e99eaa0224154806d0bd23df40d3815323421d6c42387df892e12548138721204917a67aa8089055201b404780d30bd21d3c77e81af029e447a3a7c3b901a6457c0ed45e9990e124c03b901e852b0a5c14a8716862f17a406b918704b2020c1c79227062e35147398e5b00b247f476581a9044d0c5e2f480d7244e461c04183170e9e01640d380d7044f089c06b81e300da0a9c0458265234a465434891f5091e137a3a7c1a701ae078c153808b011e48c40a981511c9201cc1a3814b0a3e148c75d8eb3093e44a42fa810d1d790eee1dd87168bd31d3c069918704b2020c94c85e91a8a3dac92e80c103c60a9c1c7815323421d6c3b0914d237a47ac3d38225231e09a41d586e7060e0df43f487df067a16740c281a9038d17a63a780d32532461c04185e9062d48a63ad87610ec6211c8f587a70f9e0eac91a50dda3d61d6a843c3eb1fab146c22345e9834e078c036929123fa4a3494891fd00b2493c2f48fd502ea093c9508ee921ba01f4909804308aa)) (q (ReplayFast.packedGroup 6 0x1d6c0f191bd04ca09e412a8f8909e2113c74f44f181aa01648ae442d857e0abc1de90dd07d3483c12a83979ce63efa0acc1671c2a002c0ac8f6107d210b427883970eb513c67c08df4885b059c0ac800b1c2a0fa46fa82af03c610b4132827f1e8e091c7ad43e99ec20fa40d58f3f072e1d6c907807d1e8e00fc8ee81951cb50e5e15781e3229a46f48cc839704d10fa67b083e91e7e3d6c15781e309e21eac3ad8761229a46f43d39199244609a23d5d20f048e3d1a278c0d5055e05d48ee8f47243e09e405743c187821c5a1f4cf5b078e03547b082af24823b2c1f481db032a396c01f807d0eb645348cc83330296101637987310b161c9a0acc1671c2a002c0ac80d501be10147148f8f02f20abc3a78fc7048e4142219c03d08ae122c218c07f23da0272202cfe1055e078c1bb842d04d10d761ae8e2287d30f1c0e9415982ce385415781e3011601b40058431025e0fa40d884331c5200f403e875b0eba45348de8769226646641348265066605640af827f233e02743a08fc71d4e0f6c08d840520ea13ae0319180886706c47f082af03c6022c03687ab23963a9c075803f00fa1d6c3ae914d237a1d048999199231e09a42dd86e706f2056408d84eb0d7e1d6419e43e9801638540b38431055e078c045806d086610b4134837706f238a401e807d0eb61d748a688470ed244cc8cc918f06661b9c3df928507d110b6157808b00da1f048ca91af236647d403e9213231e123c021803d085a17b471690b51c6110ce0058e1502ce10c4278905109e20abc3d584331f1e04bc167844f1d4e01640548175167e407c15781e3241e1d6c8a691bd2332463c13486e706f20cf43fb83ae967f1dd412380411f8d113e075803f02ee2cfa219c08f00e60abc0f1808b00da472c75380eb007e01f43ad914d108e1d048c7848f07b610cc06790770582113c83e852b094641ea278c2af03c6022c03683771d2e09a40ba87c1232a47748d791b323ea483c03e9213231e123c021842d0bda3f2c85a8fce87d303ac0be874102ca027408d85bb086613c420283e886bb0d7474f4431855e078c2188f1506ee3a5c13481750f8246bc907807d1dd200f471b4431855e3edc89e833720a203c4218901f848e3f1a218c2af227a0cdc0f1808b00da0104907875b22b6453442387410276463c24783db0a0e10c42f68b6b20ed38de8ee8dde8f5709e4147921f1f8d059e70a800b02ce38dc3d550038d0e1c8a7edc3b7075138de12b8e369f631a443364e379b120edc15f8e3707513dc600e91509d13456c8a14dab857e0edc1a383a89aa319544fdc6770c9d21de0d381af1db9200e15781e3011601b48c291b3200512f60d9906882cf385415781e3011601b4005816701b6035406f80e31a8a364c6a88d091fc2369c1bb817921a6479c1348e89038a00148ca876723ea12f404e41678016059c3d5cd450aeb094c7ad41679c2a0abc0f1800b02ce15d47f087ab1006364c6a8837707ae3a2486980050ece3daa401c2af0e9e09241298fbe8f57025c15781e302ea05e49318d511f1e014c1bb82690f8245a43d788771dba499c12481231ee20c54023827f040915d615781e313f615d46c9837706ba48141348d231a761f047ed919e8aeb0abc3a787ab055e078c1bb83d704d2039c3e091b30aea200c91d49fb812e0abc0f1817502fa27ec6c9928b06ee09a43e187f1203d27ee81282af03c60ddc13487c30fe243641e38f551d3d15d612992892331059e70a82af03c6022c036800b13f63ec47f090271b2634246a88377240a023c86982691a7607143e1919500e616648aa91f502ce123c2a085751b5243cc0678d9f058212846d5502784ae002a7d8c9fb1c2a0abc0f1800b1f62364c684837707ae09a407587c31a461fc40ca901f9eaa074a7d8c9fb1c2a0abc0f18fb11c520ddc1eb920504d2039c6ef87c124763f6e8d988029f6327ec70a800b04a63ec480f8fda9f63002c12989fb1c2a3ec480fc195203b41440f18b4787ae03ac74f49fb8016385415781e3011601b44fd901f1fc22d1c6c98d0906ee40725a3cb4704a6388a812c25320a12d1e0ba8b46a0470bac8e2501f93f605d470a82af03c6022c0368fdb1b2634241bb81b1203b023c13487c1232a45a48fa8877091e34ec804c073019d3f6e70a82af03c6022c036800b00e23f6c7148377036209a48ca91f5091e22f40674fdba38a0bac86c4fb7836206bc78a49fb82ea002c1608fb11f6e364c68483771fb60a4c32789fa9f6f3edc9318ff780a602127dbc1751f6d3f860d881a71f1d3f6e0ba91c50152354402c81771a453ec60058fb103a53ede16f91c49f630b841e38e23238a3622358c6b10d561c5a7c0c03d00f93df615991849eaf033426e4f5587560f1c9178333233e4a22781c7330e493a5e744875b00fa001400383d69d130ddc1589285237a386c00a82689ce7035402d828f22b9386e1bb81b102c5385600582551fd135fe15f92748157078413280ab040d31de092812d01f60ca25b8c5c50ca12dbe1ee843683af19e4067400b83ae002c817486d8fea1eea086c073021921ae0a38035088d200e19991988fbf071404e87d18ed21e8a005c1d70016403a3afd215083d199e1a9834f0da915e6259857887d30fa440144bf859a435a113c4b30a56113205dc5bf0ca1020e3c1876a8017) (q (ReplayFast.packedGroup 6 0x150e0da8337027112f627a85830aa5113e28f8148873f03e40c4816c86f30124245809e8177195c05d415982da05bc08385528017002c0ac8e3686bb01748ae4349811201b415a81b1225d094e1de81da82b338540ac825306920d7479f815302a23d6c72d8ecb23fa3d840d580f723fe3db4157806d0116051c2918f69093e476489687be86bb0d241298e15055e01b4045815900160d741bc839f097a113c07b91fd2476051c8348f890666148c0d685e8897b480425482bf10ee38040a88f0b076e200c3908f2d094246e4791439f8016056470a825306920e7c1bc835d1fc20abc036808b097a03dc91d8147066646d42a1878120f5150e15781e306ee43fc13444bd9fc2038c0f1806d0aea38e424784bd02a23cac2518f2d0d4a137a25ec377055e078c036808b1dba15e47d0439f8692002c0ac8e1504a60e7c1ae44278b9a47e21cfd2011fc215d4213839e889f3804213c15104aa3c2a1bcc37906ba0abc036808b097a109c07b91fd028e41a47c490670a0e06b424a859b0ef221042a1857a884f0afc43b842702a23c2c2278546884f0afc2138612897b0d749008379057e21dc25e869f02a2151c785469f857e184e7c48547876e200a25ec85d02a21c843f6437986f20d721ebc3d7092a127c84643d7a12a124c847439b8c1a184c36a43799fc20abc0f1806d01160b3c1cd80f72476051c19985070df647fc7f990791f1e335c83d84950b3641448ec88470ef20d0c28c8523225a480c41288410daa41dc11582690af616cc22a88870bee0de42a3886709aa21d434b439b9fc20abc0f1806d011615d41bb8e390736113c0788151066e2aec8ea8fa08737078c157857506ee09a4901876f1fc201b471c848f07360eac1cf8151037e3ca43f683d709260b040028f230a361c6c25e80d51bbe123404e44bd80ee033c018808f16d6377c3f184bc873f078c157837704d21f0c3f88edd066e0e7a2bacf8f02a23c521cdc2af03c60ddc13487c30fe20e6a1aec25506b9109e7cf84951f410d7674f81531f110d26005834904aa3d6a1a4c00b02b23854129835d084e35141a444bda36e09e417f4427855e078c1de84bc8693002c0ac8e1504a60d7406f82af03c615d41de81d3032a065c1a484268b5f173c36a442781be0ef40ed873103a605d415f8e23167e1b742d183a904f21bd417f869f0e450d261ae80df077a074c0ca8175057e0abc8fe8b47035e200c1ae83bd057e0abc06f81d303b605d40ca91fd168e078c07883a906921cc42d18723091e0ccc036808b1cd247ac8cc803d0dba1d9c3ad912d0e9609e404e808107b6109c17f84bb211a19f4224457581be16bc3fb81d302ea41440f1806d036238e41eb80e701e2419c2ba8f0b092a051c29590688fef037c15781d302ea06543fb82af03c60ddc1eb826901e21f048d987bf168f377c3a782471dd11fb679484971e5916be15781e3097b0f1c3f6905086bb037c5a38d891a120d7415f83bd03a6076c2d385af097a068c1c590c307521a941a9872286bb36245a390511a8a078c69d835c9b132d1c1e38d4581be45d25a3c0df055e09545a382bf077a074c0ed8175097a388c0d1803d0716430c1d48691066647ac8cc87670eb61eec04e80810fea419c25d866f0d4641aa25ecd09057e023c804848f0b1a12f415f88029a1334247854b4784aa078c828835d04aa414469d81e301be074c0ba8b469a77078c157837704d21f0c3f881b107560e6419992871d3e48ec075802122dd34260a78e9e8fef091c714444f9e52125479542538016113c3fb800b1c2a036c7fb82528aeb4144833905f092638e2129c5750492036c157825324fa498c6d3444f9c2a0abc0f1800b01be34ec22791a31a112ce615f82fe8af303c419b91d51575113e06f81e30af2351459c8175089e0ef48ba4b39967236222bcc57501be15e40ba8253203a0afc1de81db0e62169c93e81a30716430c1d486a51ac31bd4391457981be094c0e983bd204615e269dc00b01be385415781e31a76409c684cd451b26074c0ba81951a121d3c6b082471b11364e1de8d930fdb0ddc3f68f549b4f388c3a78fbe9a77002c70a8d3b204e362269dcd3b04a6351269dc3c71b4e037c0f1825303a6076c0ba844f057e36ac69d81af0b4636a424a88029c5338a43a78fc69b4f369c129906687eb0fdc1fa86d49e8f205421b4b39878e2ce2753c08b0562451a74bc1251ce70e241944e3981160ac41bb91be9c6f09548074e31a27249fa716c33701d246643c681389c0f4a248284e0184aa3e226fad21508350f161e683c50e2d33362538448967f333438b47f784aa36223dfd1990666467a2bcd05103c60d72227cd9321ea348a1f4c6810e4505660ac900f04aa002a1cbc1df241e059e89c822482bf0c2419441599c2a002c0b3815902be3d6c1db82471e8e0afc15790dd241d057e1f481b3034e0abc0f1808b00da0e5c22788771c023e8401e807d0eb645348de918f04d217b40af87410e420f6c7d185f50af23e6a278c4b316d5113e227839784aa0fa41cb81a7057e0abc907875b23d60ef47c4442d82f2070a1f4c3e909e210b23d5c495108d10b62168e390ec21e9c3ae87691c463e2401e81791ed513c61f4844f885a0afc15783bd23d61d6c71c442d857e0edc12382af21ba483c03e803d1c0d0fa621682af07d2) (ReplayFast.packedGroup 6 0x38f418d47d5a4461f5245dc937116f159449747e98ce2210c8ec47d586da09e479c8095011e00b400f8093005e024409188b7078e0ee43ea87e904c222ec46d8deb1e8608e410f8de7017602644bf48db805a007c091808f06ee247c6e0827d1d2122ee1308279012a023c00f8093005e245445d893b022202ec6f7821f12720ddc1008e048fd30ee41e3802d003e048c04780930fd2245445d81111b76235604c892c8fd300b400f8123011e024c04887e91c22247c6dd82811c763a1c7368337047239da3f4cde91d823d3c7a9833705023d2411c8f408fab023c049809111ca238c18388d511b60dfc6f48f4f0fd20a043ea91ce91b709e404a801f012600bc1308deb11fa3d0c05d821e91ab22bc05e81d5012a024c20288f3026e236c130837711fa02ec46a48db817a025404980911dfa10042ab8eff0a9223da46ac8e304f2023c00f8093005e087c47d82011c0a3eb245bc36d06e6267445b88e511c6247c8e691d6916f00b400f836d024609e479c8095011e024c01780911bee09844cb8def1c9a373c6f1814d11b622dc05d821f11aa08046f2499786da00b400f81231bee0984047837702ba37ec1db83b3132e26b449149979cbe15b44cb49ad82ba00b400f81231bee098413c8095011e024c01789af11a202ec088821f135a080472e81791b6d393613e827f03063cd41238f309bdf023c0488db304fa09fc72882471c99379e6e78de7066e37ba708c08f012638440be8e829cbf025404980910ab2155c36786530e661c841ea4deb811e024413f827b1bd53816702827d1f69393e1308df69c87025404885870aad37de0498e4f1bee05e40be8e5e9bef393c04780931b7605dc6fb49af935e23f271fc1cf034125d64ba856512d538f608581a29c7738fc71d83b91c85247e71e891f116e045c465491f8226044448f4e3d915e238c08a88f09c7738ec6d881791c7938fe71f83771c7544263749108933b488c480856d1339488e1c2808f005a007c048836d0252068a7a1c08f012602446f28f4104fa3d0a903c7330e4d17f62fe86d49e7300b491d4f338706023c0498f3890cb197414f47eb90ca1faa727c08f012602446f48f330306393a4d7c15d135d27ee04a809313f53ce6175829e9cc716dc2ea4e559caa37ee9038e6302fa37ea72ace551e71487e04780911e6e37b40c18e529e7f1b6c79f521d812a024427a85588f6b47b4437433d8dc60c1c18d87b50679445636d9114a423023c04881a09f8f0e0c7e352098cee1aca72ace55030637ba903c17702f23702902c1f303ea1b52900c08b054e47628fcc0ad071645428f7c49907c610fc9258468a3d701b40ef8740a3d312741f185f5087d479e2fa843ca3c303c440751db9f4211ea8eac08d0936211a8e0c2b5037246128dfc1df040946e606a828522b946de3188270a36b3a8422b8e9aa34b12d422651878d5e45d625384de85070aec141916f83d609ba8afcf87205a413c446c2bf077a0ea23fdc3c7077240da21ac0f1035e01ac8fa918523561d148d9843504551ade1d887f90ff61f4c44686b6a28f01540424977a1461c024b2c96512a6103c4bb49658822102c4b25143890211f46e15039a072076a8a0c56117dd300e2b58c02a2731a5c897c75511211dd63ba8436a23f11cc329510f896a1c8a880c0e101a6372287fc51b07ee1c8c3068448a0a30ccc1dc86cd20a143d601e8481013943ce2a48464a1a709f486950dd80be04a286bc7670135434e04d91e123d1430e30b8234a0a30ea482880c103b542560d780f102c5423e15f83a8a0fb3ff43b5507b81260b140675079820a16448865077820a443283ac7450eb941ae01f807c901f01ac407505f80c600e2828c3a9059a162c826c7310e45412e2e390498df21b523dcc2a705ae1ee48f45043854e078413d8264a07b1a4c16e502f8a46409e07f8148a04b146c811c4b308993e3e2568f8ea03f0c241c4832aa03b0b141d44ff385263f8606a915c9f9f137c2d84fcb8b6a17527e3c2eb07b13ede10983289f471ce438b4fa189ea1552096c0f902d9049e0968021024d3e7e16382889f37195438b4f8f87e611227c4c84d10c5108e39a8716863b0c7435d85d88833106401284229edb01747b4c3ed08353d8e3ec83189ec31bec2984f5b8702086c1984f558e761c5a79fc3810e2d3cb6184832c9e570e041954f158fd21f548eb4f0b8b7e192a774c1cf07a53b7639e82f907b13b3e39e871685eb1b2c2a942e385c60bd2765c9930b613b163418681019e264c74fc4d90b6139a634180ce9cb7476c1d84993839a033a4bdc99312f538de166868e932715ac4c94e29860a0dfa70ac1eb04e1369e046808b1b4d380644688629b570bac1e84da9895213640674da78b6e18e26c9c4b10d1d3626379872a9a8b01b44099183225a34ee8c2801124fd3426046849d108d335e04780d3019d2d1e1f58446967f035c443c05d22a121de44381af10ed221e4438ec5036e3d8a443c1b5036206e47674877836606c478b48678ed2203242ec4390fef498404047f181c249ca3f6c18301351f462e2864a87330aac1d691d9251e0e623dfc4850092027a3c0c04308a610e43bad26100fd1d2e16086a50dbb12ac347469f81fe48ea2c7c58f0c2713d42a945e981fe05b22bcc09b0fa207122bac10502d9151e1d681ab0ee9))))) (q (q (q (ReplayFast.packedGroup 6 0x3c09d524b8b323d4a91ace3f1b4148c6013801d0e7a1c5c79f838502454456013801d0252445409252299032224a3a2c2a900ce47d48ec8deb0e8a44b42fb85f301e603d411288010262222437f88dea31b02248c65227856a4902911d21f1ca23b3a18fc7d3063d487e05f81daa40f00ac00e86d9083e31ca8e8cdb5035236c28e6c03d22ad472678381511f094606830914588a641627b8c02b003a460279ec19b015137fe05f8f708107060c0414df39be63cf40be8dfe9be7060c0bb8df2a20b258c29e50ef82a23e427b2d073111e3d92871c07700e63b6c0a78e66a1a701d403b80711ace0adc15a8da50e4236427dac3b903b53eb63178255049e17b46bd8d5d1f3f077c6f54f638056007432d841c9ea7258c29f4f4f819600ac6fb4f4987c6119279cc1af23c137ee2da85d28fab1f543824d419a82344c67a81791a2135066fd8cfb02fa35026fdc18302ee33e22edc2010bb5020e04e8083023537de32a84749b1f0adc1548d8f0d4635e24b1cdf70e12258c03b80710056007479c8d871bf63bfa79cc0710056007422a84511e713d1677f8d8690bb0064003885c9e87010c03f8417100a1d727a0c4571e313ce66fd8d849e6b01c46c24f3180ee3cc422a84571d553cc603b80711a42114468f4e7780e601c473b4131826604c48a24eff88aa115c82a4efd8eb6202c21b4ecd90ce0272763c02b003a3b062f1841e9d5b197c38b478187ba1e0245dc8bb1f953a4690c82d89cef397473b8d1b00e601c4743c14d1a6939de0398e5d00e2352a72fc027003a04941c481289cbb39740a881531c813976730814f1dad1e36115878d0281396e0a78f0c9ca302fc726c1db070a075271fc0cb1c7b02fc26e4e3b817e076c0ea83850196321c2704e3180e601c469f8d55029a349a6fbc7091bed38463e9831a9c0b05440a98e4a91af472403e48c191ae230421788cc92c7256c2b289629bef032c05f802b003a18b42708df71bf718ac20f4df780e2362c03b906120b2114c4ad862b12c9143e37288310a1d239606580bf11c937be3b0881108aa10dc004807e9bd70aa489447438e8649fa6f4c6cf0da607da6f3c523028d37960ef8de3856e49fa6f0c4cf1b9f3ab44144807900e207a695d0e308912dc625a84489647171432943e98e5e0fa2524c3ed08e527ee075817d02c9279e37a872493670ab48c249ad8a9a44320b1c37704fa26cc0b18005002a26b24d9c79d22aa480c3b68263000e026a4d7c54902d126b615390d2935701ac0db91d893430fec36a499f8a9e42ea210c061084126760c7812c932f06d40a0498d8bea02344c2c1e3225125fe72d870492eb0644096496d871625160d08941834a03e4886493b8962190c1fd8474927324e42b0855f17e124e6613856b180124de0ab837c926724cc49b89cd022a2a2a49bc111022e284a499c9e71492044c591491f80e6051c01680ce906f222c42585d28cfb19f4419c6f10e451ae637d86d48bb31cfc877431d881e0c7428286b90d7a176448f831a863b20cc41b884f0fb20c72497c40f124f16dc2e9490d8dea0e8c90348fd89ea154c7c7853091f710342e948f38e2a1c348e848f18b7e02ec7cf864a91d319942dc863491cf02540498b7091c30b3c34b48d5a0ba363c229906491a3358c7f284531fcd231e7ec8fe90c663fba45ec84d10e922ee7b18852915f22bc005446388c6415a457c08f01260bac10982988133084c198400b801602644a288db11ce15b44a048399c62020204cc5651281002e45d88bd11b620e400588e10ada2432005c6b50a66236c79c800b11e6026447e8261012622bc09b8ef8813314cc47980950062007c04980bb11f623c445788e9083e04dc2078f0680171ad446a853311b63ce4468854102ba02440478ded013200b400f8093024a487c2d585a31ebe002c4bf896d118e098409b8ec0801702f400f8085012a00c404980910c6202ec005841f12da231c09b892691a314cc46d8f39011e00b400f81251c86267c4c4897111a2026408981371b6120e645e88db10721ad44898901011e02444c280991c8626cc0ae8dec8fc71bc43f1492d871e1c92495c3810651240e1408e12917b240c90e892b117a2632495c903243a15942ae89889207240c4d08565130d24a62648694924f023c048890512e2255c2a48d2b1d9a115c7634905920a378423e8dda920b12042428f1c9207141c29b48e58d42138246ac0c5005e189c11a48bb91761ad448188db11ca057446a89049207390c49948d5811e024446a8dec91db37b413f8f44907320e448188ed124e15bc4b549279072240c2b688ed91e215ac47649158caa27ea481c8db131a15ac4ba48bd8abe26aa45bc201239d20e645b8095012215942ae88cb1312428490e85570ab222244c3857109ca20e488248b39cc2394c0bc8dbe8fab222c3e991d68d6b0dcc4ce87d5117a1ad4482836d120622cc18386e3121a045488c46b585d60e0c0478093053e0a6432c865f03f20db435a87031116212c3e991cf1252398c49346b58d6a1b8c48a8939239e175448fc84f0fad22f61b988bd1339245e10b829891ef0e0c047809305e62192471c08f0122068a3eac373133a1f5445ec8bd1255236e1c2808f012238fa45ec36d117a245c18188db11ce04448e6831a91b7245c181808f01220e14850888b0fa6) (ReplayFast.packedGroup 6 0x461403d91830e8a10fc00a822323550f061e483c08e9b1d342694d2983be0892693c18b22a1348e03a80771cfa0aa412a8e949a3b01dc03986cf0d9214c2686c6d3137b1b3429849bb893e019c0db850b114e26de1548847101e1d6c002807c936b339422b8cda934b009c00e83870716048a4d1c2af231d266606580bf1ec6137a4c7c027003a0c940cb8122931b05b46a147c98f5a1f224c5c0bf003a47e405689678cba1c5a4b2c0bf003a3cf24b1d1b324fd250e0648071005209e4137894319fa09ec67f49518dc6253e8d3910a928709f41408d568b4326944a782d5121d07fe13f8d6e83f700ac00e86d9083d03ce7a980f300e207ec0ff859f0b5636346aa80710b4209546c145a180e601c469f81a918b6032c05f85a109be249635392308b4301c403a8d6d05521c2403b8da318b6032c05f801d09be321c350832523f236bc1ba8d0d094217d428ec333010e45920ffc1fb00e207fc28e8dad08a205546cd451d81e63d4c0fd81ff0b46168428e8451124924d60aa8d84924b01c4015801d126a249420d8d84926b01d4038802b003a106c6b24925924a44540018493017e01cc038801d02aa34dc6a68709035222a46b989311f5a197c2f2915d1aba011c6824931855e01c4498492580e601c488a81551a6e35340d487091243124c0388067115235cc04582af108e1d9c49089251f5a24c634d8f4f1b3a26346cb4925819602fc038802b003a197c2f2915d08ea35746828d9704fe120404f49218caa195c7d648a9819201c401488a904e2195432b86411f5a02346cb48a98cbe19741468fad010e34122f8c027003a1b6c09445dd9cbe1c5a28ecf5301e607ec0388d8b00e21c2462c85a1004e007472f81290a761c5c190851d0a2a055436a8d990bba0cd64b28967081a263a0ffc1fb00ee01c46d0807103f601dc6d1802b004e07fc2f883350a2a13fa2f8c1fb08b701c403b8d870e120ce6283853a866b07ec03880771b0e1c247a98da30b4203cc62a8027003a0cd44d3851d1cbe04a44cc87170642055436a8d950bba103c4de433583fe07ec03880771b0e3d4c6d180f300ea359c0398d3900ce22a419c8335066e1bfc6c8888b11221f4c40b845b0b16229c46690d30e421c7c6d284970be221f41f08921064e357c02781df0261248649091d7128517c603b80750b6617c430d89a2915301c403b85a31a9e01cc69c81a911523644038807700e634e4013858b21a61c844538da5092e44348d580f11a8522a603880770b4201d46b380731a7203240138029071e162c49889e7128644346a1888f06ee12446ba8d9f0eaf191c13b41ff80e207ec03b8d871ea6368c38485830a7507ee7a980f3249607fc0fd45f7819602fc1f2c6a709bd07fe229845707fe032c05f807703fe167c673850883ff01dc0398027003a46048488f250b4604a40928f9d064e05d40a881a903fe3f420fdcf53249603cc1f2859f00ee00ac00e81fb08363bfc82c41fb81e63d4c92583e50b3e168c2fb81fb00ee01cc013801d02520494193817502aa224c22a8f190eae3f22449c0731e3a3f343abc1a903fd17de03b802b003a106c286cf9108aa3e521f2c02b003a0f942868455083617ce84485ab1f2d143603b802b003a106c84143e583f601dc0398027003a0f948318f27035204a4092832702ea07fc7e943e583f6115428683e48baf0954820450d819602fc0aa8ce10a13397c0f343e580e6009c00e90891e5e06a47b881251fae05d40ffc79b241d07ee015801d083601dc03981fb08aa420c78c85a321dd07ee0fd90891e3a168c0a88f9483f7167c2d58f1f02a23e5a0f2d0590b3e416a079c0f300ee079475a81551e61079603b80f31d6e167c92580f30972032c05f84e10c5218944da89b712c626ec36f86ff1122205c22c840f131503ce079924b03ca38fc22a80bf00ea01cc7258ea11d02234c0a88e6b03b60ee41b38ea9066e24d20f2c0f308a6481c22a924b00ea01cc015801d03ca167c7258e811d5e168c2d08e6b035238147b88ec7083e39d438b85d10082077c907875d0ec21eb43d38209040e07140e4831504f205d41d5838c83cf321c26f41e59d620556015801d083503d689d887e81e703cc07a853312c503d692580711a4e03cc28385150a3a162c03880751a2e01cc6878d1b00ce22a446989bb1c7e349424981e703ca499c8ec8d290f9e03d42fb84290dfe224c3ab815504aa34641278d1503f625441d6925a83f722a403383ab06ce0db416b8935124a07ec0ff813081eb22a407a89b683cb01cc0388d0f017e06d40d48d1d1f6a344a07ac0711a36079c03a8d1700e6343c622806724ce0f9469483010bf903ce0388d27220a01c403a8d1700e6343c68d80cb0b46344c0d4859f1a4a3cc424984510e1203cc21785090a1a03d40f381e5011a02246918d1107cf153c52441e780e201d468b82a904aa346207ac0711a361c2403a8d1703be079c07a8d15109222242f385d70dfe26f20f2c1a9225103d60f381e5100103ce03880751a2e01cc6878067114e269c93383e7056a0cdc8c291ab2306005c07980f5087e17dc2f9926287cf01c492d8d2887cb46148c1843f002e0f9c1f291ab0672498a933c5f5056e46148c1843f002e0f9c1f291ab06720cd4931c6ff1002222292ec6f10c35496e3908d1ca49f20448c190e9230a)) (q (ReplayFast.packedGroup 6 0x1d348b9869304f209f46d28d750c7e09c2027c51d00e601c424f804f1a3e34dc6a681b70b56229c6cc87c50e12341404389211152011c6b98d5d126217947d6404f80e217742d5804f04aa3522027c07100e617742d58d2d0a16344c1e485a9093e14742b882a9086a1c5c12788ab1286013a21ac5710e2a10d22eec451093e166403880670bba17dc6a981b70a161f1468582551b020cee19d808705521df2284c1310446055403b80711b0e36146a584510b56362a098c3c10b32088c0aa80f300ee01c40d6813118a2346c6c38d85093e11446c586ad1162340c45585089163032c05f807100ce021c3be8d8f09bd1ab603880771b0e01cc69a850b093e0cee422857e8263088c0aa80f300ee01c428e81311a42397c35681bb0ae20cec03880771a0e36542d88da10e1a1cfc39d848b049e09544c0894b054635f416a89068d5b06ec2b888ab0d5a14262d485090e2d22ae4d289648a131c3406580bf1316137a098c0f30ae206ec0aa822302621c342d880710a1222ac68f450981e615c40dd81310e1a14242d848ab819602fc26f865b066917de03980711a6e114469e413182aa088c28e80f3078204c43cb45dd80e23cc4692451d80e2009c00e86db0252311221ac0cb017e1c3438881e70b6107fe06580bf00e601c46238d3708a2079c69e413180e601c40988e5f1a1d04c6127850b0ae206ec38785b1093e06b405f801d23f204c412a8715019201c40148d191af6356468089a50a3a09bc0ff413180e20aa44a1804f1cbe347a027c71500e2019c01383dd0a3a0e2c1c388dd02da345467a8d1103be013c04384350262478228ec90f1a3a17ac484840f12210f06111815500ee01d40388d671a2e35942288d6b1cbe01c403a8c4d0677032c05f81e68447032c05f807700ea01cc111851d08ae0cec7f38e7d1de23ffc65990db0b563ddc0a881e700ea01dc4d2824f12ca09544588fa71c1a0a047ef433b8a3a010c11180f300ee01cc19d88ab11a616642d585a90bba06b41e08e9d1e12332c38b88d911ba0e1c4ba89650bee3d640bc8e2091bb009c00e812a91b301cc03b8f0902ea17da1e0c5a9019201dc039911518ea391c691871702a2236463a83c107663a544608ea491b3095474a887b24820ccc1d48ea48bbb01dc7338c950bb9234e0658e3d11570cec28e845704460554079857100ee418475a89b50e1222ac29f48c1866e21ea455c6ad114f263c94e45f782a217c63cd807c8b433d54911433b8a3a115c11180770b420cec0ef85f7049e3f422d0c51d08ae055406580bf00ee0f948c043d78eb601f219dc70901e6032c05f825506760f9438685710b6214fa19dc51d08ae088c03b86a9208a147422b8073044601dc3548f2501e615c4065802b05520cec2d085ed0c4249fc89685f11356126c25183d7212618f423a47458502027a354c5ab1c7d17c6455840d11490cee06480bf00ee007401486a70caa197434d8f4f0675168606580c9017e01dc015801d005218bc32b865f09be11d4347833b84e24574846909320420cec719451d8446055407980bf00ee01d403990551d56336c78c8ff5036e147484084950e1217c43a28f91131e16b438b88a711a60954354903b05522304112927f06660cdc2f690730c5e0ee432f90390b41234e03b807511a63fd2453c0f302aa088c03b90551d5614742f890810e8a3e4466d85ad131e1c5c24a80731e3206dc03a8ff5114e04dc12a903b0552230411288d383be093c7e448c180ee01d47fa82a900ce46cc89691852402021c80d8e2b051a472a354c07700ea3fd406480bf003a00a435486550cba1a6c7a7903b04e24574842907f203638ac0f1833b8c660cea453c155044601dc07990551d5614742f890810e8a3e4466d85ad131e1c5c0648029114e195432e869b1e9e2364138908520fe18cc80d48a791ba132446147458ae206ec356c7310b6117c603b90810e1212540398f190a7a141c2f8850d0b36054446945f180ee01d47fa80731e3202fc0ed81d5077206247b2451d9c7e0554111807700e63c642d58f9102a212e482a84590e12205c46f842991221c12193c255207d0c962bd88450f21088e22a845302aa03cc06580bf00e60c9c11188cd1182142c92f8f1c844703cc0aa845308aa10a419387450e1214f42f8849f019602fc03a807304463c7477784df0d5a1a842d58925190e262c7908ed9064a376c15b85f5035a14741ba489386664592111c3270e8a1c2429e845508a603cc24f815500ea06dc2858151114e269c127825511263fe47e6903f03be088a449c0cb017e01d403384df0d4216ac7ba92671f311d1622a845302aa032c05f807700e64604783874509ba05442d58f84885301cc722850b08511d16193845508a6055407980cb017e01dc03a807323023c1c7f284df13761abc815432788aa114c0aa80f30a0e0c9c214c49f019602fc03a807300ce481c7578e451cf638fc26f86ad036e16ac357898b1cca3a4c6e18151010e26da193c45508a6055428490590e1214fc22a845302aa01cc78e80751ff241642838027003a1664092812902ea0c9c7e681df08523e540a88892885303cc22a845302aa01cc78e81b720b21c2403a8ff9093e062412a8f67207e0224111c223085237aa284c5f1019602fc28443c980e601c40d681b71a59088e1548067136e) (q (ReplayFast.packedGroup 6 0x1e760c281c48ea71d4c382478f8a9e05c23c3c50b101d1ade0d4880e80530224043808b019201c401380290d5a33e467f826f071605b2356c0bf003a47e22ebc33320390f0603a807107823592261c1a901d2130c8b487a5038a060c12a8e188b77088c91284c38272175a111c1fb044512ee156884688b306a407491a105521d6c8d7915b229a21fc217842b1a750f1e27f86d48727102c461410f809e042c0878e7700e200ac03983931a6a11543548e5a8727013c087814f02aa01c4628804f0216043c73b802b1e6a11446c585ab1c75043e038810f0726362c015845112690e4e0388073021e34d40aa83930f1e1e448748843078e352c44f81a908b216642cf86ad1b19116603880731a6a06a401580751ac6032c05f807700ce13844728d8f11aa12843bc43c7805601c403a8d63019602fc03b85ab09c223943488d8f11aa12842fa86708727032c05f922d00e2043c02780731a6a03a46a581a90276141c882807100e6043c69a802b119a142c2cf8d8c8447266406580bf003a137426f91f91ea9043e027803f00fa055408741e5a0e241a43199012827306dc285813a821f1d6c8ad802b08aa114c027807320b23c1c074810f0b5607947c2850b10fd043e015845300ea3f9422a90590ec61f3c3ad881b229a032c06480bf00ee01c401484e111ca1a4435788d5205612842fa82ad05b2463c3368279236e402a015c04f00e601dc0158f090446053c01f83d70056088c027807300ee3c240a780e9078e1aa48308f530b46418c0db8495021e0e3c0dd915b02720ccc8af807700ea3f9c038806700520b3c15488470116021c8068e2104b60a2c271410f80e601dc78480751fce019c1aa904f056a0cdc4509162805722940278223078e095401f807700e61aa4384824f021e053c7928f011dce00ac78984591bba37fc1c9818b01d63b2222cc07300ee01d40a78ef1007e02fc033808705020ec40ba8111080246fc79387af092a47021d8c28103be0aa43d8820707561dac3d791b3237e089418a833306e90e4e039807700ea3bc415481fb0d523c9405f8067003a37fc0c583931d921e748aa808903621f3c3bc84c30f0d0e4e039807700ea3bc415480cb0192019c014817503163b2404481b11c36059477d8541149209bc7918279051a124489183ab0fbd00ae039807700ea3bc41278ee703be0aa40fd80bf005600741dc88b103a60ccc0ba82250f661da41038ddd1d821f7a103c2810135043e111804f078e095403b8709007e01cc22c807d0eb6456c103810f1e0203a42a187fb206e487c45885a30666411c0db8138840f01dc12a803f00ea01cc7788fdf01d201cc03b80751de2227c033807d0eb6456c1038ff1055606d442384bb1185081e039807700ea3bc41dc88b1243e0ccc2d18139036e4002087c8df113e06ec01f807700e60aa48d0875b0eba1d8c8ad914d0f5a1f3c12786b706661b8c37f8891112a216c3fe88b1116a077c93f810f1e2603a48f585bb0bf20ec481e410fa29a0aa40ef927f113e01dc0398067066e0e4c2fc85bb0b6a47ac103820901d60a040878ec91bba062c4564393a07a125c1c98846916b01dc0398ee71f8a03a42a148b1819222ae1dc83a88d6f01dc03988b9072e08941b383631dce005445f88b50a861ada22cc223078e01dc45286a90e12237c1ff825500ea3ffc82284590552205c448824f0dfe3f443718396914b0f1c111804f0d5222940a788c90ad6230a452c07700e63d0479247df817e487c0e985ad0b43066438b4403836a489a1e3c04f00ee1f7c7c38223004e100c0ba85a1009e088c3ef80771f0e0f1c201c07700e63b6c074810b21c601d47bb91a10eb61d74899803f023605547c8840b0806093c7b788a523d51f7e111807700e61f7c45588b103523c9422b81551e3122c6111804f02a600fc92585f09157013c0ba802702da05d403b80bf003a45446f948a9832605b23efc7df035201cc03b81ad1e4e167c71f47df819602fc3ef84dc914f139c28747df8446013c0a9803f0fbe3ff43d247df8b32088c027815300ee009c0e28175078e16860b68df288b716a438b43c782ea37fa111c07700e2013c6c3845b078e353c7a9859900e201dc0398d39035203a40a6813b22d21e9405f801d044513060c1809c878f01dc03880731a7203a44539235243e01c403b80731a720ee46c881b500ea359c1e38d7d05520cdc3ef84c12356223c0438d430316341a260ce5100e201dc62a84c10922130c6cf89b91e9e1682453c7090a7601dc03885ab00e634e42d18da3036e368424a80e90fbe073c03a8d67017e229c6a180891152223c8d58d91066640e2454c07100ee01d46b382a904aa35f2453c07100ee36840ba80751ace019c0c58d07010e01140aa8d951d6609543b38d7d0552211a3efc07500ee01c46b380731a7202fc013840103a607546d183b90b5636446d08495111e26322eec7830f3114760c187de810701140414223838a05d40c191511a0d013e06580bf009e1374111815500ee01c428e8d871b0a11446c5451d809e436a284c07700e235346a984511a9d0f062288d6a8263342c2288d0481e735ec2288d80809f088c0aa80f3019201dc039807100ce00a42cc83c10262142428e804f1b2a353c69c8d210b56229c0db8da10f8a125468380870092122c12a8d7d0552) (ReplayFast.packedGroup 6 0x354c54285671545354e2b785691819307e2b08a7495132d3c2b08b5c83ff19740ff455d983e15742b18a88983f307c2b48a869a9f15845ce4d4d984615845f64d49984215845f5497792ee249a6a3c56117e5350e6a185610aba2fa26a1cbe70ace307a69fcb1f0ac22c3a536c56d14d92a6e2b68a9a9a7b157c2b58bfa9a6f15ac69b4d3b8abe15ac5ff4a9b8abe159454d4d378abe2b4269ac55f162534ce031841e962715ac5894d318abe15ac2b28bf89a5f15bc5674d2d961e15bc5214d258ad62a12691c56b15a92a062b58a809a4315b451a4d1f8ad615b45204d1d90aa222268cc5b50dbe429268bc3030dce20024ddc6f906b50bee4dd90a085cf0bec1734d158dd61c8a689c56f17d534462b58a7c9a1f016c0584d0b8402341e181831893430fe44d04d058d96155253dca7b1a0a29d42b38a889a0b15a42b78be894f715ac2b2856d14f533ee02d915099f32a4c2b78bf299ef2e742b78a68996700948a84c7587f6173a622c4a509621aca53cc4a508e9270e1f984ad08e926ee181911693731a8439149af8de61b52483c383120d0c7e18f8702935b0d9c1aa486387062422426c863109a249a4d3c72d11bd26960ab8e28933300d40128128931f00cc886498d8dae1cdc38b498b89ee00e24c0c0e1034125d6398883285c70b8c359497389721a524b3c7330e45259607f817092b7445c38248f185d623c24a5cea30d263a824a1d1b51a350c7e18f888a926b435436a493189f21b5231cc5b70c7224ba492c117022a270a211c6d70845248639d85b092231b0438b490f85e20a8a484c6d71f451f9671487e5239d18e67c486388bf310bc2fc490785d60a8a0ffc2f303fd23c610b82a291cb00744ad41f183e20b0c13b48df8dd61c9a18dc6bd0635058e155816291bb148487f477b84321dea46cc1b11d4d23560d88e3891a701b48cd414589620512467c0871365233603691c0919306d471648c3892e49ba129c0df04a51d160238744917f1c5447848b9836626ba45ac4a123cd22c60719186915b0afc8b347ed808a1fb2131c2b104c5226e24e889a9133126444c48978372225a442c1531109220e01e888283f712440fd44c1808a1302452c0ff1bcd228616590c2913f035c8fc483786da3d6a2f8c7330be1206e32b8f0a902f0b14144467d8e5e19f23c9c72d0f251f7e16190a68f5f15bc4b947ad80b6087a3bbc62508911d0e2fa83c88d5b02240458e288d5312dc16380ce8bef12cc84345f3923215ac48e45f18746279a2ddc7770006004c3ba45a98de63c0a286c0d31ef114264238013086d130e369835a88b30ee481c443584f6486a1f2c4b1058e191c34743c990ba1d0a1e0c5911f410ec639887268727157c2b6856b14f10cee19d855f0ad6283219dca110ac6272219ac10713590c9e0ef82b50449088e02990c88413172401c420787d6383a0ffc73d0d6507ee1ef847d08c905563028b70828b191c8ed410f9ac20ea2079c0ff2385032e1c5873b12cd03260ef822504121eb43d9406780ae0212027c1d50bb2074a015c6df0b6a20dc38040298bea378a00ecf5301e6043c015804f028a00a4229801d00ce16a406580bf07ca1c5a033c07303f6320a00ec453007e167c2d580c900ea01cc00e80b500ce054c0d581ad1e2e3bd412783b307523bac199839680cf01cc03a80271db23b4c76f82230e12095412781b31ba23b547688ebf02da05d41d8401d88a600fc2cf85ab00e601d4033801d1db23b4c76f822304aa127c6e88ed5010e0aa48fa88470ed21eb43ad807d049e3b440ef8281040e0444102401d88a607fc05f8073003a47e40aa8dda83ff054c01f8599030617c2014c14500e601c4079802b188e07fc22d86ad005233dc039807101e60514015810f0b56167c69f83c9093e34b40278045030601c403980751a62019c12a8d33055247d43b48207049e34ba0ffc715133207fa0a2c02b01e6055403985f708a6115478e40f3805601dc0aa80f308a611540a2833b064e14342d185f3036e0cd2193c10f005603cc229845502aa051403a8ff9009e053c0338459064d0cee86d810e828b1aa408790db009e03cc0a7889f0056114c01f815501d2043c03a80670b32167c0a281a9066a3fec22c85bb09850cd62cc804f01e6053c01580e9093e142c09c8791119221143d7414580ea019c7cb8f75036e127c2858255136e3dfa079c04f021e00ac08580bf00e200741c9814d21b603cc2d585a90b3e355462482551a9210d438b91f900e216ac40b40f3809e043c0aa8393029a436c928807700e614242d180f302631b14360853081e701c40158155009e043c1c9814d21b614242d180f31b3611446d640f3809e00ac08781550726053486d85090b5a03a492885070e120cd424f81b7078202fc038871704aa0f0c07981d30fbe0aa41c4813106ea021c0a243358056127c0db81550782043c86d92510a0e1664384807100ce09540798335067604c219ac0bf00e200748ae865f051a197414b83350c5e35cc6ae85ed01163e7a40bc81b19f50e4e08790db021e0e4c38488de87271bf429d8155009e03a401588c907261144249855f0a0e166403888cf0b06366c0db832502710e4e3828891102e23241c9845e903701c403a8d4700ce16642cf8e31036e127c285833a8ff7155423d47af8abe15ea28ec0450a39)))) (q (q (ReplayFast.packedGroup 6 0x44be90284e2a257486416b511787c6126421c5115807a01fa882c4a51ac943be01090eea1ff0c1c1be47b983c209ec3dc50ef806a1072871c037006a0c4c90a50d3829a36fa861c08b054e09ec89150a78bda077c93f50a5871619644c650a381fe051a84bc0530251424e25683f316d54246009908d803244a27fcc6571ff142262518672867f01ac036833ea10f0c5c12d50858cba494a840c5870aa941fe07b81489c2304547084e919d22020283ac49109a141ce031821ea0d3159456745598d9e15542ac83fb1b29413e37987230b2231162578472917b13242068695117a174a33ccc450cf2192a822c3812089412e1c0821b208941262388552a08f0d84889504586c2057a820c0631e05184e2c88612a07f0244070916aa07b0f140e9503980d248aa81bc60b216940ce01f80eb02ee40a60b28f2f00fd408606e807124e5406e24c83e3086d404e07581a702c9402e139826f03ea192a803c3bf076a1c5a800c0dd1fff167c75a4ffd81ae12948a8802508e53fe62df864c9feb19dc326451182ae3f7a277c0e909de14427f8c64708e93f7e182837c8037478c00d4fd7838646c403f4fd38fce0dea7e8c4f50b2214c27e6d12f0e013f267f3850b1fd93f1636886c906b5200618288009f8741d40404fbf8a161dd27dcc72f13cd3ede8a882a291e30e0c4784def892637ba7d6c2ad20793e660a68f9895371cfc895455d9536157246fc72d11bd3eae07b81469d8b1cbc7624fa780d6458a1ccc1ab07313e8e035924e9f3b17d48f4917f04513e660d48f009f2f115c7cac04300fd3e463db876100fa001c93f477582a237bc22a90e910fe005c00287749e73022479c42e185e20b840674f5b8e623d6a7c6c0612206049246fc6eb0e460b3446f4f89870e3eda7bcc6f10d1a1c927bbc74b0e512d8e06e84de96af2d8c2b58b569eeb0e1c38b4f7180c2106a7b7c2d51c0a176a7b3c1d11ec539a63408e689ecb0b048b34f63874a033a7adc5870b61243e052890e9ea7024404a85589e9f050c1ad4f4186b208e41af4f3d870a073c76e4f359e0615626a7cd4f174215ac5d349718abe15ac4b84f318da21b241ac41f7845a07da797d14b0eb9185630a86d49e4f0e140e781a49e4b163c0674bd197a215942b58bc09e4706940d080f921b93c8603081289db313dc1fe4d978df6365a10ec21d1db13a1e2c18fa09a9f157c6a74e5d9cba352c7438d1a9e3f09ec1d749318dee24c278ec70f0349240e80389031f55263e4c7826e9e0702547814f199d6e1ae278bc5650ace2e7274ac16b1d291ae627a86b89e270aec1374e1da05238741408fb89d6701247594f0b83d609d2781c3ed00713c06074813a9df70bcc1514ef5858a09da779cb0515690fe61fc84729de3051c1ad4eefa01635c4229900c9b471b6476f86d91d92368a71fc2b11c7d3b661c48ed89c7f0ddc71f4eeb89661122773c50b1e713b7e18486b89db745f41aa4ed984223afc08f832a9dab00fc03f4ed387d63afa768c35b166f040c36a4b05960a098459b4ec98df624c2763c6510cf609ba760c11f00713afe185830d00713ade1878eb686870d0c36a4eb7862200e275ac4a909b926de03689b69d633fb46c690331e1e21ec7c64eaf8992425a2ddc06f0b753aae3778ea69d5303ec07e86d49d4f0c441ab4ea58e12416246ac1e311a93a8e05281a092db264c06780a512d93a5627e85548bb319642ec4e9389f611d2735c02d1cd53a0606b835c9cfb1a4c3a64e7b88fa378273bcfab1f8618cc7df4e7587d6112a31ac5b70c6934de1008d3696a3157c2b58b5092b70804214c95b0d7610a2723cad90ac22b3a5dace3d065113a627484e717692c9e2088e4696332c642b58b269a7f34d469f4e6b803e04a44714e5f8ac22c7a2fcc6650bf1396e8f284d297ff2ffc2af914097ff2ffc2b58c249ca315845f24e4b84760d6a6a3c36f07a5300e601855f1a8d300e6018c289c8f103c5e54e458e123c1a5afc7311d8a1c8a5a9cb5f0ad62d4a71fc0eb23f5171e2b28567169d082637b86d50b8e0822214c4290ba938f61068219007130ae27b904a980b30146154beb8aca2faa71dd1e5099d38e63ff87668853213c2144e338b2a1c8a718c219065d38b638290a31cc53866208840f179130162b58c049c1b1de4420857a863b045418e4e0590a6212c3fe8873075e366c34b4daf8e5a36ba685cd0b16d937fe0ab819e9bc720644284ddd858e1e4a6edc72d0f2612dc46f44ff806e13fa5f5c56717d53746428881908bd36be31686610e2d36b602c81289b4b198c2b88d149b4713dc1084da1896e165a6cfc7330b52165c3944d9d8de21c926cdc663071e1e4a6ccc4f7135d365e27b86d498670b5434b487190aa21c2605c56b18152c862b28567161d2c56590856b1629303660685650ace2fca606cc330ad630326cac4af08e936462b38bee9b1f067c77981a29a87008c01b841a9a6334c46a145bd8db216f48244bd19776159c5e84d838bea37aa2e1c14706a9083e2e1820f0bd536062578d6488ef11dc6bec4af096234526bdc5b90cca18da6bac0bd03b648426b9c0c30b2d35b60cf81a301a6076a6b5c70d0e49359e08d9135038935961f684749ac312d42234d5f8bb622f484f4d5587da11e268ac72d1a29354e91d85308b931be42e486d49547016406a80a8950b) (ReplayFast.packedGroup 6 0x36c2133c2a704f6099c79b52dd8a0e142c96e50bd892a42f297ac2770cb243c2979c69305b14bc66df82391b6d4bbe3188276849b09346db52ed802a49fa975c07101b6033a974c4550b3e3722973c17502d94b960d582ab108d4b8e1f286a30d42039295fc08b05624612926c2a9055e36f49268dbaa287124c24884971b8a371c6e686052125417e90a905e869736fc1a58db08693077c154849300de030c25b84b11b96371c04683491b6a06b42cd8847104a450c22880671b85450e24984cf00ce450a1a4c08d092601bc96d83491026460c8969185044a06dc0d98333257e36c22bbd2db00de36f402080810eb6202c8a685771b720aa40ef92cf044a373419984b70962372c6e391d5203606dc0d985071b62409c6d94577a5b636f402080810eca20bc3ad880b091e15dc2f692c91b9a12dc2588dcb1b8e023480d85070a1636c490f90a306a236cc6e081b125514b8613d8dba8aef123c9198dc709623734349857709a94b7e06c910119ea4b6c0208080a5bb05246d85021893e40846e5434987c6126480d8439069237342fa82451b710d2628392dd25be0d246d852df8a0e142c6e5891f8b4614da1a4c0d92146052c48f8db306660b3416382cb1b8236ec6dc81e306914b7628384b71b96142c6d881470042433296dc45508a233d48928dc2a15b09ec16c4869869636fa2bbc455094221e4919843d215a371c2bb88691b954b661a28dbea5af43846e252d580da1df48948823003211a24c2c08b13094af680e8dba8a9b018c62f81ad035606a40d38dcb1b8236c46d984a90b3e147c039809101fe165c813871f0a9a0d3c0f792bca5a74b3c43652d1803200a2967c2b708aa1d0a810c4990926371c6e4809520414b36154806d225244840ee81e304f2138c6dd486d99ea09361268dbe8ab317142ac48398006004441c486989264b34434918308720f6c00c83dd10da370a966c2ad0d26124c338486d855a1a4c24991351b2a153c3188db3036206bc6e08db1259a36e42fa866d10da49fa966c351258f4b046df50ad80260ab4349849300de1df4856882f258d4b266de82ad08aa1d0c6dc92c9259708e46df52c99b7a115434984931b6e01040408765105e49b4963c56709a94b161218dbea5834b046da923b01fe052c6d981b11b820ee422c92c381820ea2960c1a7257f1a7c6d952bda42a00e295dc0291b894ae612c8dbea56f17d41ee84a1087d4ad678a8fdea2ff0eb40d5917ea5670e2c27152b1851e3a02957c5a30a6117f630185fca55b0e2c05281a49dc71cbc0678e6907d212a43594e618652444c02f81249bdb29f45fdc56317f522ce6f688b2939739744e4855f1395375e29085170da9374e7d090ba945b28b413f827b1bad28b66e9827d1dc5275629786d4938327044ea8a37022a28b24eac11102262ab24e0c9d91382045c4ea4e559caa4ab46f68e60a55b0eb46f68e8ea55747246c24eb9a5563ae42428dc8a557122c23e8dc6a5530aac81c4dcf9b9e41d2953c58d07d104ae02c812aa54b0184095507588fa41d24c4c98905414a8e2d5853ea457017491552a1901e3e8c79fc017086d39be94e86d49bf303747fb4df3979a15ac5de49539e7e0e1409348e5803a23942b589529ab315b42b78bec91e3197c4784989803e00bc6ac49719ce23a3c3dc8e8492d725c44c4856112d53566177821e9a2f09fc13e8e6e964702540498b2290cb023c04988649a0313b468b4cff9be637e267eccff1ab233f413d8d009ab309f413f8d58a53f031400583a89b5709844814d6f82f207126abc3831b551ad61b386b499ff33fc6ab82811add4a7601b80350625108e32e842294c329842b1855f14b92986530856d17214a66049809501750a762c8829ca52b1b6436186c10dae18bc11f861aa52703648a3529188aa3292946c61b0c5d4a2e07481b702754a260ba8ecca50f153c2cb413d81d204f218cc6bb06314986930901aa4fb035c939c4a509bd44c689885d2a4e315bc505526f856e0aa4663526783be497e154927ea4b71b64929c4191991493e1278c509d9b406c2408ecca49706d478052418902378291ac6d9083148c62ca83e8a4571b6491f52238832314a526ca93022a293290fd23b006608d290dc56717d94866182826106fd484632c85c50c99481e16a8e04a3f7146c87051f99d5200e28f5c73307060e8c6d551e7871e0dea8f1d20504e124b61d7866312594786011929ea3971bf429f4f65896e3d9269cc6851a292cd627a83f88f9301a43e44ab195622c041308b348f9301ac0378d38840b0a9c0f0804104f60b5c3e48204a383166c0e351bf80d20a9c3bc47b1875a0aac3d851878e2a068279bd12b241d35fe68a8d7f0f25359e07481a91acd201e1ef8467100e105a6f6d1871e6e37b2351c6a307c946de2b78744a36b016405651b181f203f42aa51a786c6057a8cdc19d113e067a8c7c713033d461e0c18dec8e8712843a151818d1e12dc3934fcd858e09da79dc4a7089937f63998f630e4d37c66f8817d02ee37f26f8cdf103063cea6fccdf91b89396672b81791cc937e673381791cb137b66fc81771bd93cde0be8f368d333f3434c517f838e1e9c3e6517d807a026a51dc561147545ae078813aa2c73aa4091515f81e205928a0c385034144ee902826e87cf12bc1f35135895e2922899c5e720e5)) (q (ReplayFast.packedGroup 6 0x3fc6d98089020604bc40880e72112371425984ad096a372c2ad8dc71b9a06cc2a4863323b21df44498abb100644b441191990f9a20dc3158b31067a30fa844d0df1b923efc6dc88d51b76123c03680ff1b66022440880e72112373425b84b11b96371c0d9854907c61de43be9155104605942b78464a113078c24780ff1b66204401080290bea1eec4c28815036642246e583e3095e371a86fc8d51b76123c061852f1b823efc6dc80ff1b66204401684a7021a12a46e28dcd1b9617d40d9898491ab14bc6e088d51b7e0d1c96048d5891e3efc6dc806d01fe36cc0448811004247648c2877d225a460c41187c31b9a235425684a51b8a37242fa92d12113030c43c808519e9235607f8db3011220442478fbf1b7201b43be88230f8600cc13b88939b8e37342478089102201b43be8823230a460c8ec88430c62206c3e685491b9612cc2548dc51b9217d41f1866d0872132423347cd891e00d4010846907be107c6e147c3891e00cc25a84b7096237146e58dc70a920f8c96c452f9f7e36e403680ff1b66022440880e7006606c43e187cd22aa14bc24784b5096e12c43be8dc51b96371c411854911720f8c1bb889308d114be3e691550f8603fc6d981b11f7e36e40448103020220440198c5f0a5e17b41cd8dc51b2a36ec13b88d50c62191c6e58dc7093e152496a4d9583622044073803503c60ddc4c289a302d212643d985411b8e465423d863104d1235613b8645211914be3e691550f8603fc6d981b11f7e36e4081810101ce00d40198d950a5e23546e3908904ee437c6dd85412605235601a87c30a5e03fc6d981b11f7e36e408081031b2a1f348aa80e70066235413b8dbb06ee15140b448d580da317c318871b0daa191446a452f8f8603fc6d98089102206c47df8db900da00d408081031b2a1df441187cd22aa039c0198c5f1b9643f46e3854911720ddc6dd82770c8a18c436a846907c637142979314a1fb36cc3fd908980da18c432388d591aa36ea6cacc5f1b2a372c24f849b1b8a371c4ead31523b627526cacc5f112e37146ca84991b8d365687e86771b29225e29593148f9b1f0c07f8db303623efc6dc806d0112040c0808811006a317c3bc90891b961f3424984911b8a371c295839b21251f3601a810102061f0c07f8db3036202244088fbf1b7201b43bc802d004e123c06790891b961f343db803318be372488092751b6a36f41d682dd0d22225c6e284991b8e43f42f689a30eae36ea87ec68f0c86423638d86d4912f317c44b508998be127c6e2889787362dc2449c63104ee36ea3e1cdcd01fe36cc0d88fbf1b7201b4044881121fa4c6c3bc91851082460c3e18507112637142fa908d087d224e28380ff1b6614ac6e588970a82152485d8dc68f8703fc6d98089102206c47df8db900da4c6c8ec8843006a224c6e587c30bea112c6e247c39022422431887c291274c6c01a84f11b8a052c7df8db90bea03fc6d98089102206c4449531b820203fc25184a1093a372c6e28dc70a4e424a87ec6f121f91f0e07f8db303623efc6dc806d102200cc3e150fd8bda373407f8db303623efc6dc806d02060404408803318be1b542e287c384ee36ec0f183770f8609a43198dc7130a00d424784748f87022440880e70f8646548aa91f502d2128424e85411b8a43f46e34fbf90d23efa30cc245259233d2308c6110c321b52964c23f25914b6697784689f7f040c08080331f7e08d2926d16725913efe62f814b0dee180436a4811854a3efc6e68033102249343038234a49b204498b8dbd05564b627dfd31b1021185622a93228c1f183c30a4ec98a0e2d1c6e248119b720aa46de802d054a4cd49758cf5056a370401388ad1b6a033c9268dc9055e36ec15b8dcd017200d40198c5f04ee138c32282f107520c44764872110221a146e58103262a36c47df8dc4a66b36e415b8dcd055e36ec15280330d0e09da926c2b71b9a12ac92648118e3a191436a4145892a15c462f80f3068e470c6d9814b020213e428385230a4a371436a8455028a371c2a4901b10224c664208580828b470c01a8347029603cc0a28dbd23b6373415b823d1b71476e258864323b5051615682a71b9a05146dd524783724b041a38dc0a17b06b485e47ef892e128424e8dc91b8a371c04a8880868b36d40d48333017a36f403c815101ca36fc1a28dc1248e0eb41ce87ef235e08e498c5333892e0ae48c253318c0a40928e3c2c1238d3e8e7d18436a65f0094042532d88a22dba995c25921a54ca624f8dc50946126c6e68dc7264f0fcc0aa5325a40a09da991d2b919e94b6696c8dc0a643148c29d531f8942128c24e8dc51b9647ec6e3531d8a1610f2985d30b19e94c6e156930ca633483c6db5317847a36fa98ac4b516d54c4e02092f0a48f0aac15c8dbd1b9a038c2559246a623037c804530f89220f7c233530d847e36f2985c2411b7d4c266de930784aa36fa982c3f508914c0e1bb8168a33b373434984970bda0a940668507233a36c403581b5045636e41618dbb24024c064218670845706d403583370f1a46148d591b3002a08aa3c6c00f00221e3287bc693054a0b241628db91b764b4c6db89a321ee42b28cec44323394bfe04581e31bd54bf628d8dca966f040459b52fb81c637242488493092a125c6e38dc51b9637341f9852b1ac14be60a892f7a476) (q (ReplayFast.packedGroup 6 0x37349628db9046236c40d780890282371403588110066091c8fa91d9111e0e6440e928f0a0e142c6dd8dcb0f8609dc31886471b8e0f8c23485410b2e168c1ce83ad1b69091e0a08dc5046236c4013802d091e124c0678dc901ba440467a88c11b6905a60148dcd258a36e41188db1035e05046e2881101ce00d406682cd058e37046dd833706ee0cf41cc8169093215046e3868908f500a60a08dc509424b146dc85f5046236c40d7808900d620448ec877d225a20543dc82471b7a09340148cf50032001c21f813722ad091e1188db1258a36e46df81411b8a12840d78811011201ac8ec912d0bea091c6f28db68f7305046e284a1046236c40d7881101124b146dc85f522c911662cf8596873305046e282311b6202240d780e7102246ac2858dcb00d6476494791f52296386c1bb922f02ea0e641d58b731b69050622c81410c1636e20a0c2311b6200d40a081b71b9612cc7ea4141846236c40a083371b82204422c85ed0f9a200c1998dbf0f723f6c6de47b9846236c40a08dbf066e370495c8cf508b217b440880e7006a1f2c25a8837077236d40a88f9121d21ee241bc45910221f342f682311b62050419b8dc110063e4a3e5c8110f9a11642f689851b7608c46d88141066e37044018333106e1f2c1d5901c906f11643048dcd02820ccc01a803318be1a4c6e48e0f09f20ea497a912e8f974b3416e801112c61f2a401c2c5130a36ea3e6d32302820ccc1188db100661f340a8931f1b7e36d46e688a11b720cdc3fdcdc1059a22aa3e6c0b7091e11642f682311b6220440738035088e141c09d90e91f2236e430b931f1b991ee609d8507088d18466e0907b1b7514be874876100fd116601a844902820ccc1188db11022039c01a802100660334061848f096612b411a8dcb1b8e36e40db808d066e37046df852f101e112c042845919ea05446da452f806a141c2254141846236c440880e7006a050424784b3095a372c6e381b7011a46ac283844b028212cc6e582311b62123c0db8811095a371c046806b23b244b42f6860b045236e20a0d3230a5e372401a844709f2141c22482311b62039c28d8dcb036e0504874861102a236d4880922c8c2317b41188db11022317c7c88db90c22185c0828dcd1b66128c79c452f806a111c97e8035089217b422384f90a0e08c46d8881101ce317c0db8495235602243c68db31b72041430845278102001c112439ba62e36e219ec7992366078c134c337044908c640880e7006a317c07f8101020636cc044833d0a4e08c46e682cd058e0b2c6e08dbb1b720ddc036839b04d2371444b8dcb13aa371c45c849b229109a619e82311b9a0b2c6dc8269058e36ec06082c11b7a0b346e091991b7e0ccc07f8db306ee052c1278db70f720eac1d6840503b636d2134c33d046237341658db900da03fc6d982cd1b820b1c6dd837703c6149c06680891022039c01a87b3236646548a5918504d205a424c86310a5d0e6e19e82311b9a0b2c6dc82c71b76078c1668dc1019a03fc6d981030202204462f85ed073637146ca91f724fd08c619e82311b7a0aec15e8dbb1b721f343d987fb0bda268a3fdc7cd0f660cf41188dbd057a36e415d8dbb03c64aec19e80cd23751f3607f8db3067a08c46de82bf1b820aec6dd8377057a36e40f18527019a20440738035232a452c13481690c6218cc297c54108f6371a118c7cd1b8a14bc6dc833d019a00d4118852316d51f362978db9257233d403480ff1b660cf41648dc1058636ec1bb80c101ce128446c81750f9a0eac1d681d31b691f363dc92f08a5f14bc6e584a30f9909362fa8f9f04991f36293806d01fe36cc0448811230a460c8ec912d0f9a37142fa802922ca0064199843f0a0e052a3e6c33d019a19ce291886a8a5f00d429784970942372441b8dc48a5f149c07f8db30112204419e80cd006a14bc6e285f5100514be29584468a4f0cf406680c101fe36cc0818101102200d4013802d036606c46e58dc1097e4ae41648dcd19ea36e42938dc50e864b3c9748eb51b91149e62f852e867b03fc6d98103020200d462f833d0ce6371429381b31b9614be29588928a4f00b4013833d019e1fec6da91010f9a37349888dbd0d26125c2978dc11f7e36e407f8db30112149c96647fb8ce637143e68dcd006a1fec25184971b96372441bc52b1c1d1fee07f8db3034e149c3e68dcd1f7e36e40368089102200cc55d45278ce637142938dc70bda148c84946738a4e371c3e68dcd005a009c19e80cf1f7e36e403680ff1b6602240818811006a17d425088d51b6a069c8ec883710861fec31886728a4f1f346e6802d004e0cf40678fbf1b7201b407f8db301122044019849d0a4e37142fa88d51b6a069c55dd1d9130a210c6dd92ef0ce5235695c910125b61d0c67a4527867a040c080803518be149c449d0e516d5149e3e68dcd093a3efc6dc806d01fe36cc04481011022141c2938dcb0366152498c8778906f0224401d165066638d23e6c02d004e0cf42978dc11f7e36e403680ff1b6602240818101102200d40198c5f0e3a1c8436a8dcb0366156c6e3849b23aa15243bc91d90efa1f1c420912d1046160428387cd04ee36ec4c291990bda0ccc34783a90d220eac17482dd1b791f3631885c508d24c541f18dc48ab7190c3fd433d9f7e36e446a8dbb03c6123c2978dc100da) (ReplayFast.packedGroup 6 0x51c6e08507035605a21a2c0292652372c01791ff1b610cf60b68db285871a8425584de857b038435084ab0fe5091e1f58154848300a411ec507028d08c60d691d480eb038c8e3402f9b6a33d40a8802f067a02dc03a80b9a44e36e2017c02f01720b0493a402f805200bc00f8031012a371c24c8dc50c0a34aa05ccdb519ea36f40a0848f019e08c46dc8721068a37041d68cf502a202e49658db70c0e3cdc84d92e08463230419e414185960b346dc88c11b8100a601a81411b8a00a46d98231091e127c24c839d1b9508c61188db11022039c013802d048e372c12082bd058637342c084b7019e08f46e4910101ba36d467a81510d6d08f615e82c31b9a160412081411b8a08c46d8881101ce08f46da81a90eea203c9958cf4847b0af41618dcd0b02090411e8db9028237141188db100d6204495c92db19ea490c23d8813102a44b43b285270266484a23dc1411b8a4b6c1618dcd048e372c12084b7005236cc01a901b073b1f2c6e342c38282371411e8db90bea091c6e582bd048208c46d88811004e00b40b481a91b6a4ae43f882c319e90af6120823d1b7205046e282311b62204415e839d1b9a17d41158dc1057e0b146de8dbb21ee268c6e487bb102a47a495b8dc7215e370a1cec241047a36e41188db11022039c16682c71b8236ec0da833724c90af6120823d1b72091c6e580291b6608c46d8881101ce153c6e3808d057a37341668dc1036a48f215ec0291b66091c6e5854f1b8e1504120823d1b7205046e282311b6220442fa822b23de370431982c51b7509060a08dc5046236c4283823d1b72091c6e580291b66009c0168241035206d46da8dc125721c8467a8dcd057a1fc4161d2cf1b910af62d180c1019a165c1d2816b03b1090611e8db9028237141208dc1057a0afc16282cd1b7a36ec6e6808b03c6360a15ec2c30b020af46e642c3846236c41618137066609046e081411b8a01ac4089185235e0e7411e8db9046236c40358811006626148948dbb03be138c80e8db7050609e41d591231b790e76217921326450b0e1208dc1048e372c16187211b9909060a08dc5046236c411e8db900d6204419b8241058637342c09185235e46cc1ce842f064e149c4368db6873b204411e91651b710b0e11e8db90282371440885f522ca0af60a08dc5047a36e42fa8663048e372c0148db3006a022c046897b1b76371c257854f08f6192492e4241847a36e41238dcb005236cc0a08dc5006a0334120808b011a36ec6e382c70a9e11ec6e686490bea49744bd4241847a36e41188db100d620448c291b30482373416391991b7509060a08dc5102217d4114423d848e372c11e82c31b760b2c6e6808b10220af46de82311b6201ac1648dc1036a1df44118601108e1e848ec928f230a45a406680e709d636d41d6839d101e21fc869824119e90e760da85070b2e16640e48137073918060148db3028237142a0854f1132371a275c23d05920b2c06680c1048e372c0148db30802168c0b581db0b52165a11ec2471b9600a46d98107020a08c46d8881101ce00cc62f823d09d637343078581046a0ccc8d581b5067913ae275824519ea05049648dc4847b13ac0a08dc5047a18646e6423d846236c4300813509d612e41238dcb005236cc0838105028237140358811004e00b40198c5f0c1e160425b8235108e033c3ad87210dea3d041ac8db7047a090496f80e48c034c2c0a08dc5046236c427582471b96204407380330ff61ee40d481b51b6a370439088370186091c6e585a3005236cc08381050066317c38f86d50c0208d42f881da906f05046e287211b9a009c016924c900712bc94347fb848e372c0148db3006a02346e387cd895e1f2e2a784728f87166426747b980d63e9c3be920b0666205400482350bda21e2275c2471b9600a46d982311b62204401a8027005a37243f884a91b6a033c0d480dd19ea05443dc85070b3e165c2a78dc7011a482c02180411b8613ac6db47b9848e372c0148db3028237141188db11022039c40785bb011a114c6e38dc30a9e42ba3abd01d0e6620ca123c2470e334b146dc45818066022c0468dbb0eae371a123c247264511a62fa8168848f08c46d881b7028237142858811006605a42fa8dcd048e022c0468dbb1b8e0e661638756848f08c46d88811036e36fc0a08dc50a16039c40791ab02a20ccc19b87fb1b6905a66a29091087d00a60b480291b9a4b146dc82311b6206bc04481411b8a20440738027005a0b0412380cf25d6037c0718cf51b6a37240a884931dce3e9c6e58337067b1c846e04247805237341188db1035e02240a08dc500d6204424784b1096e12ac3be8dc71b96372440a824682d300a46e682311b6206bc04481411b8a01ac408833d0efa20540b484b1096e12ac6e38dcb1b92091e1f1850b0c2a10da0b4cdbd046236c40d78811011201ac19e877d108a4b146dc82471b7e0cdc6e0833302d200a46e687211b9605046e282311b62142c0148dcd035e00d462f87190b0215042a48dc708f618f41d483b30e2d0cf61188db1258a36e412383371b8200a46e681411b8a127c12642479b7a05a49628db9028237141188db1004e00b4123848f09264084067910119ea21ec6da42479b7a091c6e080291b9a08c46d881af011205046e2881101ce46ac285824d8e42372a123c1690052)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c95c8cf500d210f421f8455002644041ce8846803b00a40a34007803a37141138007096616046e54007803a371498492c51b72089c0038db1036a37040d78db3012201dc0db8dcb097e373407a8dc90d2641ec6dd82a9049a1d8c3e790ad1b7e093c6db4007848203d46e48073003a371403b9309258a36e415492b919ea00a40a48333049a1d6c8a69199044a08a46dd80070bda024c8498161019e371c6e182c7089e3732126c24101ea372400e8dc5257233d40a08b471b850906113801d1b8a09046d881b725f9090600e823d8a463712113c0f51b9201cc00e8dc526124b146dc82a9257233d41138dc30086115c81c8839011a17b47c78dc6844f00746e283eb044e36ec04980f51b9200746e28077261208f4224907b019e111c6e082c7233908f607a8dc900e600746e29309258a36e425a84ad1b9a371c349808d0482112c2f6823d259a3702120d309258a36e415492b919ea01a4039801d1b8a12b46e3808d0efa1fd407a8dc9096a3734349912104f203341138dbb18be19bc31885170a42478a113c0f51b9201cc00e8dc526124b146dc82a9257233d4034808b130a48048c285ed108646bc0a08dc307d63e3c5b88dc71b9a18cc349866e8283010c22b808081eb03d400e8dc5094e01dc95c8cf5258a36e4120822720f636ec12685ed216e370c0218141103e46bc8d9807d026646620a0c01d1b8a129c12685ed08920f6c79d81411b8e373403b8241044e41ec6dd802918be226c2a084df1c921a9c16e8dcb035a06cc6da8db3217206340b842dd8a56169c8e8424d8282371c6e6801d1b8a129c03b8241044e41ec6dd8633258a36e403993090552268c3dd87f524b219b2120c1411b8e023400e8dc5094e01cc03b9309258a36e41548241130a08f43084241a6124b146dc82a90282371c04692b919ea01a40398dcd1a121f1c00e8dc50bda42dc79d8dc30086148c8ab8db102a20b746da423d80e64c249628db9055200a48b28333066e4bda113cdc1036a06e40d58db11b9636d411387e3218d050600e8dc51f1e17b4962801d1b8a4c240a08dc100e636e415490e10a0e08ac2918db0828300746e283f3094e01cc03b9309258a36e483d8dbb1c1e3e3c2f692ff0a4647ec6d881b71b9501ce0398db1091e00746e2807726124ae467a931f1b9a08f46e58495093637246e3916d1f1e050433f87f31b6908f698f8dcd003a4cc46e241358c0a4692039c01d1b8a00a46f3401d805201cc05b801c80e700a409a833325ee08f409a86011b824ae467a9309258a36e415480731b92078c1e481b70352372c6da8dbf25d23ed2099c333005204cc97b4135847a01cc6e492b919ea4c249628db90552078c07a8dcd0792114c6e182290f761fd412081351f3a371c252910509be18c47d841358052141c09a861484834b146dc80731b92078c95c8cf526120aa4114914d0eb61eec3fa8815047a03d46e683c908a6370c014839700fa36dc004854d087e36d428381471b6206dc6e590c70d2219c211ec029003b007411e824083c717d40f14241849a127c1208dca849b01cc6e49309258a36e4154846903c509060398dc909524ae467a824125d21372120c0731b924c249628db905524ae467a874303c500760398dc9003a078e07a8dcc803b078c2f692b919ea4c249628db91b6201cc6e482a90e861284234801d130a142c6dd8dcb0b3e12a4862907b0fc5078e6d89309258a36e415492b919ea01a40f18dcd0bea1284234897b225245944238007026e0f5a0f1c07301ea3722039c42526124b146dc82a9257233d4967824108aa124c6e681e31b76024c16380cf00e636c412688a30c1f01a442391852072490c3ad91b3000e484c09b8224849b06d41268dc083c74b146dc92b919ea4c249678dcd084a0904014860f1b820b340f1824d1b6240240488db3036647fc6e5424d836e09320f1d2c51b72078c0458493257233d422a9309055201a40148847230a490c3ad91b30a0e484c11281370c29183e9628db903c6022c24992b919ea115498482a900d200a43079185248646cc2838225066e18560a38db08c1f124c95c8cf508aa4c249628db9055200a40da8db10c0208943dd914d0eb6020400481470a0e3d1a300c1b51b620ccc96342dd855a16ac8bb83ab05ba1a4426d45819b7e491c0db8db08aef010c22b8dce89d71154040444f8972115c75c8dcf07be0204332875b0ffe119a1fbd2f91b690d26249845124ed09066e28db9048236dc1a48dcd259e4c8a120c2a900de123c01492d31b9a12c425b8dc71b9602341f18615048247644239185225a1d6c8c1843725ba0ccc293886c848300a40db8db12572090467a901b1026205489687650686149a1a4c2a9059e12c46e384b71b961854046848f019a0d2467a80410aee40e41cec1ad1b690d2e0a8834a868b113c6e54343866648ea161c5bf0bd503d69838dbd1b7e0b0c1218db9049e037467a8db700820aa406082bd1b6a1a84255802918be1c241a283f71b8a0e7407a85ed01021a3c317875b0c6216fc8de8343208636c46dd915925c611ee0468dc687ef181485a81550d1e18bc1fb86570bd503d638482a90052317c1ce85ed085e1a3c31785bf068636c40a89159241e003c07a4343828e48ec28c852506850e760ef82a9005249fc8a6875b241e054497c8db1068e) (ReplayFast.packedGroup 6 0x3bf21dbc1a100b2067a1cec0690552455a0ecd2c303b10e6e1308d7a81fb03f44c543978c6e1fac1bd435f8cb2218a1a5c0f902e10d16379872f0e490d0e2588a48867b19dc39241d78cf6075a193c381208a017c82342dd870e084c8d3426989922fe2133c381061241141b091d307a109361d1840484832efc11ec56b179d08e62b58bfc845700d40128122845308a40898115149508a654881111651089e1138a8702222c7a113c113022a291a112c095095e033a0f1c70d0e2a0f420b3cf0d1d42053c6c541618e7e0e14774413f85e60f42099c087054e09f489040f58cba137a072c6db1ee902fe33286948173197c2f5407b8cb2484414d866311c101ce06b80a8805f12540dc88468053049c72e401d870a3b3a00cc38507a9002624a84810a9205943cf915510461db423280090139005616086a505fd0046056802514f1003e1c09046800f017478140058e3236fc00282a904aa36f2002c007001e00546e280052202450c24a92fc800b003c95c801d000e03940088dc71b6a00546e280191b6233d40178db9000a1d6c8ad914d21c23e3c28385ed25da21fa008c0191b624ae424e849b002100166da802f1b7200646d892b919ea054400e800701ca00a400780151b8a01f405f80051b8642dc10385ed0a0e3e44874887e805f4bc400c8db1257233d40a8801d1b7a00a400380c1241e1d8c3e7802f1b7610d41338dc0805f00a400780151b8a182c84d401d801e02dc00c8db1000e030495c8cf501c6037c3f78dc91b6a373424a801d02a2372c6dc8721244e3702014c00f066600a46dc802f092a372c00a8dc50a36450a017c0191b62001c95c8cf51b9244040718db510f636f2014c333002a371405b80191b62001c95c8cf5259636dc00e8dc9220236d40a8920f0eb6456c09f8507227d007600a8dc5092a125c6e58dcd0c2e409200ac0191b62001c95c84930942127c6e49101002337340178dca801f1c6400780191b624ae467a802900e636dc00e87610f4e36fc00883ab077236d40d491ad22b205d4044833c80234ae467a80731b6e077c00380c1001e00743ad914d044a0ccc00880151b7a099c95e4011803236c40398db703be00743ad914d044a36fc00792b919ea01a40a881331b6a211c1dc8010803b01cc6db81df257233d4020800f003236c400380c318be01f404081511b7e36d488080df028213ac6de8dc31b8a00745a383eb216a141c28b85ed21ce37ac828878c80e7093c6df4011811600446dd85d70449007600380191b6206a46da9101036e372c95c8cf508ae17dc6e14015801e00646d88007257233d406f8db5035244f46df8333076e005404592bc802b00646d8800701be36d40d480e31b92030c95c8cf500d2211c8ab875b000a010c909880f1b861154764400f803236c400392b919ea37040da800f1b7a037c6da815101724c34007c007257233d403480191b6237040da800f230a46cc8b488470f421d6c00e80c3017e370c0398db9066e489c8b2852704d203d42f6807b002a13ac4cb8dc50a0e0582039d2b919ea4c4c00e80191b6237040da92b919ea01a400788470eb602fc6e1802922ae4be46da8dbf047201cc6db40bfa57233d40218166801f00746e080191b62001c05f80290116023400180111b76371c0078db703d641046e181670eb6453413492cb1b71059e00392b919ea00a40a0807d22020fda007c08d1b8e003c00c8db11b82001c0b38db5258a36e419b83270f6e4534874875b132e4b7c28392d682cf4ae467a80891b66000c00c8db1005205449738546803b007438c41458b46200a039c007018601ca07ac0191b6206d400392b919ea00a46e4910101c636d46de8773075a36cc97391ac80e74b7c81b8dc4803b00646d88dc1036a4ae467a9227066600646d88dc1036a001c06192b919ea05446da9101003a01cc6e18b471b8a115430780030022059c04040738086050422b90390eb600448a68224803b4ae467a80191b6205446da82211b8206d401485070df6223c115835f1b6617b4369910d003a146c47e401da57233d40039101003236c46e28f6108aa183c2a7847a8033001c95c8cf500d200a400e85070032038c06f8dc91b6a01cc405814501ea4be41a58dbf1b720d1c2918dc11b8a06ac15a84550a11051600392fb003103d60a28db900e6453407a8333233236ec41e80070032037c6da80e31b92007428392b919ea0a0c6db8397064e4bec05a82b71b8237343908dcb02d3166c2bf414590d203d600c839b003a08f4039880b000e006406f8db501c6372400e8507257233d40148455092622d480d843d1b9a371c2f686a31b760abc2dd81ad068901ce00c839b0eb6001c00c80df1b6a038c6e4801d0a0e4ae467a85230a3e37146e58493035a03d415a8dbf028a370200cc01d047a36f41138db90552007428381690eb6202c8a680730452078c93f8019087508a600e850702d21d6c40580731b7a089c6dc82a9229a00a46e48493086e00641a1822480e705a43ad8dbd044e36e4154801d0a0e4ae467a84551b92078c28f80731b9505a6014923b1b7a089c6dc801d0a0e0ccc0b4851f1b9505a615492b919ea001c24f80f5035a36d488092db09d6149c0048f470f7503d695c8cf500d205a40f18dc908aa03d2113c02910d248ea07ad243000613aa039c49f1016)) (q (ReplayFast.packedGroup 6 0x3cb41c383810616471478981672022423c82988c9047e3faa11bc7251eca1c9a083cdc51d4238940838fc106620cb4796838707020c34185816d1eba05f411b90311e26404413f8a2f146228cc1c8908f20a508de7508e25040a3714083832d061a05b47ae817d0d9a1b4c1988381070e3c3418a87850a85041e1098ea1040a3c340839031050608dc8088feb05120cdc4649052866f0ef415f83a906121bd41ad42898492059a083cea11c4a011404382051e1a371418a82cf020e07ac3ef916f09c60b1c7f580c1054a414c83781b5066e0a247ae817d0bc21e140ea83810e7e0f422f0c0e91aee453a144c2051d423c340748dc50aea05bc19583810f0a3e9c24e84a313f9041e7128ea1040a371418a9011051205f47ae816d020a0cac1c08785110a404413e8ea10ed60c54102828902fa3d746e2816d020a05bc083803500423c3403588d720c2281c4e28601036e41b42a790670f7e41642f0841c938b0cac1c08715006a3c3466786d50dea2712503c49f093227f6836854f20cd2716808806b138a414c0da92bf0942127c837871b20d927161d482cd0e3e033432684750aa5235e0828107006a333c46b81590966439a46bd0e11f1e270c2e28dd6910b46bc86c906b1b151e1686c8166851309f475080451e1a03a404d876b0f0604649498166840b3a8478680e9062a3e2c0a681a9040a0a2471242058f0a0e041c38f8b1b8a0c548e28d8b03823f041968f2d0616221406080d504de0ea4818901120a60eb410248858f0a0e1c6e280ae8383371402d81c101511e167508f0d1f16371418a83310f0a389402d81c1042602a23c2c1a9029a03a4144c045030604643c1876b0f4a3daa0e0cdc501a63e2c75080d11b16054c01f80d520620c540e08f0d0bd23d740758177034e046489b878507560eb43b0905323422dcc7f541c18182035481880d31f163a840688d8b007e054c46b8381062a0a244e289fd110a07047ae8a071eb605ba46bc1a91d4203a418a9113065615d47ae8177226e0eac1d683a920a50a2606980d11f163a840748d8b02a600fc06a90310186030418a82892022022c1538dc71eba05dc46b4dc780d205b401a8dc70eb601f26e3c1a922b6211c7cc85070856111c830407d807e054c03e4dc59b8a05d475083151b1600fc6e38f0d02ce03a446b4dc787120cac186901f2475235e46b81189b8b0e2412883308a8703a40228ccf02321dfc3c1915b0ed6026c13e90110fbe44bc7f5854320a5180604582a723090d8648683a306c218026e1c363203d02e610b80b891f707e48e7426d8b6a23ea0fbc26d0b9a07da6e0c6f50b0e0ec26dfc3a71ef136f62a3861a983f1a143e84ba1811e0a62550c55f154127ae4f585630ade2e82595c063232d28462c5929a93cb02242a4849b1c19085610582150071089e1138a11022e2792535c5ff216929a62b18c28949b307c54349eb94d6157c53449d393a6293408981111655274e50c89d3022e27aa6ddc2cf053136ce27a87130e1e164414e8db51b6536e674c8f83029a3c126dbc23f03e20a62158c2b505623f626dac93b0aa536ce27a83c10aea26ba6d1cda311f936c60b68e869b47147c2f48fa09b2b19dc14e46c78d9a1b1c36993249b0716548874d6f820205226aec685223d351e082817084d313341344d45834e35ba337c1a70cdd349e24f931c99eb022c8df4c5f892e49b233cc6550cf1243e1c2890e82c706c40b14c3f89323d225fec47d261d2fe6249932c96e70d4421a433d8e5e0cf200ac0e300292dae1b391ea96630bcc8424abb807a0202525c1772025291e32a8ff4930b19744c246118e621842516c18906952756379923093470c4476849978caa3b1a4c5c6db1dbd26161c18efa8b930c3c2e4497b894e1f2a192c3251e01258e069888691c3034c69348d580be4442460c1af22d522ee13e917c917307ac27148b580ba0fb420e48ab818244344c780f92559228e16386471c29228685d83f3088e3a1c72444c38d96130a3f4c1b90fd122767a2906091370b4c334869691330d9c3b9c7330ee50fa62c983e8912f23ec2068dd088470e2c2114893860e4422447c22f04661a3a43fd1390e0121ee0858dfe90db08cc4d648699e460a8a431c6d91d5920e62c38d14827f0e0c39e813e906f1b4c187816d1e69204e281802a9023080445d47fba02a389c13e90348feb021c03491cc8f671ecc3b491b725051fce76d923a8fdf033c2c9868712cd1fae37a8ef08fc7040418947cb8b5647ca2d3c5a7145a37523ddc0df03b51ee60308ebc8f6f3dcc77681511ac51e3612d8775859208d23b9c6010e4d1d0e1848da28e330e3c39542c38cae0b0a35fc30710f90c66100884b0fa60c642ea46b78a3e428a353d17f11391a8e70c8bd9081a2fc233fc2f707b119ee24987748ce306a40e2466f82a640ca324c111022a29a231bc22b0b9e441c01181228c3316d437286be8c2f037c81e46158e720e046a346118de21634307c68b0e45180639983d307a23d94392407780ee3b4a2ebc9051e3516ee1c4898c8b4f025c5168ee105023bda2c0c09704fa240a2a6c03d008e01246ae454787ea111a295c02300660492293c0c103a51426030875e88f70a0413e8fae88d3034c057444f8de21c9a21dce7f0e4d10d616483a887ef129423943d7893643ca1e4c4eb0926) (q (ReplayFast.packedGroup 6 0x1b241b247dd8de6368a35fc56d1c35144e17a8e0289132f44244801b16fe08f45e185130d7e15ac5e58bbd16162f1c3708ea28eb3239437a8b5e8d7f239472185870de62d7a30cc8e51c86161c3608b5e8a272f0c00d823d0b0e19f43978b7f1d8e13942b58bcb177a2f145a584e7170113965088404891308f400d841397a2101e33b85871c06190c94b83658dea4074523436184c20e5a00dc01b17a107a61c284f5121a34543758e950c26242491d863d138614c200dc365083212243758b7f047a161c72188390a660ec4486814b071e0d844ae895917a62eec5e68a05169a226453883730035056e0ac855680371ba418381370b0e3c3c7839109080e104c3ee87e10eb21f9c41d84e521fe0dec28986bf0c32056c0f4849f00350d86375858707620e3c4868e43107216642b6856b14de280c1b084c306de2f045858e110fb922661b984c391ca2a6c03a8dca86cb0d94241cbc917b10d9676084890dd61cb45bf823d17a2161c41c853311322eec5e681d91d2a10ec0a38365161a0c1424190a51a722b344088bd489072f5c2db866311be189c1b58bd50d1e120c3728d7d10ae17ec2a982210985226639685330b0e390c375856d0ad629bc5de8a0308760d9444c8b0a86cb161c74a853307120d940afc3091d5a057a44cc4e7060a045470891d710e61f644b986191789139627286bd126e420238cc6f511311446331871889132f442888bdb17b22eec4af8489047a161c4868b4d0dc61bfc448875515960762288cbd1179208f42448587121a390c7608b7f1d9e15b42b58b4b1b9e29ba244cec1047a14445e88bd917762f6c0ec858712be3b24586895b0e0a2b3444588910716212c3aa897317aa120c6fd8bd70912196434a87970cc61b047014ec98b0e2f6c4af8ec7169a42844488755159725cc6f5451197a22f2411e8e430b0e3b045bf8ecf1d9215b42b58a6f17322c2c6e78b4b12b61bd456583b107160e3c38287d512fe222c08581bb0fce14440cf4ecf8ad62f2a764ce430b0e15b42b58a6f1b9e2d2c763c6f51c0614ec27a84bd1276262a6e7c6e30e0222443aa89731b9e2f12760cbd3178715ac5e14ebd8d9a1b44185833d09c6291a75cc2771f9a0b143924ead84761faa44cc8e507462262751c30512ee140c88c42e391ca1cbc9538da905c53a36162900b1d1a44ba6ffcd511bfe291a1b0c957060e0c145a58b0b07020d825c0c6df0b6a0c1c931436191ca1bd41b0497391ca1bc439889750c220ec433182cd12e63b2a5bfcb8116fd13fe01984fe970315ac5c04e8d8d960fe42a590029d170e0c1ec4e7f8d0e34525dfc5c50d0a194a11ec23d177e157c5dd423d8ac208f270dc56b14dd2f864398c32979315ac5e44b2797b62c9c5f04e1991ca232482480388c87161c36786c90aa6190c701442791ca109a5e0cb4b178244242998bbc9c07161c8264bb591ca2ed2700c8e5041a38f42e588d69bff172c6224deb8a761bcc7d0869f11f9254e38a89529bcb1a144194ddf8cb21c5a6eac18903a5374647281211d812cde59b81468bf316e42fc4dcf8b6a4474445884b0a031afc2808dfa9b9b1cfc2d583d89b971cfc1c291929b93045488d4dc78cae1c5a6e2c493086d3676379853a8b07160c47e4d9b87223c7c84e487f8dbe199443f4d7b8716197c4c64d778e623672692c1ad0389345e2da84e70dca103c8984cf983963a8a607cf630ee52fb611d928c9707192c32882c722751b1e16286c696e72dcc5bf84cb17052dce26384cd17190ebe6cd83ae868b39a47b18344804f00d40138dc30ef6469a519c48110dd28c604880ce945f1c2c38983d8940f09ec70149fd92ce0ea24f4d2a100263e8a2a5c54b095e0fe2201c59b0805279e250843c93a3124424084cf23ca027a4e2c4ed174d22ee45d8596920b1cc47bc48d78daa232627e84fb0071175e48285d71bbe122c79448bb8e621c92442c56f17e1219e24b869309a91fd606f83bd05fd120e4258861124e120c47440b98b7e02e23dfc4d90d651e160608587021e1ca23bfca4b1e5e01f21c3c59f09b502661c380988d53053c3fa45e189623fc22a1cbf910ce0de2296c0930d511436044920c8807124411891de866f03040668fce85072f145f6840f181d081688e8e011af501c6038805323f107662b7856b14e1058e08c8162823b047467c41c18452274408b89e882c73a0c74686931d1504762b68d248233345c00241079d420c546e281070bd23d7407582050e1e0e1c1c0811d06663cb40e08e25008a05f40b181190efe4a148a68283102e2dcc0ec9010850705f407590531c3640448b782c713cd058e2f48f5d02fa058c7c5815304a2362a0b1c5e91eba436429381d31b1645bc06f90112062058c45d90530ed62dcc8d981d9a3323faa08ec20507020e1c3878dc5020e0c5475081d902020cb40e08e25023a052c71a929a823b17a47ae817d008a03ac141879922aa1e0c3b6811d0ad60272141c5e91eba414c70d901122de0b1c39487250a5a052a131c32b061a48ea102c32b061a444c0ecd23b020f041c0ec8331042607020ecc2832062041c1028f0d1b8a1c3c1c383811f5214348e28fc1065a3cb40108d8b02ce1b340b68f5d04c6414c0ec82898b4610ea131d20f0eb646f42018feb0fbe40440f0827b04c50a0e0838f0d1b8a3a848ee8331065a) (ReplayFast.packedGroup 6 0xf2622a83c88b030b3c2c0455b835a1eaa0b4c1ad02d100260d9800887f70fec2ad49538e1e254a78dc1ad238117e637285f8843b08746e84f198496372a786c06118ed3c1683f8149061a3caa5e4c6cb17912d3e207840d169e282c09b8be49e0701640298db704b52a2e37b86d11516264a77ec2dd1def3bdc6964efb8da615d48404e31881e103450545fd8c4217f2716cf5312d530ce90a8f709863103c2068b8496bb1b6c2848e310ebd2a2e221861a8cff0c2437c836304660d6c36d8143185624da2fec6f10cfe17f45ae830906c608cc1ab835b068e1fac851838901ee040c796908103f22a041c98e2d15152d7661885fd8cfe0c24378836304660d6c8e590170db614642fe4a55843201841984a5194a215b42af8a5494a32d742b18a508cff19fc696492d912a1ff4448875505aa24b4619467f8dfa3bdc1c088af0cfe14fa77bd1cb0e6213924e2c9c517493b4e3988ed28b5316a4774c59516953b9e0e78f2701f24502772c7310de23b4a6c8cd91185d29362b18a4c96b32d645b2467f8e6219fa771c5870c221cc44ba868d17853b8607c81289d8b3b141478fe08cff0db433f4bfb806a11d233fc6f10c2219fa2c2c5850ade2fea5f7c30706fd2a3e1c98a4d0ade158c5f34a8197de2a045474bef8ada15bc5f74a4d87262932442ced111090f567bb83d49dbf12a471bc4ab13f935662028e37202d1dfe2a4877e9a93008c1058fb68b830e0c32e85c116612d4e69e8d489643164421d4a8d9ab22a3232dc575025a0caa00ec65b0db2007258acb211629171e2e38b5299ef374410c820d19ed354e27a8e951aa537461c48e73066204844c94cf7871237444c9832a94cf33dc2b6856b14cd3ade06081d48fd3128c3f448e5861623926dacdb5169e15bc5284db58ada15ac5274c018d9236d25aacb610ad62d52541cc011506158454f4c018ade158c6004703a2361c0c085888b033e1f9c75b4885910a2a4276dd10d1da7161c21d4b598ad62d62768c56d0ad62a0a33fc773178a2c3433f4c1188163042464c5871c0623246c985529b6b1b3c2c38db51c053b3e2b5856115b13b2e1c588629d9302b48c344f1a62a13c43914ec79d520492762c05b00be069214ec61312760a72760c3a70d063ee275fc58b0b613ade0ab92189d5b1cfc8554ea39192154a605c21b234d301e1758dca97e33a8c60343bb97e2159460543b387660eea67dc3891ea91d0e6e88dc28b8333ec14f4211842217043a14d13a20e3aa2237c46f1517344c5454a138ada284a536ca6d175535662b6856b14fd2a366ac8a8c9d47159490d4c2d983615b454b4c07980e15ac6164e9380424572746c3b722ba4502737c03704dd39a6805864e868f0c241a3814701ee0caa71ec3eb1ac1389606784d9124134b637e853a9a3f347c69649c9a4e22722618c6fd0a692fc6618856717e1388e594856b1635386e48684b70be13446552856d186930160e88a9d86ce0bdc1e74585953a158453e446f8ada3442235c5850aa62a6c235846f14f12fae5f58c048a5314a436a4e1181ee0d6a6ffc9a31de1082627b82089bfb074433f4d6780320b3c34c4bdb829a359a238c4710c95006639f81cf00311f861b680988d7f3b3c5ed44138d7e104a3e8c7e10fa1373e1fa90e6867b1cbc33b8655067a3a346ff4dbda3021c926d4cb3706a9368e3ea818512fd1f762c887dc97bb0b7c17680ce94e729cc2b18bdc9b331cc421d4d7f8de21a143954d698186074a69cc595019d33e66ec8ee504fe3be211bc733077a08da607cc0f19af335c240847d1c3d335e82b848b1c45303e7129067090a41625ebc3a3253e2d2a307c6f30b2a183a38cc3850e312f4e886914097a339bc23a4905874e24125e6cf1d08752f2636786d31b792f1e5e187f124d2033a472c52b065d0d164ea83448a5b23942964a3191ca28c25e2c8e5181d235e47288d69193239446448d591ca235211bc8e5046d08564728214906f239441b47ef91ca1fba3b9c8e50ee50b9e47282e6844b239411240fd91ca03f25e1c8e51d950826472820883af23940eb434591ca0d125e0c8e522d9001e4728006977b239482f4bbb91ca410203ac8e500e92e064728d6896ff23947714b5f91ca37f25a6c8e51afd0b8647282e0969723947b14b0d91ca3d9a585c8e5207d2b364728e68959723947b24a7191ca3c92537c8e51e0528464728f18843b239410e474391ca1d0a501c8e516bd264e4728ebe92db239475b495991ca25b249bc8e51c7923ce4729248915b23948b3489991ca41ea42bc8e5115920ee4728cd68fe323944c9477b91ca3b123acc8e51b511aae47287f08cfb23943bd44bf91ca12fa174c8e505d108464728210819f2394067403991ca00e230cc86110ad122612586b2882729c42b78bba87d3172c6cc423d8822280a0f4c58721023a4c2ab41d98b2207a200dc01b0c5a006c5bf823d09122eec0ec83e9177607645ed8b9b08262f5c5e8895f0b0e186433e875901962f545a68acd060e0e4488e82610d55122624486be8fc3438430d46ab9fa6222a244c23d003612241f4c6ab17a10bf647283850e5e19dc32a89151f361b0436183e9067a259c3258f630a9e0bf40e5918f19f245048da86b28d5723941c285871c862a6c30c87970d56136426b8f6311e5122624486be86cb19dc39792970e46)))) (q (q (ReplayFast.packedGroup 6 0x72c20c87390da21b343698bc51afa360c1fe41e5947214fa03bc24b00ed03f66088c34819310342078ace80ef0db4036817b0016374417282f700ee0fcc5388d3080ef0db40368e730d9a0e040bd800b066214fc17b86d3046e18548cf8ee90a6101b6036904502f61bec1b683091c960e043f0406d82f60db453d807707021cfc1ec81d100da17fc1a2407785f201b6036821300da29ec39f836d02f60e0400580c907b2098c03b832b0da61b3418692af02f614cc10d8937088618ba03bca7b0192002c036805f07020db439f83d904c605ec299821b041a03f431786f700ed0326125806d94f60db40bd80c905d601b2064c8af12561b34369838106621cfc1ec86b1233e01de2dd92ae80db0db453d806d077a24ac366817b00ee0324310874b1d7d03260bd8a7b0a6618bc2fe811c80ef0e0417287b312561b3452f406d85ca0db41c08331154624ac1858f1314f61ecc457830d0da21b34369873f02f614cc2cc8507062a0f4c8cf839f255e3a1c067844511023e3c220807716e23bac11a8d2b0ca621dc01d862f0ba22a040f288c70cb639dc0368cd7146a03247a882b513ca403a064c2af0192381c13f86331c4d219647389308bff0e04432800a8b771b6c465805f064608342ff85ba9197182c12d46b18702232a03bca5500ed098e8cf826285d31ac454d858905d128f62ff8dd693bb405c2558d58926317142dd44c399fe35042298df1000a130c0bc8e568b7724c41048038898739942298e6686df4a4c4ee417b82f614ec1b785370986372c0e7838106623b1479344c382f6048429d853706de3c641b78dcb11b6073c73985bb1fe6461c83b88390b0e130a50bcbe31796132c5ef4a15826e169a1eacb4b07a9239650a8d628827198480343879d6e0f3a0bdc3810db60db40bd838712560cc436686d100a63b1a1c3c25102f705ec1c086db142e0e1c1b6817b0702294c209904511ca3c0c51c82c30c5d104e10d84190826294c51e853b06c20db43744a3d8a6e0e041c3836d1b990e1e1b6817b07020be417b82eb05ca092c82288e51e0624ac19882c30d9a1b447898c77004a28f4529862f0a6e0e1c374841294bf2f5c343858d13f90e1e1c385ab09be38dc30a4a538c4e14ea51ed0e11ac2194a51cc7390c4e0f4251bc2c314de02ea512c6e90035285e39e8f9a942b3f9c22a8fea93f319343278095084d27b61c0836f0e720f624eed1a30661261e0308ec682f705ec316853a919724ac18583d0913b3e94704827f1fb10ade816902b08a635e215ac2af056e0ad480c417b82f62a0244bc035004a04922a3c6090a8d1d2e15f859f0e9627f242fc66108b51f861848f408f1b00fc01e800487a31e341e847b38e7e37f2374c89d1dfe45146c5465ba0de419c31990108c33077c3d9925e8737142c83243978cc224221b0d023234a34520bdc5370a7605ec54941818992225a0bdc17b06de1bac50b8f3b0702189c31588af0fc21dcc1c7818106c230f45728b970b7219941308397060e2d9a1b0c92f1092217c2b68a9714720e6c52f418187021bac1b78f3b115e1dcc3f091270c56189c0bd8a171e0a2de40c0836116ee2d045ba861915790d8649788490ada2154529418189ce04dc3748ef9030215b45318261147906062db840f1e0e44c41808b5c82ff2d444ee8a250c3227e20bdc6eb06de285c79d838102f62d6c5c78987060e1dcc1c7836f0c4e1f8460d836115ad05ee50b88cb06de3cec78286eb06de3cec1c08627115e1f843b9912713da04dc77c817b14ba098451b417b86de0e0432d8ec302fe06040bd8e411bb21f1476b49ed96c22cf455c85f90c3318641cd48cb86de1bac79d838113da232c4f98773060e0e3c1b786270fc228544ec83618b7219941b04a938c56006a50bced106de3cec78283811522285c5b28c1d172a04dc32d8ec302ba309c2c3815b1afa07a2534ca690ada2a82534ca691525131e2638c169dff3bfc2288d849e830ca4195805f21913c3620784e722613c0e78683308fc30e0417587e104263c0c63b4f3b86de0e04822800f06121bbc45080f71c95347668e870094ef2fd42b18a769a5f34bc51b4f3993b615844eb4e5f9a6a397a51dca350ade28ea51aca350ac62b4279bc6f50b0e380c0ad84b108ea07a479ac03502d92b0e561855f15813cbe37a8e0296a328a42fc8a2495132d4454442cb85961c92590c093011e0a824c4c6f316410a7e32e8093011e262414f4f2b8e623b6a794c92d15593c5e2b58ad29b23159c5c24b7397162e3455f8b73213d27161838afa89d313a44e249758b0e25d25d4c38b1b212e8e78b8ba90ad62e8a4e4cb79139128064f8856113ed24962c389728c9324943248a009e4b1b2c1d84d918cbe1e5a604cd910ad615946044f1f87ba0f2278ed107135d344e6898124838307041148a16899b133405f4a578dfa18ba177c2ef0cba295a56ecad7085e2b7267dc52710752de62b5856d138d29662b589e093ff1b6c67d48e9940215ac4ff447f8cca23a423f869494af0a6c151909b210d294e52c8a530bf2295a5bbcb7916ea2ddc2fc8b6691bb360c46e4ee39c863b8a75fc7311d7d1efe39d87be804f0e240134169892a05a21fdc6cf07f51fd615f87f49b2b1cbc6ca4d838de6360a6b7c34f1add39860348fc2906f0c4441b48a1861239823d5c4a71141) (ReplayFast.packedGroup 6 0xb9c1b88f89247214ac148872b20fe300c37586d50b661c6c29b801b06c2108419487151b32163422c8c450c9e1c8420986e911d201e412b88a10bae229c34d8b48914f060453648a1958e2e7c50a8b428827294451d8a610dd20e4420945d5801e0dc47c482e70db60cb40fc821b11421bd432d8c03047637fc2d98a8308de299c51d92070ba922861b88f89065a343c10d832b001e094437686eb06c2106429b801b0e1e052c0b782890986272a440c9c31aa513e627c8f1c90ef37c472c80048e970b9c60642cb9806161c74a86d30d9a1d2a11ac2350eea0b2a42fcbfb02d9216e39789b912411f4685491270e491efe3a58c0286e30d8c1b8875785ce003c60684e58e62139429d474b8e623b6c840472b9ee20e1a38dc26f09c6033434488bb0e551bb61738c028dc3009401186890d0e09bc23986508c67193432785cb08e51716173811c88db1a149088c1f0b8a1bc434282430fa2497485d85910eae35fa17fc46d0d0e192a173c2e7001e3bf2173c2e70c421b84173821b0c660d8c3768c0b1e5a1bd4387830906ae18a46de87150bd639cc37e800f1a5a1c6c1a8822305fe43040718ebf14f51c6e367853f11ba27749578ebe8ddb18cc18482e70db61bd490a821b06c63dc479646e185ce18cc184821b06c63cb41c38e731f1913ae02084ea8d3704dc5db4529823239b21e3d215078d142639886d30d9a2e0c77d9135087508762df865725321b6c10e8e7307da0fbc3668b82864f1c6c622864a84cf11cc89a826685cf14a431286e10a1208341738633061214a436d83270dda34c42ddc9ff0d36405a193c6330dc216ec18485090476094429486f506b6006c20c8a7b202e1a8419346e18a120b9c31983090b761b6c30dc23b0a2f1bd43f591071bfd142631985bb1e5a0c2473985290db61bd42848d2d13aa006c53d90170d423afc28b91a30dd1173e2e789348bfb075c32644718816103c53e442793f2024c213847100710b9e29486550c660c2436d86f51d8219dc39789150e460b9c1068219091217f43ac802714f50b9e29485bb0c660c247968e730dea1cbc33b8723122a3b0432a852b04de354425780cf05ce1efc10442918caa1cbc33b82910cb61acc3648f13148d0a4632d83f705210d5e37a83a7045e0d5a111c35b0446096a2fec4270072268432586510d1209ba294c633061216ec36d8529071239cc30d86f9046626ec2fe8357068e171445c867f18561ae40638d5c8c37186c31983090b7614a473981f9047234645a942399a9a157c11c461b8c661bd418485bb0a5239cc1068dc30242047c37e86db0c361b84376c6b918ea184a370c6f50fd608bc29c8e431191186e7398389001e1b6c33e8d751c0114a631983090b761b6c37a86e1046626ec2fe86850b8a186c2948b368dc318cc00786e10dea1d2c2ae46e18c6616ec3708db30b22444c8d888a08dc31bb437086df18591bb631985bb0dfe224442d86ed0fc311bc37a83090db629ec79786430cc637fc54682210b6a17ea3a5c7310e0a27ac51d892d15051bb653d86b19b82161c79783a71b26056a33ec5871c863a5467b8037004a386221ac6f10d0a17146bb8435202e186c1d490e1058a2efa21ac5c50d0a1bc43ef864d086a35aa19ec72f0cee1bcc6ca833c8cb71cbc33b833d867a1c8a329c65314ba15bc5c246538ada15ac52d4633801e3bda30ac5670bff15ac5c945bb801e0d8c77b45899a462b82290cc3b0ad6305228bc897089113de2d3814f19f908f6502823d141105fe0bf8a26888b249c6fd8a2a888718ac20c4441954e2a945488a990b6a229a209c2571c390ff65b98b7a87a7275c2b589d8856b352c15a8f84879316ac7644211861a084207ec6a301f90bbe31282ee8743189c29a439f8a0e0f22177c21305dd0e1e10d82c287030b0417f436f84a21ba21b6c36d06de30da148c6c905210dbe205840f18250db6206840f17e50d1684c8a16864f148c37443158a2e14846e7417f943a05fc51442e99dee047215ac4531f0d05ee36d817b062e036c0608076855f11245b88f8f019a39a2148c655132e192a133c6870e51092e37986871c6508de0db8f5e842344346c741e585ca0e1a036ca0f0ad62862007c06d001e0e041b687b302f7451c0428053066101b61b6806c80ef0a641518659264901b6007806d04a24112036ca7b115e33dc012800f07020dbc04282f7046d003e0bd836d00da01dc0f281610742372c46d800f023e0c2482283810db63ab410882e9052233dc3d98d97019e172c2c4885f15350796104807705ba01dc825807702f61bec1b68309064e411436d875f03ca00c405e80c709c2092c37489570ad6257a125c6fb0476325c1ad41e580ee0c240bd86fb00da0db436d904519ee365c2e5853f0e72099c125841313d901de036836d00ee372c0b082bf02f6236c1c08cf70f66079401a84f7019e43ec91d8589088226f20f2c06d06da01dc6e58161057e05ec46d838119ee1ecc01a84f7019e48ec2c48441153614c45e086c908323b6203bc8af00ee01b41b6838119ee084c175803703c901de03b82638c5614fa03bc077041318b429f407780da0e041b680770656048408f8329001605ec36d82090dda242433e84f70daa172c33042098db618bc1048cf6846f1ccc1ec407780ee002c036836d02f60e0467b853f13da)) (q (ReplayFast.packedGroup 6 0x3afc4b989dc80230b7c1778ef711b6073c39f86290dc61bfc44887551116009c37e8f5b097200440858223124a1a543318e030d9642040ab895111221d5444587e7163202fc5808ab117dd088e3f387d32216088a008c1cf1eb63c9c00886130a75088e5598b1916060c1c130837b04460e3c0ab820d03d10bbe16f86fd05dd02ae6cd889b01550bbe32b86d91d5a139214dc55f170909ae135829a85cf135c1ea42e3804e347a16fca7b0db21bf45478efb1802041c29d42dd84f62b4a165c7b51f010a4661c8c1d085e2f62144c6570db20e343cb42358cae0b0c2df8d432206086c34486e104de28da111ce2906fe0c1c57c421d836e0c9210dcff9103609bc0668a48843302944c04213a53205ea108cf8f16e2193a106c4ab09521ca20c0c65d0e3e1c84171417f83de16ba0bdc6890d0e033a0b1c56720d1057e37986130b22220208fd2051d7101c639983a51ef1009e038862700e2009c36d8757023e1bb427a85c9243a01c418486db18561d0c03883090db6003c1b18233137630ac0a182dd0cfe2ed438786f70466088c1ab860f0c4a033c86080e31d7e14fa08fc00f00e2009c3ab830906c60b7417386db203e444c7968715041a086433f8865017a24044898947137e074c727402780e2189c3a5802700e2057c37c8309023e08cc4dd86db1bfe428c2ac402780e2057c37c8309023e08cc1738ef1005a009c534415f801e01c41738ee51805047e3a585c5071201c41b186f1001e1cc408f830d0642057a08fc00f05ce01c41b185c507121cc40bd821302c60cbc30886f1023e3b6c0f48c0282f71714007807106c618941c486db0f2e10d4310866082c701c41b1865908d9057e1448edb033d041e27a89ae81cb2ce4394407181ca01c41c48371001e041c16e82131f12057c36986cd0616058c396817b046a096c16f83a91b79058e1b881071f120c3416e82e7001e303436686d30f7d041e072807107121b6c083862b1b5d048646f868e823b02f404241078e960394038838906e21b6c3cb81070612302c8d386610b76186a083c6db00e20e243cb873101ca041c10d86610a76405c202858b13aa1a0c34e929f1785041e00782e706e201c41c482cb0651039608e807106e21b6c072815f06790396083865901ca0842083c11d02fe01c41c483710db606040838121023e136c20c801b02c60c248d383e9041a094410e416386e201c40c0801b083205fc26d8107023e048408e86db02c60834191825107d2087669586e882c70474108872d00e2041c08f800f131244341b8817f02421bcc1c486db06520c2c11a821d0e2e058c0d0421d83b6037c866825a84230b9c0bf8c0c820f0dc4038811d07120cac198830b061a086408388e30b2238620c0c21b043a0e1a0bfc07106e2047429982e70cfa300a0afc38905ba0bba08ec53700e20e2436d83710cfa1e5c32c8107023e057c03883710cfa1b6c1c487970cb2041c08f81210cae1cc4007811d06521b34185910d046a058c14481a082c749e47f9825a823b0dc403886db07121e5c20c801b0a760d84128910d07921ba2083c38906560cc410c821081fb0db459340e58e5a0392038ca7b00e20b9c299811c816312c439140998ca2192c344916e80e301c404c80b11e6e14da058c099001e17143758ed30a6d02662ae807106e21b6c05886ed0dd602641848517045a08ec0c0832c81331bb437583710162006c20c807106c2003c36d85d70132344c02986e88133003c37683710dd6175c058801b08320d841b783710dda0264058801b00e218b4083817f1c6211144288819001e1bac39882890bae05bc20c8361065a0c046cc85710dd201e418b845f10ee03f426489c6820f1cc403886ed0dd60dc404c87d1001e18b414485d7029605bc058801b08320d84374831704a2095c19683011b3215c407e82910e42058c0838391099222820b1c16314750e4608384c91bda28ec2d382d5029a2d3c7bf4181912e173a058c2e70c56300a038c071030201c40588371001e0c24186812500a6225c39586db0da21b344c382e718061cb41b0801b0a6e10ec2c684590dd102c603880b103033bec29b40b18a6e01c41b883090d9a003c058821b0dda0d8412884190d36006a058c07106160c24366873106e2026438d8d471d7a0c340a486d106021b4c173800f0db60cc438a8b830a12193404a90bb05861a2434386e10162300c00d82891b32175c2b887210dd24bac03c80fd052222cc4e689cf138e16d40c040fd888203f443b4291852229b4450840d09923a92148cdb91caa0a4426481068523293c1c88a5a84432ce43c9407186e2003c36d82210522104c29588970842171431686eb06c214dc60085871c8620e403886631b323eac00d85d5110a16cc2648b791415175629b801b0dd212e42d585b31a221a8c95545b38d2a21cc43a884b10b211bc3f08a8d0dca09b46fd840f17c9104e11083710db60cb410682190b8a1bac29b8c011c86235a148c21b070e3e34196422186e23e2436d85d50a56225c86a82910e56108420986f50daa16cc376872d06c23eac1ad8221048a006c29b8a830dea161437484b90b3e1c8c3318695117a21d442c8a8d14ee1b942fd44138baa225c395842106e20b9c0078c030dd60d8429b801b0826094434dc6e90baf167c6cc44138db6175444b90d5001e) (q (ReplayFast.packedGroup 6 0x386c6028acd017e033a172c05f043d0b3e207840d173909ee0498ba0845b00cc187822d1de109ae8f68aba82bf009c0af42378d9611aa058c2250161088e11182371d85088e0d781b31e1d06062c9868b1065057e13082cf05d61bf40c0870511161f4c3f388910eaa22243ed827b05de088c382888b04c21bf42e386e304d634c40af853884d70b945c289f10abe04545c4831f03f209aa172c7d3239e07e41358d3084470bac3998385039e236c00c838f074a0b9c5c689f116760c0c8848b870b16088c101824b05c90bbe0c0827b059e1c14445884b0fa61f9c448875511121f6c2b582ef05d6098417991cf03f234c42b3826b185e0c2c493426b870a1964135832a85e7159c5c942ef85d61ccc1308385039e236c00c8dcb071e0e9407982e7167a2e544f9830322122e3c379858b0446080c12588fd12b10b9e8eb887b1fbd0b3e382888b04f60c641678acf157e2adc3718dc913ad0b3e0c0827b0e0a222c2b5831904c22b7c55c82cf0ace2b6a167c3030dc615ac18c8ac1039e1f9c3e9838523ae042c767819f1eb6055c25c82ef06f909ee0c0870511121f6c448875504c21bf413d8b1505d6073c46d8019071e0e941678b1b15e62bec4f0889316221bcc80b858b1d7e088c76f868505cb37ac4ac42cf8ba215ac5948af515fa278c4498b1d202e0c9400d427b962a0604382826111b609ec5878b1b15e61b8c57d88910eaa222c4258d35124a2c5c2da850084f7098446d81cf03021c14399856b155a2ca457a8afd0dc622443aa888b0fce212c1838e5f0b0e3d6c49284b9164a1a5434c8fcb0cc609ec8f3872882c7058c78b8ada81e747f4079819e83031bf429f82610dfa0be400c83a511b60b9431282cf03020b9a172c3c907a90b3e32e82f30e7a0e140e7801901961b0c33c82cf121e029479142cf859e033a130c02700f607e42148d1e83ff1cbc130407b80f607fa130c655241101ee0138a7b05ca098419c82e500f6347c533833f0ac615b45f38b851b820e3c6d1433f94b629d41c98f2f0d0a29fc40987d486730ce4172856f0ac215ac53d8f37150d0ce62b585610ade0b9453d8a871e5e1a14546830b00550c96331892885cb01ec77b42e3925a2aba167c655058a17f203dc07b14f508f62068bd4846738c411e41ff802211ba05fc3a30dea07f42f883670d1208bc05f8da883fb0d9c119886d1d4e051a03dc1fd00f60d9c8228127074624345b5858702de17c470d86630e0a22443aa85a3153a0f3c05782cf05ca22cc34b88ff019d07f6008846f00f607fc0fe82e283ff0be41b3873f0cba23dc59883831aae1ecc6a488991dea075c26b81fe85c701ec8228d1e84071a1480b41fd92b634bc2b58d2080f7004403d846f004e1bf468f842903fa080c6da8a810dc60c0c2db8701129e2a3c4bb888b11121504281886110fa1f6c6d380ef07c20cfc3a4833909e501ee008846f07220b8c4ad802707f636d43718701129e222c44889c10fce1d541c1807b04ba194c75d838f06490e461c8888487f70e440088a5687ab405c29d43c98d021cfc390929f17ae2c3474f4391951e189437e83878b0e37aa185c5d106150bfe2e582fe86ff12c41fd437b812238921b8c2b90fd10dbe17985c0868f0d1c0a543638e621e121abc23b1b6d089e0ba8226867b22ac0b743319e6a29e2197c6f30b2a259a195c659121e43c479986c10fdd0bd63479181096212dc17a43299a0a259a173c8db039e0e143998a9b09b20b9a192c6851aed0c8646d846b019d0c2e206801a8603356c2298fbc85df0e3c6b342df855a39f214dc29b05bd0a2694e89a0846b1ae427a83008023188400840ab94de3a8a008c0112395028e39887230dba16c2008c01101561bf4314853b1ab2277420290171d7e0e3c25881bb0b1e25fc6a740118146004436c86fd0cae1e5c1c586f50b7e1b6411a8dc10a7613d433385828147004417780ab00221bd414486d925320b0c5338a7b151e370479785871df60e3c0bd815b1bea48543a980a30bc236ea180c34f0a610a26008828905df098453d428994f602ac013828884c33cdc54740ab81560044130873307461bd42f882c105f218848c0429ba21a3a4c14d42df839e0e1474642618c421bf4130853e85bb3a9c2e141e5874617c40f2918084c3004413083671b950a6e0e78ee717a5098600886fd151e081629d86fb1b62050c2c140bf86ce1b2436883a306ae36f2055c01101564a6438c40ab94f6195c36c8ead0e7e0b0c00880ab05d60d9c1c182a312c60f62055c0110746370411a401d87461bd43b940118022171c0088a8905be007477b88db039e18a40088b570b0e3d6c25c870511221d545ac8973017e2d5200ec01105de171a008c0111dee197c36c90f08023009c00880ab05be188477b801d0dc61c0444588910fa621843aa8b151a0e0eec6048bf110fe0814130827b02c5098643f820508fe0b72055c6e304c200443148701112a1ff4448875511161f9c3e98631004e17443108b15129e341c02583bb05362e8c5f880ab21390a6e44887550c2a0ff2130c65705be1b641c287330e2d004616f86d917520b7c37186ff11161f4c77b801104c20c040e783850dc60c2c8858703061a158414d430d972204544fb430b861615842af8ace86173b3c568430185de00445ff4261804e004469f42238b16) (ReplayFast.packedGroup 6 0x1c847f685011f563bb20fac43720360f6c2f08fe882d703746b1806901ae382401e808701c23dcc0718fdd017a32bc3db8153014e39e47d580f70a0e148c28f8fe7086a3fb40d6816b01021d6c8d7880b25ca18045b784371fc63f647f283db06aa07d4030803882d703746b180e11ee61edc0a98e791f56148c07b88d1004e3c820a1c0dd1ac6035c704803d01c23dcc0a1825d1fda08d4468816b00fe0a0e3db81530a3e07da0b5c2351fce128412e8fed01c63f7415680dd1ac601a406b8e09010e03847b9875b02d6211c0d38f4a846b09747f681431fca038c7ee82ad01ba358c03480d71c1200f40708f730a3608d48708fe9093a12148c68f4b02d63e0212ec14301c63f74156866301ba358c03480d71c1200f404380e11ee6128c0d688cf230646bc10388d1241608d606e80e1018619cc3db42079ac63dcc88a87b702a639e47d585070a4610f47f3416b8eba1da43ad81431fca038c7ee82ad01ba358c03480d71c1200f404380e11ee605ac42381a91dda03fc0ec84851fd2153c0b941d9a5ce02720b5c4a1093a3f9c4cf8fe8828705ac7f384a101c63f7415680dd1ac601a406b8e09007a021c0708f730286076446791af241601f43db81f79f5639e20ecc0e11ee606b40ebc1a703523fb40dfcf4b0d6e3bb20a1c0e11ee6050c0d681a91fda068e28f8eec828705ac7f384a101c63f7415680dd1ac601a406b8e09007a021c0708f73017a32bc46791f5108e46bc3b487c7241601f43db80a7037e39e428c852502863e940f78bbd06463c820cfc4c11cf105ae0718fdd055a03746b180d71c1200f404380e11ee6081c2fb85231fda1edc25181ad2415058e6b18feb11ca115c85a8fe4814f3dcc6b187b702a6467c73c405f814e058c37e8027162a05ac02f895b11162fac3e988fb0021058e0eb81630c5630320b1cbeb181a029c10081630fae213c7e5862717e1058e02f88b7014f029c53d8d3102c6067c0ec8536833f30345b5815f0505029e02f823502c60a740b5888b014e302443087e70fa634c460680270dea2c548e781f900222fac0cf83c10c2616440ab84611fbe144431a419f846a14d20b5c7051819029e32c8a7b07161f4c3f380a7004e2c548e791d703f2042c0b582a1034609744d2416b8716062c6b640a78fa619646988a7b0716009c58a91cf23ae07e40858b21033e0694956816b014e07dc0bd8426853b08d477b8c0c850716545f54235846a058a110c381044108d669884230469017e02f85ff171508d6313829d046a009c53d838b0e5a262460483bb0b8e2c545f8886306061b9c33285b917d6006c45e82dd0aca0a0c5f242dd97d23c345fb429d94f60e2c36b829c846b29ec1c586d7046a0a763968dde846b08d41b586ef0e5a1c944d38ddb111e164416e42358dde1b5c39686270a6e0a742c888fd0a4608d2211c163084629ea084cd690a4e28c480481088b87226429688ba8b8325b48bd45bb84261a3a10ac907133208521cdd07107363c422dbc5e7083116ce1ef848507ae38e404e4529815a3b840d244f789ee001600285288b5f022c7be45a58cd6119a131c1e304c510f65b7843d20ba17d47f2424d8e7e0ed42d841e3874609341b38027045e024c0168095028e078a2cbc6f312cd00761b4801c8b2b085c008458f86322f822c5c1f90021159e3088905019d047600f811c8ac31e3403f455d828e284491d455983da1f8a298c06f011a12648c242d7855234a20dfc281250606fc16b42ef85de3c82244c1a5034203e484b41d7804e2c5202fc5651b21016e314805b03d614ac012806300aa09bc06684cd049e1ddc512405b8c5214ac010805f00b63c9c0eb819d1e16101c88641d78126073424482c703ae3852244c73b1e1619542d584888a5707ac013821e852f016c44f9191052e16921a4c48b217e0d2228bc49108fa4912284c7ff03f514068ad880b0a16127c79f813889e313fc0f743f587ea13c2279c5a302da1552273c9a114f113964d08472899b03047ab44c7857e1e4a23fc44d0896030c997446f9c42340c2298e1e88db128c250906288d73a7468d84531d35117e4a58e8e85bb1bd416e44598456048c4b68e10888b408c8d28722882706d481c4377a39205442298f0886030c047dd43598956345219cc2a70e9d0b9e37a83a305b908be117862b0a7508fe3658338845f0d9c37a83a305ba08fc1b386f516d60e8c48682dd0fbe08bc0fe8e1b089a08b400d801d05ce0eac1e785970d5620ec86786e92266104c1ac8575106e00ec030837713820ccc67e890319f213dc3c588ec888300cc010821e886b3f9c24f8fec882743bc0a344119d423a6c2288e9c880b39744e443779d323a14729837712e10ff61c588688243048468a43fb842a0a62188c6fb06210f8612885ea83cb1ccc0f2801d870a00721ecc61112b104661c1801c800b001408c82811d050d5628c866683c73cc41aa81e30ca10f2651f811113bd0c461888f4e87232cdc883814683c708fc0f1437d8e1a1c541ec41f7861e07da1a2ceab0b850c7e273831e867f1bbc36b83398d9e1b4c6ff432b881e2c3a18fc31f10a10a0e14184cc864b016c039431f906a1412141c8710bf108f62e88283082208f2105c3451882131c5f141f7841607da179c6f50cb50bbe1848e971e590b9e00e8713017f1cfc12685f10746))))) (q (q (q (ReplayFast.packedGroup 6 0xf8c046806f025a3fac24a813301860304657875b0eca202c972882f246610dc7f184d50bda141c28586910d1e3bb438e8645166d000e0698f73035a03547ee806f025a3fac24a8133195e000c26a88670d223fbc0cf8fd9054e180400991830291067e2f083e50c062682009c0d51fba01bc061801307ba47d47f2919500ba0c8a0a4c133025a3fac06a8fdd10ce3fbc24a893b09aa1a440698f73035a03446b180c3195e10dc43c85070a1617b477683e51fb233d4420857d0a820fe423986d5006a1bd40a4400381a63dcc0688d6300de04b47f58495026620a44129183033e156c001850d00261edc7a584370a0e428a0cfc0d51fba030c15682a71fde3f643238475006e0e620b5cfed0846067c7f483f305ba382406a816a85bb3fb4211819f1fd20fcc16e8d6301b605ae7ee82ad054e05ac7f742dd833e3fa405a813307763f7406f8f7305ba39e40a981830f3644521ddc133077620a41b8d1af15750b760cf8fe9016a04b47f584950266030c16e875b0eca20f441784cf091642ec1b88fe485bb01e409984272229067e0968feb092a04cc16e8829104e46bc40e8769033e3f7406a80df01b638247b98d630902130488a8e79084f1edc2918faa833f04cc0968feb195e0ab41538fef1fb2109c70484810e8a3e940f5843d1fca018c55d8d6301b210b40cf8f72887b07ec75985410a9205d40b78f4a885b030c05e83eb00721124876860d1d51109e0688d631fde04b47f5824702823f9216ec133025a3fac267848108fa38247f280d51fba0ab416e4423825a3fac7f68133001a382406880d501a6358c7ee842310ce0eec7f78fe9048e145c7f244239ac601a47b9812d1fd612540998825000614343db88a51e95000e0348829104a46bc2ad800300fd0eee85d8133025a3fac65788671fde181449d8107212500360968feb1fda125409980c3010e0034776806b036e211c3be8825108a133c24584811fca3fa485d83718a8215ec2838b46801b04b47f58fed092a04cc06180c1017a00347b980d92622358c7ee803d010237843b2848b105e3f9443382dd848e3fba0b1cd63007a04b47f5849502664902006c087025a3fac7f68495026603040b1850705ba1ffc2ad8069000200346b180db1fba43847f4848113a2119c13c828104fa18c47d28e151fb10b76099812d1fd6030c41284cf09162d1c7f241639fda06b4043812d1fd6125409982dd108e38344128541099e12040b142dd8266148c4b0425d80d63bb20ebce7903ea3fa20b1d0bb1fd104ce0eb812d1fd6030c0998247026a1814283851b02c63e3c7f680db01a2036466b8fdd1c123dcc1188767107a05a2099c1d7025a3fac06180bd195e3fbc24b825d1fda0eec7f290b507d62d1c53585ed147a182428385231dda01ac0db82dd02663f7406a80df1c123dcc3db80870b360f0473c80611d522a2c1b892a51fc605d415c91708783060c7448f9886e3030405e896d13f904ce06080bd0266382402e896d13fa3622099c12d1fd63fbc34982ad1fda06dc0358497010e26ac1b888431fc619b431886c702663f6216ec12d1fd6125c06d80d11fba3824156808723160b721ddc25d1fda04b47f5849708ae358c06d80d101b23f747048f730d26122c118859b1cb509760968feb092e075c06185f723f6146c7f28fe9088e115c046847d006a00946b190cd01b603446f38f731fba38247768231055a01ac0d4918a83af04b47f588e51fce036c06880d900de124c2288fdd1c123dcc7f2808705ba1d9c3b481431fde0ab48fa855b03ad050e06d8fdd00de04b47f5849301b23dcc0688e09010e0b743b392e51fc6097406d8fdd01a2382402b812d1fd603647b982dd0ece46f41dd8771105e124c2cd81ad09a61a440a143bb825a3fac06184811fd20c8e1f685e108ea10747ec86310bce410c7d242dd80ae08c4165c48105433da47f442318e8a09447d24143825a3fac249806f028608c47f4425d8e423fb2118c0d11c12021c06c8f7301b63f741288fa5050208c43b387ed250639e40ba8f8c84630fb442382a702d717847ec414380ae0344704808701b23dcc06d8fdd025a3fac249806f01860304657848107c609447d280470e8a0a043b391730ffe4b9415384671fc63f64318868f0d8e1c74310875e825b035c06e8e091ac605ac7c0816b02863fbc06e80e11ee6035c70480e31fba030c060875b0eba1ffc3b4812d04ba0a8473c82311fda0b2c3de8fe50d4218140aa8f8f0d1e0f6c7f48631090a126c23342cb91a216dc7d2928302ea05e4881816d1e9508c62cf86a109b507d60ba81791e9603e43c741c38ba2006a096c16b02863fbc0708f7301ae382412e82a11cf207d40e18fe9025a4cc47f641c381ae38240708f7302863fbc0b5825d054239e499381f4825b03847b981431fde097406b8e0901ba358c0b582a11cf21d843d3875b00d208c416581c302ea05e40968f4a8597038c7ee816b01ba358c06b8e0905a2121c16542a18ec21e9c3ae876903060a767a684c084bb06b40d58fed046b1c847f141f59fce1d843d3875b22b605ac0a18fef01ba358c03480e11ee6035c70480e31fba07d424c84351fd208d4283851f1dda230409d8f4b01ce1e3c390817524d63f8a11ac59f0e42200c7f18f4b075a10b20fac75b101646bc04392e50c023f8c7ec81f50a0e) (ReplayFast.packedGroup 6 0x358c0a1c133242504962838003025a3fac0fa851b0a3e3f9c77681250286358c6f790e9118241e47a54143824a3f9c09980db01b23f747b981a913d20ab40a141258006049406c83231ee5049600180c11ac607bc0a78e7901f60184092812903960c241d442319ac600f40438133207107d67f180bd018603040fa8f73115a3f7415582311c1203646b1803d010e04cc28f84131dd907d67f18507000604cc0d581f51ac6036c7ee82ab0a36147c7f38eed13d20c8e0a682dd9cf20a0e01380fb1e4107d609681f51fd508c60968feb01a2034c6b18f7303eb146c16e8fe683af04b42468fea837b07d473c419f81a2382406c8f73098239e404e81d702ea05e42a0818786963d2a001c003033e3f9c0de8e09030e0a0c7f2812d1fd6122c06d8fdd02660c8c7f78c5f104e1da4118432380de04b47f58493091608d406c8f7301b63f7404392e50ece08c2165c1c3082d0a0e0c381bd1c1204b47f580570596061c06d8fdd037a38240968feb033e3f9c09982831f4a1d143b8882f18be050e0a18fee850704cc2f3801a830f06f4704819f1fce358c0c3812d1fd6124c099828315750c562838bf8850700f43ae87650ed220bc04e8569099d061e0de8d631c1204cc1b88003037a38240968feb09023fa42458fe51b0202f406180c1033e3f9c05d8f73115a3f740998829030e132c0ff8482830f06f4704812d1fd6000c2408fe90a9604cc65788671fde24ec84640bb9c12358c0968feb092604cc0dd80bb03de1e9441481871fca0a0c2678d4509020bbe7a583e71fd10a0e096859d1fd5075e260809d187e075a0c3c187086506f6001813301a2034c6b181ef242604b47f58003033e3f9c06880d303de09947f2849302661d6c3b187650f9e20bc14181bd09a90b76283851f0cf63bb20dec0d31ee603547ee812d1fd6124c0378133090609ac7f187211fde06f47f48629116906f6156806f1a1206f47d642838006067c0698f7301aa3f740968feb1fce124c03781330d263fbc11a826b871e0eb497283cf129109960698f7301aa3f740688d63025a3fac7f3849300de04cc06180c100861e0403f85ed0eb61d948d787ff105e099434886931fde1c843478fe30c6206ac95f8bfd1fb2191c7f44265825a3fac4058bf90a0e034c7b980d51fba124c037813320ea13547f4859910063d2c04481a725ca081e4d98fe303ef1c847f741ef9ee60a0c6b1419f8006030c657851b0a8e408a001c0c3195e000c0b58fe7062a04d42268bc921c905ae06080c3025a3fac7f6859b1ee620ec70480d91ac600f406f8fdd026605ac7f4819f099607bc7f782ad1d223fac2458fe51fba09e4140827d1f4a3f6403182dc833f05ac7f480c1018604b47f5859b1ee620ec70480d91ac6037c7ee8495033e09e4140827d1f4a3f644518e151fde18c4156869311861ea4416419f8182030c0968feb0b363dcc41d8e0901b2358c099826b10dd05ae0968feb0b363dcc06f8fdd0182030c41d8e0901b2358c24a813307c612040b58a330ed61d9c8c187ff203615cc232416b825a3fac2408133018209e4140827d1f4a3f6470a863108ce0dc440f40039fda05ac7f380031c12067c7b980d90026058c7f4401381b2358c01e8013025a3fac24a81331bc207be06f8fdd01b2358c043806f025a3fac24a8133018602f4657848b03b224ec7f28fd907da292415384750c6207bc3e09195240646bc8fa89ab029206cc77680631e9603fc2ae41ef84fa0a9c0378265208607747d28bbb06e218040d981b71e9603fc776419f8026021c037812d1fd6125409980c3035a067c2ad918523ea209405d9195099e358c240848b01b63fa47f28fdd00ae0c8a0cfc013025a3fac24a813302d2358c06d8fdd054e3f640cf8829104e460c40e876903de3fa41f1848120360f5c232850b1e9615040b98eec83df04b47f581d90e8a3e940f5839883b3122c2f083ed1fc9067e099812d1fd632bc26784d509021a440cf8fe882d304b47f58495026602ec414848d099d02ee03c81bb026604b47f580bd195e460c8d791150f6e054c0538e7901ee3eac28386fb0a322fe46e28fe507b6018446a82ee802701bc0968feb092a04cc7f780131fba037c06d8f731ac602ec7f483e30902133c2018829104e076440e85a481773fbc0098fdd01b6358c06f8f7300de04cc0968feb017607bc8658829104a46bc41e911502d21edc0a9850703ed07be0098fdd01be3dcc0d680db1ac604b47f584950266030c33483491fca076441f857d0a8229220ecc133230646bc4f38d27222a141c776815303ed02ee6b18f73035a021c0968feb092a04cc2ad91850eb6460c88a81531cf2081c0308f688027021c037812d1fd6125409980c3195e0ab43498867217a20a441388251ee646bc3b48847005e143406c8149036e3f8c7a58d6302c63bb401e8fe901fe0764245923b21463f941a98b3503de2eea001c16b1fce01bc7f68133025a3fac06a80d31fba3dcc0018fe9011a004c7f782ad0d2642f2009cfe901a2358c0968feb1fda04cc05d80131fc902ee24a80431cf5004e7f4808d01a63dcc0d680d51fba03446b1806f025a3fac09980c30182004c7ec82a70ea242f42f686910d1e02ec00d401380ba3fa40698f7301aa3f740688d63025a3fac009814905160b762f3852a8293358c2758fa48027)) (q (ReplayFast.packedGroup 6 0x358c04fc0f7004e425a009c1bb00f2054c3db8e7901ee379c0094047804e049a009c079037607bc21a8fe702a639e43db80f7028e141c0138f211fca234402187f716dd0036043826f073209e47f7809b0572462a003c0f71e423f9401e807911a2115c29190e11fd6383c8518fe904563d2c0ba85b280071d9455d4001817a000c36680131ee6000470480d11ac6011c0ba800702a6029c73c830900b21162003c0011c1203446b1806901aa3f740038fed00263dcc0d6812d1fd6166c0068495000604cc909875b0ec21d943d3882f20ee07248658f4b05a61432023c001014a3822000c0071fda004c7b9812d1fd6166c24a8133010e075c2678827104a20ac3b487a7013e3c6c04e8001008e00f42ad8fa51ac609247ee82d10141027e04f8e7900263dcc006817502f2061a04fc12d1fd6001c7f680131ee6166c24a8133008a060c0828fe5013e38ec04e409f801a04b47f580c30902027a009c0030186030441d80df1c123f741a480130ed60304061883b1c1203646b1800d025a3fac1bc8a331fca027e5248fe88027027c73c80c1018620ec70480d91ac6001c7f680030266460c8d79115029e3bb40808147024a141c7f3816b2036004a04fc00d000e3fb45168f4b0366000c04f81ed0182030c41d8e09010e03646b1803d01be3f740968feb000e3fb424a8133157640e43ae82ab055a0a9c3b48fe31fde3f64363826f0c8e09e45198fe8813f0304061883b1c12021c06c8d63007a037c7ee812d1fd6001c7f6849502663e9455d903905021d7415682a70ed23fbc7ec8a33013e07647f4400d800e000c36985410aaa00340ba85750005003600380030266029470480bb1ee603646b1800d02d63f9c06d81251dda058c8af81431e95058e1b887988287037c7ee80d91ac6000c099857506460624441812b829e39e2092c1011bcd036e003816b1fce3fb400181b3036e06e47a58eed1fc60d3c817400d81763dcc06c80a51c12001c7f680db016a00340b18fe70027004c7f440db825a3fac09980071fda12540528e0901763dcc06c8d6301be3f7406d81051fca000c2bd8507024a3bb46b78fe3055608c206dc371107d02ee0528e09025a3fac0038fed092a000c099859b035a036c7f180bb1dda04147f281250af620fc8b48f9905b904960038fed0186141c2858b471fcd04162458e3b1d65036e0038fed035a04b47f5859b037602947048003020a071478d83ad1fba036c6b187b70202051c29181691fcd04160038fed035a04b47f5859b092a1e8407dc83d0af902960968feb000e3fb424a80030266034406a80d31ac63f747b98069014a02ec7f183ad1e3609ac3d040bb82020d3c91d40a5825a3fac0038fed01a63dcc2cd80d11dda1edc33887a5235e07d2003c003026604b47f5812506963dcc0de80071fca071c6b183bb1f2a010c3ad875d0ec24a143b487a7020a3d2c0528eb31fae0714704859901aa35cc7ee8541075a05947f180f1028502960038fe5026604b41a581c70776358c7ca8765105e1d843d38003024a3dcc0de8feb0176382406a8fdd014a35cc2cc886703923fbc1d68234814b02ec704834b1ee604147a581771cf2016400180fb000e3f940e383bb04ca04cc0968d631f2a1d6c3ff80a51fd602f42a081fb1fd20fcc4c9812a820b001c7f28133025a071c1dd8d631f2a1d6c3ff80a500063fac08281710f1e067a05dc0071fca04cc096834b038e0eec6b18f950eb61ffc0528f7300063fac0bc80bb1e963fa408281710a8207ea0e3c0a506963dcc00180d11c12081c0e340a5800e3f941a58f73026604b47f58175014a036c0688fdd1c12122c7598771105e317c7f787211fc60f3c1d68b98814b02947a58175000e3f94001812506963dcc0de8133025a3fac6b183bb1f2a010c219875b0ec23f5c70492850f4e03540e28fdd0b320eb46b98fe30a8235bc0b280f11dd902960ba80071fca000c092834b1ee606f436686d3026604b47f580c1195e07dc6b183bb00d23e5421991af1c12035413280a51fba44ec4cf8fd91fd2124430041f782ea071e0038fe5000604941a58f73037a1b443668133025a3fac65780db01a23f74704804909163acc191876d0ede1dc43d387cf105e317c7f787211fc60eb415581c705b6131459b825d22e5001e001812506963dcc0de8133025a3fac0038d6301b603447ee8e09010e17dc7f3806f09260f6c1418e79008a0c8c04d876704d6211c7f182ad03ed0f6e0018175040f05e42ba8f4a83e70fb47f441bd835606a47f181439ade3bb205dc1830379001e1a58f7307b63bb40d48079077601a4001812d1fd617dc7f38493017603547ee8143235e18047ec81f3040e02340448fe91e960414003420780f20d2c7b985f71fce02ec06a8fdd00d20f6c77681a9025a3fac24983bb028646bc103807906963dcc2fb8fe7017603547ee812d1fd6124c1dd806925ca1d6c0fa43db80060494080814687770d2c09280030da21b346578b370f6d0d2e092891e869309e4140827d1f4a3f640f6826e833f15040cf432380061b3436980c1195e09e413e8322833f07ec7f441258692049428d8fe6824b04947f280d11c1201240968feb0916141c5fc880d103a1da40cf43498a0e04947f2812d1fd6358c28d8fe700863c7a092c12d1fd6049424985f71fcd0c8e89d8fd883eb) (q (ReplayFast.packedGroup 6 0x1c7f2809702ae06841c487b8807b027c0038fe500c205d402f8189039e3d2c0688eed233e3eac2d58feb007a106a068c5ab01e206bc6b18069010e000c7f580d122b602d409d84930922141c7f380f7a1c23fa2068cfeb1ac61d9c87a82a0816b06bc001915b250a211c8a79095054a0e5419983a91fc5027e0038fe5009f000403340499fde0ab47ee400780be00040038eed1fee01241ff81750b32000c0008d6308663fac2d58f73035219c42bc87a5235e445446884a709be22c40278fdc800f0ffc02f81750b32000c0008caf01ee47fc7f6809f1ac610cc7f585ab1ee606b40e287a5235e44544688007094e0e240f340a5800644543ae87610ed21e9c87a8d4505dd028600089b305563fbc25f8fe2813b000424284cd17823fa2031c7610006016e9078fa4809f09e413e82811fb2016c7d24013804e08bc0a5400380263dcc0018feb001b16ac10484da8013321c26d4003801a000c0098f7308d2000400680131ee602740e98063016a1cfc1d58caf00060f2c0048fe704f2013c14a82931fba44ac0a44063801a000c0098f7308d232bc00080131ee6000c006809d0e7e0eac0048fe7092601bc14a804f1f4a0a341498062813b003400980559ee600040ea400d80123f9c249806f000612e40098f73000205d40ca818b1cf23d2c075800d1ac623940a7803f1dda01540ed809d01023f941ee80a11fda02947f180d1086e141c0a583450a710346044880d2306452c8c2933302ca0a947f78549107612c47f440a5807e06641cf808f02960d1c11740a18a3e0b9c71a409d80263dcc00081db036606c47f68fe3074638d2040c3ab1ac602246578081200e0f147f192a91fb9020602e800123e23e941ae8ff3051a018e7ee90c31fb1015600180131ee600340c58f4b033200247f3849300de000465785a30b5a3fb438b81b300aa3f9402e91f11fe645740a48fdd051a46bc3008fd880ab000c0098f7303163d2c0ca8e79001a358c2d18fed0366166401f80090972239407580891fce0f742498081207237847308765054a11f442e882f10763fa426a84b10cd23fba006c3170005002600183170006004c7b980090f8a39e2004cd6300123f940a78eed0a4604940a38035195e052c11f8457089616f400d40098006004c7b98caf0f8a39e40a78eed0a4604940a5823f21ca39d2001c0031fca015400680631dda01ac70480131ee6000465780671ac6053c73c888d1fc602740e987bb1baa05d40cb85a30b5a3d2c38b8fed01e2002204ec00100263dcc0018fe500aa00340318eed00ce358c0a78e79111a02740b08046813b01540098f73079a00347768caf0002000c7f2806300ce358c0a78e79111a3f8c0da806b1c1207540ba818921563d2c078809d1fda002624a800911b23fa47ec864105760a1c139409d810e00042fb8fe7092623647ec82bb0a5a08947f78fe90572462c87a40639dda00046578fc5004e1bd44d180671e4204ac6b1400d80063f94657800d0a76051c01a802102961c1c4d185df083d00362918e0900263dcc031919f1cf2011434f8f4b02fa015491d802d0142008428384b900023f9c037800d1fd23b3404288e4801b004c7b9919f1cf2011434f8f4b02fa48ec0738033000202747f181b111b23f6415d800c813b48ec01682bf10ae094c37987310161018e70480031fca015404e80a502ea39e40228507010e12e40008caf00ce358c03485230a32147c7f388e51fda10d47668fe9012a0fb4068812d1fc617040dc82b100c6211c44e90d6825b199c2ef841881a305d47048e79008a1bec0098f73000232bc15d88f3240a12c4068901704a503467f181b90019029673c83110666004c7b98001195e074c1d583bd1fc61fcc0b6830f1e9605f471f8fd9057609dc78986590c2d00f66b1803d00c2141c25c83ef07e20fb41f5898b1fd23f9c472928921f102760018fe5004e03dc790405580063f940098f73224a000c7f2825b0bce018c6b180551c12004c7b98001247e3f9c249809d090207cc20e409d807a02043ae8769013a37840ba859903a9015625c800100ce2394595825a80073824000848b0006114422b8fe71ac6094404282571f4a00947ee82810e8a05543b78fef0f9e0ab497940039c12122c0248055014a000c06880951fd20f7c20a8027005a007c48d8129022a39e2068cd63091601240098f73014205046f0875d0ed215a4759400380aa358c70488090005029602a8d631fba38241b8848b0ed6207c414886f0e8a317c13c827d1f4a3fbc7ec81eb11460b1c1388fe90c624c3a02ace09014a009402a80d11f49036e0a38eec81a3122c12b8fdd0e8a1dac3b89183105e317c7f781551fce124c5fc84cf0a0e166429b40a1892e12547f78acb1fd9004e0508eed029a39e40098d6300a6029600080848143004c6b180a1014a3fac05ec00100ce3f948518507114a094412b8fe7062e3e947ee8e090502150a052c0a10122004c6b1800104a237e418b82571f4a39e47048fdd010e060c3d892831fc61d9c45286b7021a3f9c7f684351fde01bc0d684ba8143004c6b180010142029205dc001014b0294053c021010902968ff8fed1cf200040338fe5009a3d2c0bb8caf228e0c5c7d28e090b663fa412b8fdd0f624a0c7f187672476051c6f383551fce10d41bf806f0a1a0ab47f740a18026) (ReplayFast.packedGroup 6 0x5c7f280071cf202dc04a85070a36147c7f38eed092611445b780e7a1d63e6204ac163012e3fac0178f730b3a000c04b8feb092601bc05b802f1ee602540038e790002033c15280e71e96153c3e680352219039e04481a702ee45c205bc02f1ee6025c7f580071cf2000c7f681ad0b361e7404ec7a1013a058c3d0809d016e000c00b8fe50f4a46bc7cb8d6323063fb40178f73000e2fe40688501017702ec77640b7802e3f942288162812f00bc7b980171fca001c73c8003000232bc25280f107e61eac7c7927d1c9218746fb8f550466009c0c98932805f04ec7f580b702c6000c00b8fe5012e358c7cb91af00d202dc0178e090002039c77681472146052c0108f4b011205140d981b11fda3f8c1d38224828b124c04a8001230a0a9406784b11fde16bc1568fd923723f72073c493016e036c00180171fca025c6b18f970eb6456c8d78069000204e47f685a3100608947a582a5011206bc8c240db800e39e407380e901b502de00b8fe5000602743ad8f97012e358a04ec507002e3f94405915b17f23f9c28d80571fd9025e02d802f802e3f940178507012e02747f3813b1fd6050c2458bf9092611440ba918310521f0c867409d800200bc2918eed0a363fb42568507000e39e40a2817502fa49ec7a58feb092a052204bc02f0a0e025c04380071cf2000c000809d02fa3d2c05b84ad07e6146c2918a311fda3bb415280e9036e203c25181551fdd02de6b18507002e3f940038e7900063f9c46885610eb6202c8ad8b6f016e10d478081a2813b358c0038e79002e3f940268003028616ac0a288d1013a10c20a2c97b028500be0038e79005e3d2c0be800d801a050a017c087000e39e400190a31dda03a40a28fed036e00bc58582a521c23f9c21a878682cb095c7ee402fa1463bb40a28fed000e39e407480171fca000c7f5802f02c743847f3402f88a2124c09c850b0f2220545b74017800e39e40018f6d1c12005c8708fe7005e050c0c1817d1ee63d2c8928d6311ca15843ad90a31dda14040a28fec805f3db4704801721c200ba0a6d26100fd027e6b185b71f4a000c00086910d5e1a847ee8fef055a483c3b187cf2312027c16c41439fd6001c73c80450006058c6b181431fd241f487a414382c6358c0a68feb000e39e40228003002e4384472814282c7013c0a6cfeb000e39e402280031fca3acc3b591830f060534281811a829b001c73c80e901d63bb47a588a521460c547f34143891a10c2096c6230a69015e0038e790006141c291928b1dd9005e0a180171fd600be25280f10f963dca00bc01700ae358a00bc14d1fce124c0038e79008a0fb428380031bde01fc8aa875b101610dc00b81631dda147c7f6802f1e9606cc0be89fb1106150413c8d551a8610641a1821a805f141c1f68fe7029a000c0038e79008a01fc249875b101610dc00b81631dda147c7f6851900de021c04a80010d3e04b425880cf17020a940178fe2825b3f9c00180071cf2011403f875b00de021c7f7812d1fc60ae4017412d995e04b20b1c0031bde43a446081391e961f347f6405787da015a0a6c3ed0972015c4724143a3f63fb40a184ad1f1e438400090bb0a8205347f592730c3a10620a6c507000e39e40018001092a148c776821d0b3605247b98e090316221a0a4c087000e39e4001800101d206dc40782a51461050e6e990e0827712943e541338002392475a8fc881ef001c73c8f990f121da424384c081e33f9c2528001195e03c46b1900109be13747f680f71c1201448ae80cb079503c60788fe7000e39e40018079024a1d6c3b087a7026605d40c18e091ffa2cfc2a788d11fda14042f48eec8267129400084dd0257000c2cc859f038a06b47f64125800e01f473c40f19fce06ec0038e7900063d2c0758177034e03c46b1803f02561e943d191af229601fc0b2812511a104ae0038e791e96069c0bb84a50006000490b81c481e33d2c25280070002400426e8fed01e23824028919b22a104962a090ae81ef166407b85ab1ee503de043849f00de001c73c8003000206b40c19171054a2f02078c0071cf20114043849f00de166400180eb036605f42d58f731a8a15e48b887a304f20a948a5816522f2150412f83f71cde3f62068c5070a16428c77640a5800212ac44c409f9c1209e41ae405780ae106a02cc05907d639d4308844680c7120420d805d1c1101667f285991fd601646b1853b0c4e11fa02dc3171c11016600180f7007b3e5c9108516800f011c02f8599000600040ba80071c1206540c78f731e96069c01e8fe500b23fac0e287a5235e3e5c7fb8d6280b300f47f280071c1206547b9818f1e96069c0cd805f02ea16640018001195e37e46b18043038a1e948d7807f11a2321c8ba403d800e38240ca8f73031e3d2c0d3805902ea017c000803d01e2018c2cc8003038a1e943d391af00b63a0465792b105160a5c7ee8fd9086a33d201ec0071c1206547b9818f1e96069c0ba805f0b32000c0e287a5235e00f40278d6311ca484a01ec001007a018e0338d62807b001c70481951ee6063c7a581a700be16640018175038a1e9c5958062800f017c0ba8599000e3f9404f8d63007a3dcc0688feb014a1ef447240a58006445405287611fda1e9c69240d181a23d2c0c880071fca017c657845b0bc61062078c4a7247e18a426f40d1807a)))) (q (q (ReplayFast.packedGroup 6 0x3fac0268fe5009e005c7f483eb00c5013e01c80e71c12013c0348050809f00bc01c8feb0b36005c7f4849b035a02340038e790006013c0c29170809f01347f2804f1dda01e4049808f1fde0ab40418fdc812700e40738e091fce024c18b88e48127005c7f483e3235e460c01c8feb000e39e40018dc50126025e76a8d62811f0fac2918d6080f300e40738e09009a3f9402e808f005e3fac2cd81ad0ae2005c7f480071cf2000c00087a5105207140e490d102ea05dc16980a91e963f74142828f01fe25940558de90aa5013e01c802f1fd6166c0d680071cf2000c0278fdd01063fbc03c91690f4a1e7203cc0071cf203a40268fe5005e000c03c40838072039c704804d1fca017415980f0809f001c73c80e9009a3f9401780391fd6166c00b8fe9093606b4046800305be3fbc02784d3105245a403ccf990272141c71e8fe6809f001c73c80e9009a3f9401780391fd6166c0d6800305a6072412387a51fce45a409c404d8072039c704802f1fd6166c00b8fe9000600f40284039809e3f9401781ad002e3fa40038e79000600e40268e09090a130404e876b0ed215cc8b480971f323f9c77684a700ae21aa026c04f00f23f9c026831711a101e60418079002e3fa4017849b035a02340008caf0142148c02b8eed21d201ac3bc404d80f2001c73c804f1fca013401781ad002e3fa40018531230646bc05d4039810600e403c80171fd2013c7f283df000e39e4026802f093606b400180ad1c1202cc7f38531012e460c8d7881d08ca102c05dc07f2036024c6b140b3802e3fa424d80071cf2000c0008caf0142141c2918eed043a166472440ad87be12142608e3908c902867078025006a129c05288a90141029607a80ac8143116c38b84e10e6a14d204bc079002e3fa4017849b035a023403791f4810700e400b8fe9009e3f941ef802f000e39e47a5854914961e7c41183d7090a102c704866f00a30c5c6b14039800e39e40278fe5009a00bc00b8fe9000600e47a580eb02ee1524041811a8073000c0038e79002e3fa401781ad009e3f940288599013a382401c8eed062e025a04ec4850a39025e2cc8079000e39e40278fe5009a005c7f4802f093606b42b8808d0006358c0349171230a05d48d7896500fe12f42a988d109f6383a01cc0510b3201e40038e79009e3f9402680171fd200bc24d81ad011a000c00080e917b600e440781751c12141c2858fe71966383a028c4db00a201e40038e79009e3f9402680171fd200bc24d81ad011a000c9058d6280a3013c7f280171fd2000c0288e09090a282a028ccaf00a2227c64340838bba292a03cc0791ac6020c000850701263f9c70782a5094e025a049c02f000e034428580ba80f301e4027800101262344253804909bd024e02780830a0e0a947f2802f0002024c7f384a71c1e025e01880ce8127000c0038e79009a01fc3ad82a5002e3fa424d80010f0214042f68eed01263f7404b84ab0d4a16ec00d40979fde19a402484828107001c73c804f1fca013400b8fe90006020c77680971ac602747f388d1029902761528001094e148c70780312011025e0418eed02ca024e00082ab054e0ab47f18fd91fde024c08640838166005c7f4804f1fca0f7c0038e79009a00bc0d6808d000603a47cc8cb90106358c07b8e09013a025c7ee409d80a209247d281e101e1025e15582a7055a3f8c7ec80a51fdd020e87487610249012635786a10091013e8588d6301063d2c04880071cf200fc02780171fd200bc24d81ad011a000c000807d24161d8415287a7019e04ac2558fef09b60ab43578fdc8107358c0038e79002e3fa43bf802e809f001c73c817503062cfc7044039890a020a017cfed005e00e402780e700b62392027c0b71fd900e67f680011ffe000c0038e791fda013c6b1803f00fe1d6c8d7809d005e3f9c0738e0900ba00e477681a9014100e67f6809d01ce382402e808f012e37cc0178fe7002e3fa424c83e30006001c73c804f1ac600fc03f875b101610e437291af00de02340008caf0142069c0de81ab1e963f8c07f9027097e0d4c7f792150bde00e40ee874101da03bc41884ee8143023c00b8fe9093201bc0468001108e0a9405080cf1fba12dc7f785af01e346e47ec404f809e0272073c0071cf2060c0a140b780023ffa04ec001013a12a407384dc813b005c7f4802f1fce12641f18fe501ce027441380b7087201bc0468feb08fa41d407891f5034e06a40df40f18d2217b40038e79009a005c7f482a50cd23fbc25b868f0c62006c2e8880681cf3f9400b8fe9005e3f9c24c80071cf2000c2cc859f1fd611f401e84cf1ac6209c3b484c100b502de00b8fe9005e3f9c1f18499101a460c414809d0b32167c7f5847d099d02760038e79009a005c7f48001013a3ad47f5409d900a11f41654097805e3f9c00b8fe9000e39e4283851f2036039c77640958a8219946d08fee805f0004017851b00b24094313851b0a6900be259859f09c218948124017802e02548fd8fec802f005c704802f1ee6001c73c818301e2050a04ac02f1ee606b400b8e09000e39e40c18143094a000c00090e10a0e148c77692170781005e0178f73002e3f940038e790006000404b8feb012a123c2578fed013a06b42cd81c502ea05dc1e591511e96358c0108f9702e21d6c2a080fa812b025c7f5802f1ee6) (q (ReplayFast.packedGroup 6 0x12e4e98261126500fe00484090b0e345400cc62f001f00242c387310c52003c06f803f111a1ca41608ecb1ad2006201fc38101c9003e00485870e62003c2a986cb087500ce0c58cfa801f161c0078d151bd5003e3148e4309620f9400787f10d1e18f400c80d3004e002436c87310e2e245c1c640199c86161c5188b811e4a4202007c58711be0e1a004ce430b0e1cc40198009039e2c340e8815b019e0ec439486890d96217c84040098b0e002468a83d4801300247ad80330b0e1cc40078de500b607a2007c587001200640ad80c100663d6c26c868f0c7a1f7400780dd121a052c0938deb0dae269c1d98404803300247ad80330b0e390c5af86cb21020064344805a803300cc72180ce80133d6c2c38731001200641d887290582038c01f4009870a00cc2c3890d1c861cc41d28bc7001e012c0048d1500e100260258e43074a0e1401987310b0e2f1c007890d0e3a0024038cf5b0b0e266429d8deb040629e2004c3851eb601c40198bd701ae06840258551001e161c6008e95121a1b5c00486d500460c4a025cf5b00e200cc5eb80e31b9612f41b9853a806701c42c3890d0e62033406180331eb6129410684ab0096056a019c7310302030c06680710b0e24340e7815b094a12c40588729004e1b2c36084f3200e09341dc83bd0066008486683d1004200cc2f2821e80e3161c486873100e201e403f8553010206046be8dea8103161c398807100f201fc2a98e43070602046ef86c10e4e003470187ef161a191c1788f5b01ae401203cc05d0b0e023c2a98e43153601c403c83a507061cc44868083178e26740078c011d2a02443888214812317645e8408f9c86161c54d8079074a243404182e11b9613d49284083846e3b7a040c58700e201fc42f855280ff13f40b640718b0e1cc4840855706521b1427d84b100e211d203cc7310032083417040718706377a031c1f900f501763758d9c80b70cc40ac40599c5638bc2fa8e0a80af3fec84585f5210501567bd8e1303063a12028cec10eb1013e0e880710c22033a026c1a1076e035c052404b93fa0a6c01fc6cb064100f618b8488807348ec08084f8806f29644f1402f8dbe34742fd402d806e009410f4017860a2042009c7f1001b161c70182cd076100261c281290349000e2d48596800300346b18009005e3dcc00b8fe9011a001c73c80030002004c7f2802d0a0e00e47f6849b007a115c7f58523094e16ac77684e101d2013201ec0391fda00b40038e79001a358c01f8009000614bc02b4039805a146c004402d80723fac004802d089a00bc7b980010b5604b42704039802e3fa40098fe507be00346b1800308ae11f40e18f42805b004c7f2800d1ac6002400b8fe90006129c2598feb1fda115c7cb803d1be61d6c2b985088027001c73c800d1ac600fc0048003002617dc7f6922500ad004e0098009074239d2009c013001201641239016802700340048001094e027c26f400d801a00bc7b98017000e39e40019125062e382460780270286278408b8a0a801b00240178f730b5608248594009995e00bc7b9800d000216ac7268008801b004c7f380171fd2001c73c8003005a406c40a8765012e00340ba814300b500b6006802f1ee605d40a18e090332062c4729161219900360098fe7005e3dcc00b8fe9000e39e40018039001a433c6b188e5007e0532006c0391fd600340038e790b3200b41e58e09028605f405e8f4a805b00e47f580171fd23f9c24c8d6311ca00b201cc02f1ee616ac0178054805b00bc7b980171fd2001c73c8003007e00f403f8fe50eca20bc267848112c63822009c0390a0e00bc7b9800d000e00040a3802d0206040400981088073141c0178f73001a005c7f480071cf2000c0ba80391ac600fc06d90a302963d2c02585a30b563fb447281b30a9240a2025c02f1ee6000417381da8073141c0068001014e051a006cfe7005e3dcc0008eed009200e42858fed080205d418b802f1ee6003470440399fce005c7f4803900961e2440e8c3f0092013c2a28f4a809f005c7f4881d187e150400080a72219012e00b8fe91fce3bb401c83e3093201240038e7901d201bc0178f73011a000c0008caf027a04e4460924b06663fb47a58fe304a23e94025804f08ce207c3a381dd03c23f6419a901d11320b1427183bd076a0efc2c9871f02de01dc14685a0809f000404884bf005e3dcc00b8caf0c62231c19a901d077e1c7c08f40499fce005c7f480071cf2000c6b1803f0092053402480071cf200e477680e9002e3fa47f383e3093200bc7b9808d0006239415e8fef016e3fb40db81390f121e4440e881508ce10fc335880e8093358c01c8eed002e3fa47f38499005e3dcc283850b1fda013c472842f218e1e543488541057a012461f8fef26022082027c02f1ee6168c0038e79007e005c7f48fe707c6126400180b71fd601fc3ad876510161ffc4179117187e119c04a84d080733bb401c8feb1fce001c73c80e9002e3fa424c802f1ee6023400180010b56136c75a81331fda01360db8049101d00262d580088073005c7f4802f1ee6120423e8e091fca01744b188e102ea3d2c0d784b9000e39e400b8fe91fce1264037802f1ee6023400191251ac6239401f807f010202d43ad402f8006000401781ad00723fac073859b1c1201347f2888702ea07143d280930072) (ReplayFast.packedGroup 6 0x23ba01cc027160d001617c80390122017c0ff862d09ae1364002813f11320dba002c05f0c52024417c84d709b2014c12887cb010a008c03d8ff7015e0f3c271804b000a1622029c2f900721954312805f0d42135c029809104b61f2c2cf8edd079e205c32686330d9e15542f4802880a7078c84d864d0b9a1dd43e583ce8073024431686290036014c01c8055041216ac025841912850246316809080ab0244093403980a6189431482f90e7a28bc76e8fc7079e254c72e803906a20d3c1a9825b072200b428c817e807300e40a540538c4a18a431682f90e7a094418b8985012e28bc76e837d079e0e141c7912700f6024c0298055116602547798157158a0f2495a40538c6e37e402991630e3a1aca04bc251062e261406c8085004609d403391a30c5a18a400d82f9012201ec0498095156a2b5457883c9081a3a6a04ac903000a04445824093955228fc6d58a6481233cf429f408f811e2c72030c09100c22c3a048cd170ad62712030c40d04da378c757400d804e0032001c0610de62d7c00186891a71023e2b68a44810f095437440839ca23062040c6450d1d01fe16084c680f3360c9824071804e2c92030c0c3018e1a1c001405b8716377a02cc05f0012280202bc59900bd0126499840d081e08cc53a8111161d011e030822b024610842ef8ea8808b0e2c10c40418012443201fce43124900ce020920a8033099c23c40138d920c9a007c3690231003694e83e88013004c00785870e6200346f280091e6e0ba2009c00f001a161c3988de5089e1bc40048e9500261b4c2a990811e560d3c4e18d0d0a75004e00c800d1dc6004c4ba868d0b0e1cc46f286110de2390c2738713178d006600780328027004c00780270b0e1cc40068de5133214ec53c84bc8027009c0068ee3024d003e313800d9c86161c0078f5b007e003437588df00261a7435284d916fd004e0068709001a003c2c388df1eb6390c0238121001212e400985330032033c06e862b0832006c36b86eb166e0d843988e5d004e01145e38ddf11d211ac01b8933038227041198d5e808b003c006858700123d6c0098e430a66011c00c88df019e0374315841901ae1b5c3758b370e6210ec116804506b6235c11d8064808b004c0078f5b1c86011c2c3800d11be269c06780dd001214cc00c803f00ea015c315801b06c210643758731087611ac06b846f008a0ad40c18087056e08b419986d7166e3974013803702ae1f241c785991df60d34959825b00923ac40fc82a911a606b48d49171201a10ac4fa4057801a161c0078f5b008e004c72188df019e035c0ce80dd00321b5c29986eb166e1c242024019801e3d6c02386c90c860062006c3870a76003c7ad8e430dea00346008dc10b0e1cc402380130fba160c5e3871306a900fe2c387310012003c7ad804706c601c42c387310e52002470186cb2102004c0078079021e0b241528f2f211e407480b90270aa6424c3648d15004e3d6c2cc854100b6069438a838b0c9a3bdc290910514f203f401680570b12169c02c806b08f600fc81d405b9c061b2c84086c11eb6011c0c9805a80f3003c2c387310e523cbc0048e030d96420480e85530d923d6c087816d006a01e42c386cb0aa63d6c0238731122237dc19b40798e2a193453c40718c523f3a023c587094a12ac28940138026011a00cc00d0d1e380a009c00f1eb6161c39880130d961b042a99081094a0644488801900b6003c7ad85870d96154c2528e430e621c743bd925705e9016e004836303cd00667ad84a50012161c1b2863d06c6137a009c00f1eb6161c0068e030956004c2a9908103220dec051863d0f2e263436c862e8027003c7ad8e03095600342c3873102ea37e48d880091c861b1436984f507ea004c0c8818f0e2e0dec03a843b014630cc31886570c7e401400d853b004e14a486e803b06d60adc23783010b02026c3b391bd20863bba009c6d309ea1cc436283f50d9e003c7ad8e03095600342c3872702ea46c400485990aae006405183e50c7a1e5c1c4838b0336005400992c3186618c46fc8b370252437429d803b0586006c1b58223056a0adc23783010b024a0c2bc876706ee46f48218d708033002420381e8802700340078f5b0b0e2f042ab400f9c86161c398800f003207340c490810aae1b2c00680b100250066023800f9c86003c37a801900b6004c102405b801e006479784b1006712f429d4019801e1bd40068dc11e5e161c0048e430dae14cc00c86430d0e19dc009885710763bec0ad86d507ca18f427e898d0e123bc411d832d05320e3200cc533001e1bd40068dc11e5e161c31686b10d1e3a5425885570aa606340c586d300321fd41b583571de100664c685871e5e1bd4006868f0962154c36985330d623a543848ef103e208ec14c862b0cc1003e00485870e62003c375843a801f002400c84071dee003c2c38599004e148402d8071202e380c03c86cb0d82154c840909325860ea406682c903a600cc1ba8175031a00042368c870bea35948308e2120aa0db4082407180e2016a03cc02700123bdc2c390171c061b2c36085532102424c813901d258622341d480cd06ea074c01980cb07361fec57340718012102202dc0090032101c72185870e620ec439486cb0d021a0c2a990810fe2217a01fc1b7093e142c4d48e0c803300fc2c389a70031))) (q (ReplayFast.packedGroup 6 0xc3758627001a168c3168373002618ac36b87330016198400c90071b79006637580c1019a39345e240139c3617c40f280c50d1d003668a89a707720af4486888d076a189c001862d024212d40028627000618b409080c3018e1bac31589a7121a22341da8733010a0c5c0118021004a3ae41fd8396800b1bac315801b0dae1ccc01386e923c2438c69983d08007001431380050d0a2c8c02780550006072c54240038d0a2c8c001853c800b00141b98019039e0ee4399800d0d6a05ec39286c100260f0c6e3862e8027195417e8012803300141b98055003200245344019800a0dcc00c400d80aa00141b981cb03a22a12002c00d007e009c02a806d000a18ba01fc00d0e6618b400d803f09b614dc1258419008e1ba406c811d0005011e01380790a361124486929c807f1bac0e881e306be168c0058e7f16bd006602a8a8480271ccc009400d8c56098c31485bf0cae1b6402a873300da006406081d105ee03640e580d301c2082c29e88f10de60034157804705861ba404c8a73007e413a023c6d9004e179c023825b243e059a00cc62b04c64a64399800300ce14f400481cf04263fe4048881b2136179c1f6825b077a0062048cff90cae1ccc05c820f09c6100439440678b7e019c05b4063920602445038e1680ab018c02f80110db2015454783850bca1e5a05bc65707c102d639384b70e49004e39287291b3e0bfc00940b3870a25048a0406380aa018c0af8b5280c7018c1d1836702c2017a031c0630de202cc1d1890d0be2181c4d6851f03f902ce02a80b480c702cc01386fd0c5e001401b80590e0a222c3e98063239d02d60af85848167093c03d403f8de61b640138289096211d449d85e10cae1a1408382110ab23f4201cc0371482044c587402f83be0272015ca6700be00ac5d880b3016a2ecc38288910eaa00e40178bad129a1cc46df803f07b102d60178627175900e60178bad0c4e02d45d58ac91766256c01c40b5805e18845d6402f805e02d45d9402f805e18ac5d540b5805e2eac2c5870511161f4c0138b07239e2df2017c0b3066600ac5d885b5004e2c1c05a8bb30e0a34644ad88910eaa02dc017869705ae0aa48a940b7804e2c1c05a8bb30e0a222436f85b50cc62df4400805f0012405c27440b5804e2c1c059802b1762253405a86630cca2ebc5be830510222b2402f836b1a2a009c2c690a50b3e2f74093864908bd02d60158bb10b6a02d45cd40b380be02dc5d680bb175616d40598bb317362d145ce826d1092009c2998009160e2e946808ba6817702cc3158bb281672e6c05b8bad168a1b9c380888b10962e7413680b3175502de3138ef7176502d645e8b9c816700440fc802705f62c1a015cb9b0c5a2ecc3148bab0c4a2eb4167802a81631b0c36c928c8097012c8b84033809600ca057c04b073902b602589b28157012c90540a980963e7a053c04b136d0296025874c8147012c4d540a18096233204fc04b0ef902760259128812716342e1408f881a0caa03cc72d0dd61b5c03c83608117167c02f40618e121ba202dc6a11a29007699284ff04ed003e316800e802f01d45a6400f927200740078241002e01842068be6802f009c02f85331832005c120884910a621543ec808b184a17e402d408b963e42945438b91044e475a030cdfb00b7189c611401d801e005c049839300be15ac120840f0e5a1b5c02d8a0d1a7614cc08a892f063e2fd200bc017003a009c589401d8482005c207801d00c2214442988350fb2276c08a831b0a090186120840f1bf6189c575401d8482103c7b74017804e2c7c04d8ad8801f003c00e8d4f004e018458f8ad90c4e308c00b8b9080c3022c12086d7081e018435d86bd0ba6214441a850500be023c182830c811f009c49180bf15ed022e2e880270666022c0308303060e2bfa045c02701162c7a030c241004e023c030805f0c4e14cc5978d171659018612080610639023e1208565143e14cc313809e80c309042b2820115d2189c2998aeb1a2e2b8a00ec00f0482009c59989b1184e2ee4576840f0bb6214c3ec856d153e0074685400f80c22ee44d8800f16da0904613840f0ba2288c2b6808f00bd01860308d4f0ba22dac04e808b81162e4204ec2410aca2dac04e8a1f13de14cc3138303013f286c68b8a20813b159404e8b6906e6301c6da409d8482103c2e8856d011e0dcc13484db08324162047c533029610647228137152a0dcc60340618482009c4918b09001e0dcc31382eb15ee017c5978dcb0a660184047409b85aa0c642c787f9075d025e314801a812b030406189588127009c69f40919206160413f8fb2811b1814317407d82a6060c0d6807d0eba1d843b487a70539022e5e78c2102be30a439c8373060a189c611881115b23f1c5f38419081a132402f85ab20b1014e66680dd265d012e02587051116009c3f38053127e1ab448e40538fce15ac48c86ad1279012e0258053011623d42af88ee8117158c2b7896e8097012c2b480090f5e012e0298009009623e202ac00900bd014e029898300a615ac4cd405380be01540294089801211da029c0270be6014c044808b121624fc3f282010c56264202ad0a51af601544ae8995132225a46d3840d10990156046808b0ad625544bc863912f9014e029856b1189014e08a80530ad624f2029cf150d59012e2b488eb0ad6) (q (ReplayFast.packedGroup 6 0x166402e806b0946126c6718cdd1f1e19d44e1406b80aa324c2cc805d00d61a84671406b808e320c0a881ad004632f41568033049e328a02ec055192606b40118cbd00d2336c350849f19c60ab404f8845192606b436b853b0a0e15fa02bc013003600b400c86d900ae322c023807080af015464d81510352008c66286a119e60ab4009923519c2010c22980ab19ce127467680358c4a3e3a010c021003600b400c86d9002600d426b84191992114c66585230c4a113201ac0130db21b5c29a85231996114c9294021805a006c92d80430032334401186d7190232ec0db86a119a60ab425180ab2546008200dcc5b006a00b402e8c470dae14d402b8c550a16006c62840578dae1b6420c8c5301fa004c25c842500ad017601a802d09721b6436b8131084a004c20c8c5301fa015e382922908b900d662d802d0dae314429d85070a4614fc00dcc55093e01bc0118c4f00321b642d584191892314c0d683dd0d4231740569183087e090c00d402d805a013c01a8c470a46315462c8019246a314c2288096805b013c01a801900461c2c38886b30db2015c016809708ae106402e402d8a46339404b8cf1093e333c0118cc30db2114c66f90ef2502470c91d8cb519b20ccc05091b305ae00b202ec523007d015e64481310026091c22b8c82806b00d4027c6d70a7500fe66d8cdf08aa314a01ac0190c4a04bc34881311f1e00fc0278035036e33c462d857719d9013e00c86910046330c6278577198100d638880230032189409781311f1e1c2c359803f02aa009401a8507002601ac348804f18b2316c62b847d00ae0aa402e8c4c80af125402b80a4809f1b6c22b8cf119d6126c0278cb5014e053c0948c78807f008c00c870b0e221acc097813102aa009401a82470a0e337c6298cbd19c212540db803f014e32c41218cc8807f1b6c0a7812918e5006600c8012805b093c65340198db200fc911803f249e00b401f8c5908a2315436c86d70c5e181462e84970bda01d400c8c4d0046096c62580470152311c0db81a918b631242d190da807f01d400c802d0db21b5c36d803f196a48d466f845319ca18bc2f68ccf049e011c6538c8924ce18648a68c6b0eb6483c0a7815100da31e201fc0190db2115c01f8419196100fe22a8457007e093c6648b2b199500fe03a82a908ae00b436c86d70c5e01dc01f8ca307d648ac12385f7008e10846318cab195231f46388497036e1aa203bc5ed0552115422b86d724ce44b491a89b50c0a14ec0238ce30a36320c24b80a319c101d600c802d00461b6436b8cc3189e32b403a875b229a004c22b8455197a32fc59582470c5e327c93790a680eb008c0a09235197901b609381951931013e1218cce8033006436c86d70c5d006602e802d0c16090c00c403fa522329a00cc019002500b603a85710d821c2c391806d002600fc01186d90dae18bc0168607009e32fc22984191979013e36b853f001217b402a80130db2013c2b886c10e161c8c255800b246e008c3898711054601dc1408c6518c231a415481df035a127c04e40778dae2bba03ac06d0116004c36c86c10e161c8c016807199ce114c20c8ce080db015462480670b3e316c02e81ad0db21b5c31785ed007e312c0118c4f189a18640548c43093649f462b40678dae14fa02ec24318a1015636b92a280a31b5c29f853b0b3e04c2027cca508a6106465140478dae4c8201fc24f007e16dc664403f807e1b5c023853b0d821c2c28d8722808f1b6436186c10dae2fb201fc02d18a2332c2298012805b1b6436b808c8047008c36c841904aa3324009802d1162095422b8cce805b0954665825500261154667802d0d5e01d494a402d8d8a38b2011c25504ae3142010cc8118a20544648401b989a31542fa8c5c8033333c22a8cca80272a4c00586be8023009c00d8533000a0024007873100ba004c00c8b1d0c4e1114038842f0042429420c8089002100860138afd0012290c0b7815d1eb10066313873100ba14cc222800900360014007841900320c2c11e8be50b6a13b421786e518620c1492a8da50a1d006682a8239085e020a009c3ab0c5a006c2998731000a017431384450026006401082010832032482a40218c4e009c1d58b29155a01c416a85b51c0a40b42e982570442038c1ff80868027009c0098b1d085e01c200cc73100ba14cc313844500361b5c00480271f7a094401684411a664374278846b1b0e1ba43d691770b3e11bc15a807d20c5004e148809b15b9004658c8b0f011e118a006c1271f760124738400b80be002c01080130e62003476586fd004e0e2c7358009012a159c317400d80320034382888b0fa60084398800900aa01740088d4f127207e449691cf1585006638280210e62002402a805d004e388c00c855f05c62c2200cc05d004e3ca4015400d8e0a222c0138009003234fc69e800d08510086009800b0e0a222c0108ec100ba4a9c3148009004e0e2c14f895880430024010896b1d82212c02e92a70c52004c004802714061fc40678051004634fc69d8d3d001a398a011c1ff05e603543898944804318a40048019804e34fc5a983191c8d004e0048a8e801b34dc5a9400b80aa3bda002c05f00122d4a001c6eb001a189c812862d0b46136c1b986d700061ccc009800b07060bac6ab83a50e4214dc1978515107601dc12880048017) (ReplayFast.packedGroup 6 0x2f80010012002a000c53308860004002804f00250006001858d023a000403f92ea800318b4315800f000e094438483170886000c2d18005002614cc00080090dd6009c0318029018200442088015001a24cc024833b0452080475284c90071005618b898f033900464cc90d5005d003e299804a800f1c2422180050026002400780270c56001c20881271b9600aa003c3170886000c2d1858d000a000400486eb004e042c4e0819d1e4e00441e99077022a011c6078aaa8007001c0028737000616c2003c7370dd610ec1b58d150a6604d400280130c56001c122801e800f001c36885330dd60d6c3f58fab21de0052003c5330dd60ec439b800500020024013800706d618b4315822d21de41cc02185b1069a44943fa825a800f009c3758533000a3454003836b002b001400985330dd60ec468a813500c2047418b80010e6e009c1d188df0822094412b801500c627045e18d7d0c56303c00883d3022a2aaa00ac7df067e00ca003c013133200b46b08f21212e0182002c0130a66000400486eb004e167c1d88d15002a00146fc8127133205d470790d5006600641998017005a006c7908dad02520d041a6803b08de0adc77788d3000d005e3138005004e26642cf8d150956002429990d5002e006400e84210dd60ec400080331c1e049c0ba8df9002a004c09086310c76173401282e503360dac2378301056e0ce4777401d8da216f42df81208033005c002859f1a2a1bac39b8027024e12ac2cf83b10b56006407c801d0e2a013200ec03f2586137a00cc027024e00246d680b30875005e2cf805a800b18b4002859f1a2a12ac00b80010b56002400c801d16c606740b9836b1cba3ce2002c0170b3e345425586eb07620e3c2d58009004e008401b80590c5a00740d2819d02ae010483b91a9008e0804002910300450066375859f1a2a12ac00b80190b562f34316801c8047187c09088bf05850086375859f1a2a12ac00b8001076200542d58009004218a400e8b6309be067419e817309ee093c72e40218012003c2af859f1a2a1bac255801700321c24008401991b62d7c06b8f26802f167c68a84ab0dd616ac42d8b630b3e1bac68a80010762005c00ac4ab01c62f5c00a40178b3e1bac2d5885b1a2a009c00087090a6604d4221862b11be004c15b846b1382005c00c801d00c90066192846f04fa45bc777401780e611bc13e82811dde14ac1804001800209440008217004e000400b85ab0e6e008c0188127001214cc2cf80211a2a12ac00984190e121a8426f80e31d1600440b784c308e211bc15a846b1b0a01f400c403187163c8a010c1351a29005e299804b0026005c00fc41900c1005e10b800180020bb4000801f0dd61cdc063858d016a005c01085b1049a0e2c6b4401f802614cc01a801f00620474223841b00c2167c26f86a51a2900d603f80ce8057157c008402191be1cdc43180cf1a2a12ac25a825708320184009400180121bac02882990a66008401488df005639fc000402b84f6014414c802100a500a600480928043009c00480510052036400780210e2a00f452640218c560364004802707fa008438483930023004401540298a6618ac025841900a214cc316801305320024375859900c2167c2d583b1067a01143138027024e130c68a80c3018209e4375812101020d7c01a83a906d611bc15a8029044615342bc4053819e22646ee40518c5a14cc315801d00260c5c20c804f80c2012e3138360803b167c06b835909bd0006000801c808f0004272404380020f1a01fc0011d5900d60008b3680670004897402f800244ea016c0011d510096000845a8047000414a4021800243c200dc0010da9003e005800f001618ac5a9400b8016300a00cd05b1b1a114c831400180360064010825104b2013c1228cd30002148c01285f519950086017802d0036008c38587110042022c35940218036006436086d7004100be01686d70a3614ea016c019005e00b40278053026100b62f6801904a2006c0118259048a00b2017c01b0032008c36c870b0dae1c44359862f04b2091412885ed0036008c016cca119a632046688cbb00020ab425181b7005d009600c8023062e328465d80010c32319a010c2450161006e00d82590031006e02f80231976006c00c86d90dae18bc12282510bda00046508619062e319a00dc6a100321c2c00d8ccb0c0a05548128025219a16c200dc013199e1b642289252803300b400d86d700323154009923518a611440108c58805b00b400cc01b0dae006428d859f0a69006600d801900461c2c38893310d6500b6009801b005a115c229808b19c900b600986d90832006c36b803f0043167c29f401b8db21064016802100aa015c009801b0032008c36d805d08a6019c26b8035192a323c02386a118f632740db82ad0946093c6468033029e1ddc4cc8c6e806b010c00984530db21b5c1b6806b09ae166402a86910db61a84028803502a6093c03d81750d4e012c0238777133231b2025c713190a03cc66a4035835a1b64009859908a601a401a8ce9055a128c02582331425014635080430026114c035812f02a2014401ac04300da128c24d803519dd01b60d680af00da0ab41218cb680db06b4055406b835a008c65f86a1008e331c63f84a302a202ac011926f048632b202ec6d70a7e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39092 : (runProg 6 (evenMask 217) (s39092,get4 s39092 0) p39092).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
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
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h8 h28 h30 h46 h64 h76 h79 h84 h93 h100 h102 h106 h108 h116 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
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
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s39092 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3623,Z7615,(R u1 Z3 1)⟩,⟨Z882,(R (R Z4828 u76 76) u106 106),Z882,Z882⟩,⟨Z1713,(R Z5729 u102 102),Z1713,Z1713⟩,⟨(R u116 Z2643 116),Z6940,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3839,Z7798,(R (R Z164 u8 8) u20 20)⟩,⟨Z1088,(R Z5008 u102 102),Z1088,Z1088⟩,⟨Z1928,(R Z6194 u28 28),Z1928,Z1928⟩,⟨(R u127 Z2859 127),Z7102,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u65 Z427 65),Z4116,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1235,(R Z5335 u93 93),Z1235,Z1235⟩,⟨(R u46 Z2141 46),Z6720,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7241,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u46 Z661 46),(R Z4542 u102 102),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u126 Z1539 126),(R (R (R Z5522 u93 93) u100 100) u106 106),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2427 u63 63),Z6834,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3413,Z7438,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3668,Z7668,(R u65 Z21 65)⟩,⟨Z917,(R Z4878 u76 76),Z917,Z917⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5762 u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z6994 u28 28),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R Z271 u8 8),Z3915,(R Z271 u8 8),(R Z271 u8 8)⟩,⟨Z1127,Z5034,Z1127,Z1127⟩,⟨(R u7 Z1996 7),(R Z6362 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u116 Z2910 116),(R Z7132 u28 28),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z483,Z4278,Z483,Z483⟩,⟨Z1317,(R Z5375 u106 106),Z1317,Z1317⟩,⟨(R u108 Z2223 108),Z6741,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3257 127),Z7271,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z702 u110 110),Z4596,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1584,(R Z5600 u102 102),Z1584,Z1584⟩,⟨(R u108 Z2486 108),Z6864,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3469,Z7476,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3754,Z7709,(R u1 Z38 1)⟩,⟨(R u84 Z1004 84),(R Z4941 u102 102),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1802,Z5850,Z1802,Z1802⟩,⟨Z2755,(R Z7043 u28 28),Z2755,Z2755⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4002 u76 76) u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1165 71),(R (R Z5225 u93 93) u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2035,Z6510,Z2035,Z2035⟩,⟨(R u121 Z2949 121),Z7176,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z519,(R (R Z4384 u93 93) u106 106),Z519,Z519⟩,⟨Z1368,(R Z5425 u93 93),Z1368,Z1368⟩,⟨Z2295,Z6764,Z2295,Z2295⟩,⟨Z3317,Z7308,Z3317,Z3317⟩⟩,⟨⟨Z774,(R Z4734 u76 76),Z774,Z774⟩,⟨Z1643,(R (R Z5656 u100 100) u102 102),Z1643,Z1643⟩,⟨(R u121 Z2541 121),Z6892,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3521,(R Z7526 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3803,(R Z7749 u28 28),(R u65 Z70 65)⟩,⟨Z1032,(R Z4971 u93 93),Z1032,Z1032⟩,⟨Z1871,Z6042,Z1871,Z1871⟩,⟨(R Z2821 u102 102),(R Z7072 u28 28),(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨(R u71 Z369 71),Z4056,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1210,(R Z5275 u106 106),Z1210,Z1210⟩,⟨(R Z2081 u100 100),Z6618,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z3021 57),Z7203,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z615,(R Z4477 u100 100),Z615,Z615⟩,⟨Z1421,(R Z5468 u106 106),Z1421,Z1421⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6800,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3355,Z7364,Z3355,Z3355⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4788 u76 76) u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1668 1),(R Z5696 u100 100),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2596,Z6912,Z2596,Z2596⟩,⟨Z3578,Z7582,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3641,Z7637,(R u1 Z7 1)⟩,⟨(R Z888 u20 20),(R (R Z4843 u76 76) u100 100),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1720,(R Z5734 u102 102),Z1720,Z1720⟩,⟨(R u116 Z2647 116),(R Z6961 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3858,Z7809,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1107,(R Z5014 u106 106),Z1107,Z1107⟩,⟨(R u46 Z1935 46),Z6214,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u127 Z2866 127),Z7112,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z436,(R Z4214 u106 106),Z436,Z436⟩,⟨(R u121 Z1265 121),Z5344,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2204,Z6725,Z2204,Z2204⟩,⟨(R u116 (R u108 Z3117 108) 116),(R Z7250 u28 28),(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨Z679,(R Z4560 u106 106),Z679,Z679⟩,⟨(R u126 Z1545 126),(R (R Z5534 u93 93) u102 102),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2432,(R Z6842 u28 28),Z2432,Z2432⟩,⟨Z3424,(R Z7447 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3691,(R Z7688 u28 28),(R u65 Z26 65)⟩,⟨(R Z942 u20 20),(R Z4891 u76 76),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1768,(R Z5766 u106 106),Z1768,Z1768⟩,⟨(R u116 (R u84 Z2705 84) 116),Z7003,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨Z294,Z3947,Z294,Z294⟩,⟨(R u7 Z1135 7),Z5052,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2012 71),Z6390,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u116 Z2917 116),Z7140,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R (R Z490 u76 76) u106 106),Z4300,(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨Z1336,(R Z5379 u106 106),Z1336,Z1336⟩,⟨Z2230,Z6747,Z2230,Z2230⟩,⟨(R u127 (R Z3261 u125 125) 127),Z7278,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨(R u7 Z710 7),Z4615,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1600 u79 79) u93 93),(R Z5610 u106 106),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R u108 Z2497 108),Z6871,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3473,Z7495,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3775,Z7718,(R u1 Z42 1)⟩,⟨(R u84 Z1008 84),Z4946,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1814 u100 100),Z5970,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2764,Z7047,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4010 u76 76) u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1172 71),(R Z5237 u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2042,(R Z6538 u28 28),Z2042,Z2042⟩,⟨(R u121 Z2955 121),Z7181,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4423 u100 100),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1374,Z5440,Z1374,Z1374⟩,⟨Z2310,Z6782,Z2310,Z2310⟩,⟨Z3323,Z7320,Z3323,Z3323⟩⟩,⟨⟨(R Z783 u8 8),(R (R Z4741 u76 76) u106 106),(R Z783 u8 8),(R Z783 u8 8)⟩,⟨Z1650,(R (R Z5660 u100 100) u102 102),Z1650,Z1650⟩,⟨(R u121 Z2548 121),Z6896,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3546,Z7539,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3821,(R Z7756 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1049,(R Z4981 u106 106),Z1049,Z1049⟩,⟨Z1897,Z6074,Z1897,Z1897⟩,⟨Z2832,Z7076,Z2832,Z2832⟩⟩,⟨⟨(R u1 Z389 1),(R Z4076 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1217,Z5285,Z1217,Z1217⟩,⟨(R u57 Z2089 57),Z6650,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3034 57),Z7209,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z625,(R (R Z4515 u102 102) u106 106),Z625,Z625⟩,⟨Z1427,Z5481,Z1427,Z1427⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6812,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3373,Z7377,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z830 1),(R Z4796 u76 76),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1680,(R (R Z5710 u102 102) u106 106),Z1680,Z1680⟩,⟨Z2605,Z6920,Z2605,Z2605⟩,⟨Z3593,(R Z7591 u28 28),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3647,(R Z7647 u28 28),(R u1 Z13 1)⟩,⟨Z899,(R (R Z4860 u76 76) u106 106),Z899,Z899⟩,⟨Z1729,(R Z5740 u102 102),Z1729,Z1729⟩,⟨Z2655,Z6971,Z2655,Z2655⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3862,Z7824,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1115,(R Z5018 u106 106),Z1115,Z1115⟩,⟨(R u7 Z1981 7),(R Z6310 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2878,Z7119,Z2878,Z2878⟩⟩,⟨⟨Z452,Z4230,Z452,Z452⟩,⟨(R u121 Z1277 121),(R Z5364 u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2212 u44 44),Z6732,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 Z3204 126),(R Z7256 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z684,(R Z4567 u106 106),Z684,Z684⟩,⟨Z1554,(R (R Z5543 u93 93) u106 106),Z1554,Z1554⟩,⟨(R u127 Z2439 127),Z6849,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3430,Z7461,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3703,(R Z7692 u28 28),(R u65 Z30 65)⟩,⟨(R u84 Z950 84),(R Z4923 u93 93),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1776,(R Z5771 u106 106),Z1776,Z1776⟩,⟨Z2719,Z7016,Z2719,Z2719⟩⟩,⟨⟨(R Z298 u102 102),(R Z3982 u76 76),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u7 Z1143 7),Z5203,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2019 71),Z6418,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2924,Z7149,Z2924,Z2924⟩⟩,⟨⟨Z496,Z4334,Z496,Z496⟩,⟨Z1340,Z5393,Z1340,Z1340⟩,⟨Z2241,Z6751,Z2241,Z2241⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7293,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u7 Z719 7),Z4640,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5614 u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2504 u110 110),Z6884,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3498,Z7506,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3782,(R Z7735 u28 28),(R u65 Z62 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z4956 u106 106),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1819,(R Z5990 u28 28),Z1819,Z1819⟩,⟨(R Z2770 u125 125),Z7057,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4020 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1184,(R Z5260 u102 102),Z1184,Z1184⟩,⟨(R Z2053 u8 8),(R Z6558 u28 28),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R u121 Z2962 121),Z7188,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z551,Z4442,Z551,Z551⟩,⟨Z1384,(R Z5456 u102 102),Z1384,Z1384⟩,⟨Z2339,Z6787,Z2339,Z2339⟩,⟨Z3328,(R Z7333 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z804,(R Z4748 u76 76),Z804,Z804⟩,⟨Z1654,(R (R Z5665 u100 100) u106 106),Z1654,Z1654⟩,⟨Z2560,Z6902,Z2560,Z2560⟩,⟨Z3563,Z7547,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3826,(R Z7767 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1072,(R (R Z4992 u100 100) u106 106),Z1072,Z1072⟩,⟨Z1914,Z6114,Z1914,Z1914⟩,⟨(R Z2850 u63 63),(R Z7085 u28 28),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4084 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1222,Z5301,Z1222,Z1222⟩,⟨(R u57 Z2100 57),Z6678,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7220,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R Z650 u93 93),(R Z4524 u102 102),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u84 Z1435 84),Z5490,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2401,(R Z6819 u28 28),Z2401,Z2401⟩,⟨Z3380,Z7405,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4815 u76 76) u93 93) u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1695 65),(R (R Z5714 u102 102) u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2626,Z6924,Z2626,Z2626⟩,⟨Z3610,Z7598,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3658,Z7659,(R u1 Z17 1)⟩,⟨(R u84 Z904 84),(R (R Z4866 u76 76) u106 106),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),(R Z5753 u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨Z2659,Z6984,Z2659,Z2659⟩⟩,⟨⟨Z267,Z3868,Z267,Z267⟩,⟨Z1123,Z5026,Z1123,Z1123⟩,⟨(R u7 Z1990 7),Z6330,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7128 u28 28),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z461,(R Z4271 u102 102),Z461,Z461⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5369 u102 102),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2219 108),Z6737,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3246 127),Z7265,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z692,(R Z4582 u106 106),Z692,Z692⟩,⟨Z1574,(R (R Z5587 u100 100) u102 102),Z1574,Z1574⟩,⟨Z2454,Z6858,Z2454,Z2454⟩,⟨Z3445,Z7467,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3716,Z7699,(R u65 Z34 65)⟩,⟨(R u84 Z998 84),Z4928,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1788,(R Z5780 u106 106),Z1788,Z1788⟩,⟨(R (R Z2744 u54 54) u61 61),Z7026,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z316 7),(R Z3990 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1149 7),(R Z5212 u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2030,Z6470,Z2030,Z2030⟩,⟨(R u57 Z2945 57),Z7158,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z514,Z4348,Z514,Z514⟩,⟨Z1361,(R Z5418 u93 93),Z1361,Z1361⟩,⟨(R u108 (R (R Z2291 u76 76) u106 106) 108),Z6757,(R u108 (R (R Z2291 u76 76) u106 106) 108),(R u108 (R (R Z2291 u76 76) u106 106) 108)⟩,⟨(R u126 Z3303 126),Z7298,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z725 7),Z4662,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1638,Z5629,Z1638,Z1638⟩,⟨(R u57 Z2518 57),Z6888,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3505,(R Z7522 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3787,(R Z7743 u28 28),(R u65 Z66 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z4963,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R (R Z1839 u44 44) u52 52),Z6010,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u126 Z2807 126),Z7061,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4034 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1205 u8 8) u20 20),(R Z5269 u106 106),(R (R Z1205 u8 8) u20 20),(R (R Z1205 u8 8) u20 20)⟩,⟨Z2076,Z6582,Z2076,Z2076⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7194,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z602,(R (R Z4473 u100 100) u106 106),Z602,Z602⟩,⟨Z1390,(R Z5461 u102 102),Z1390,Z1390⟩,⟨(R (R Z2346 u110 110) u125 125),Z6795,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3339,(R Z7355 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R Z808 u79 79),(R (R Z4774 u76 76) u106 106),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨Z1658,(R (R Z5669 u100 100) u106 106),Z1658,Z1658⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6907 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3570,(R Z7568 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z141,Z3830,Z7782,Z141⟩,⟨Z1076,(R Z5004 u102 102),Z1076,Z1076⟩,⟨(R Z1922 u102 102),Z6150,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2854,(R Z7097 u28 28),Z2854,Z2854⟩⟩,⟨⟨(R u65 Z418 65),Z4095,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1226 84),Z5324,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u121 Z2125 121),Z6715,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3059 121),(R Z7228 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z654,(R Z4531 u102 102),Z654,Z654⟩,⟨Z1464,Z5496,Z1464,Z1464⟩,⟨Z2412,(R Z6829 u28 28),Z2412,Z2412⟩,⟨Z3386,Z7417,Z3386,Z3386⟩⟩,⟨⟨Z864,(R (R Z4820 u76 76) u93 93),Z864,Z864⟩,⟨(R u65 Z1703 65),(R Z5725 u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2634 u52 52),(R Z6936 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3615,Z7607,Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3627,Z7618,(R u1 Z4 1)⟩,⟨Z884,(R (R (R Z4838 u76 76) u100 100) u102 102),Z884,Z884⟩,⟨Z1714,(R Z5730 u102 102),Z1714,Z1714⟩,⟨(R u116 Z2644 116),(R Z6949 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z3840,Z7800,(R (R Z166 u8 8) u20 20)⟩,⟨Z1103,(R Z5009 u102 102),Z1103,Z1103⟩,⟨(R u46 Z1929 46),Z6202,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u127 Z2860 127),Z7107,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u65 Z428 65),Z4192,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1239 57),(R Z5337 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u46 Z2154 46),(R Z6721 u28 28),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7242,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z663,(R Z4547 u102 102),Z663,Z663⟩,⟨(R u126 Z1541 126),(R (R Z5529 u93 93) u100 100),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2428,Z6836,Z2428,Z2428⟩,⟨Z3415,(R Z7444 u28 28),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3670,Z7673,(R u65 Z22 65)⟩,⟨Z932,(R Z4880 u76 76),Z932,Z932⟩,⟨(R (R (R Z1764 u100 100) u102 102) u106 106),(R Z5763 u106 106),(R (R (R Z1764 u100 100) u102 102) u106 106),(R (R (R Z1764 u100 100) u102 102) u106 106)⟩,⟨(R u116 Z2697 116),(R Z6995 u28 28),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z285,(R Z3927 u100 100),Z285,Z285⟩,⟨Z1128,Z5040,Z1128,Z1128⟩,⟨(R u7 Z1997 7),Z6370,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u116 Z2911 116),(R Z7136 u28 28),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R Z487 u76 76),Z4284,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1322,(R Z5376 u106 106),Z1322,Z1322⟩,⟨(R u108 Z2224 108),Z6742,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 (R Z3258 u125 125) 127),Z7272,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨(R Z703 u110 110),Z4602,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u127 Z1586 127),(R Z5601 u102 102),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u108 Z2487 108),Z6866,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3470,Z7478,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3756,Z7712,(R u1 Z39 1)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z4942 u106 106),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1805,Z5954,Z1805,Z1805⟩,⟨Z2757,Z7044,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4006 u76 76) u102 102),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1167 71),(R Z5227 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2036,Z6514,Z2036,Z2036⟩,⟨(R u121 Z2951 121),(R Z7178 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z535,(R Z4386 u93 93),Z535,Z535⟩,⟨Z1370,(R Z5432 u102 102),Z1370,Z1370⟩,⟨(R u46 Z2299 46),Z6772,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3318,Z7309,Z3318,Z3318⟩⟩,⟨⟨(R Z779 u8 8),(R Z4738 u76 76),(R Z779 u8 8),(R Z779 u8 8)⟩,⟨Z1644,(R (R Z5657 u100 100) u102 102),Z1644,Z1644⟩,⟨(R u121 Z2542 121),Z6893,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3522,(R Z7530 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3805,(R Z7751 u28 28),(R u65 Z71 65)⟩,⟨Z1044,(R Z4973 u93 93),Z1044,Z1044⟩,⟨Z1879,Z6046,Z1879,Z1879⟩,⟨Z2825,Z7073,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z370 71),Z4060,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1212,Z5277,Z1212,Z1212⟩,⟨(R (R Z2082 u100 100) u102 102),Z6626,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u57 Z3022 57),Z7204,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z620,(R Z4486 u100 100),Z620,Z620⟩,⟨(R u84 Z1422 84),(R Z5469 u106 106),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z6808 u28 28),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3357,Z7367,Z3357,Z3357⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4789 u76 76) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1672 1),(R Z5705 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2598 116),Z6917,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3579,(R Z7588 u28 28),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3642,(R Z7644 u28 28),(R u1 Z10 1)⟩,⟨(R u84 Z891 84),(R (R (R Z4849 u76 76) u102 102) u106 106),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1723,(R Z5735 u102 102),Z1723,Z1723⟩,⟨(R u116 Z2649 116),Z6963,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3859,Z7816,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1108,(R Z5015 u106 106),Z1108,Z1108⟩,⟨Z1937,Z6222,Z1937,Z1937⟩,⟨(R u127 Z2868 127),Z7113,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z440,(R Z4215 u106 106),Z440,Z440⟩,⟨(R u121 Z1270 121),(R (R Z5352 u100 100) u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2207,Z6726,Z2207,Z2207⟩,⟨(R u126 Z3200 126),(R Z7251 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z680,(R Z4562 u106 106),Z680,Z680⟩,⟨(R u126 Z1546 126),(R (R Z5535 u93 93) u102 102),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u127 Z2433 127),(R Z6843 u28 28),(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3425,(R Z7448 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3692,(R Z7689 u28 28),(R u65 Z27 65)⟩,⟨Z943,(R Z4894 u76 76),Z943,Z943⟩,⟨Z1770,(R Z5768 u106 106),Z1770,Z1770⟩,⟨(R u116 (R u84 Z2707 84) 116),Z7009,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R Z295 u102 102),Z3951,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u7 Z1137 7),(R Z5197 u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2013 71),Z6398,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2920,Z7145,Z2920,Z2920⟩⟩,⟨⟨(R Z491 u106 106),(R Z4316 u93 93),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨Z1337,(R Z5380 u106 106),Z1337,Z1337⟩,⟨Z2233,Z6748,Z2233,Z2233⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7280,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u7 Z713 7),Z4624,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1606,(R Z5611 u106 106),Z1606,Z1606⟩,⟨(R u108 Z2498 108),Z6873,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3488,(R Z7502 u28 28),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3776,Z7720,(R u1 Z43 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z4949,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R Z1815 u100 100),Z5974,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2766 u125 125),Z7048,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4012 u76 76) u106 106),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1174 71),(R (R Z5247 u100 100) u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2044,(R Z6542 u28 28),Z2044,Z2044⟩,⟨(R u121 Z2956 121),Z7182,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R Z4426 u102 102),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨Z1375,(R (R Z5443 u100 100) u102 102),Z1375,Z1375⟩,⟨Z2332,(R Z6783 u28 28),Z2332,Z2332⟩,⟨Z3325,(R Z7322 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z798,(R Z4743 u76 76),Z798,Z798⟩,⟨Z1651,(R (R Z5661 u100 100) u102 102),Z1651,Z1651⟩,⟨(R u121 Z2550 121),Z6898,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3547,Z7540,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3823,(R Z7758 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1053,Z4983,Z1053,Z1053⟩,⟨Z1908,Z6082,Z1908,Z1908⟩,⟨Z2838,Z7077,Z2838,Z2838⟩⟩,⟨⟨(R u1 Z392 1),(R Z4079 u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1219 84),Z5287,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u57 Z2091 57),Z6654,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7212,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z632,(R (R Z4516 u102 102) u106 106),Z632,Z632⟩,⟨(R u84 Z1429 84),Z5484,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6813,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3375,Z7383,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z843 65),(R Z4797 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1689 65),(R (R Z5711 u102 102) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2611,Z6921,Z2611,Z2611⟩,⟨Z3594,(R Z7592 u28 28),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3649,(R Z7649 u28 28),(R u1 Z14 1)⟩,⟨(R u84 Z901 84),(R (R Z4862 u76 76) u106 106),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1731,(R Z5741 u102 102),Z1731,Z1731⟩,⟨Z2656,(R Z6972 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3863,Z7826,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1118,(R Z5019 u106 106),Z1118,Z1118⟩,⟨(R u7 Z1984 7),Z6318,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2888,Z7120,Z2888,Z2888⟩⟩,⟨⟨Z453,Z4248,Z453,Z453⟩,⟨(R Z1282 u93 93),(R Z5365 u102 102),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R Z2213 u44 44),Z6733,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u126 Z3206 126),Z7258,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z686,(R Z4571 u106 106),Z686,Z686⟩,⟨Z1559,(R (R Z5544 u93 93) u106 106),Z1559,Z1559⟩,⟨(R u127 Z2441 127),Z6850,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3437,Z7462,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3712,(R Z7694 u28 28),(R u65 Z31 65)⟩,⟨(R u84 Z952 84),Z4924,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1777,(R Z5772 u106 106),Z1777,Z1777⟩,⟨Z2735,Z7017,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z312 7),(R Z3984 u76 76),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1145 7),Z5205,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2021 71),Z6422,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2928,Z7152,Z2928,Z2928⟩⟩,⟨⟨Z499,Z4340,Z499,Z499⟩,⟨Z1341,Z5394,Z1341,Z1341⟩,⟨(R u108 Z2274 108),Z6753,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7295,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u7 Z720 7),Z4644,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1633,(R Z5615 u106 106),Z1633,Z1633⟩,⟨Z2507,Z6885,Z2507,Z2507⟩,⟨Z3500,(R Z7512 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3783,(R Z7736 u28 28),(R u65 Z63 65)⟩,⟨(R u84 Z1013 84),Z4957,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1822,Z5998,Z1822,Z1822⟩,⟨(R Z2771 u125 125),(R Z7058 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4022 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1191,(R Z5261 u102 102),Z1191,Z1191⟩,⟨(R Z2054 u8 8),(R Z6566 u28 28),(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨(R u121 Z2963 121),Z7189,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z557,(R (R Z4470 u100 100) u102 102),Z557,Z557⟩,⟨Z1386,(R Z5457 u102 102),Z1386,Z1386⟩,⟨(R (R Z2342 u110 110) u125 125),Z6788,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3333,Z7334,Z3333,Z3333⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R Z4749 u76 76),(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨Z1655,(R (R Z5666 u100 100) u106 106),Z1655,Z1655⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6903,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3564,Z7549,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3827,Z7769,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1073 u93 93),(R Z5000 u100 100),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R Z1919 u102 102),Z6138,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2851 u63 63),Z7089,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u1 Z401 1),Z4088,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1223,(R Z5316 u102 102),Z1223,Z1223⟩,⟨Z2105,Z6706,Z2105,Z2105⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7221,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z4527 u102 102),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R u84 Z1438 84),Z5491,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2402,Z6821,Z2402,Z2402⟩,⟨Z3382,(R Z7413 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4816 u76 76) u93 93) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1698 65),(R (R Z5715 u102 102) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2629,Z6925,Z2629,Z2629⟩,⟨Z3611,Z7599,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3661,Z7660,(R u1 Z18 1)⟩,⟨(R u84 Z905 84),(R Z4868 u76 76),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),(R Z5756 u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨Z2665,Z6986,Z2665,Z2665⟩⟩,⟨⟨(R Z268 u8 8),Z3875,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1124,Z5029,Z1124,Z1124⟩,⟨(R u7 Z1992 7),Z6338,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u116 Z2905 116),(R Z7129 u28 28),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z462,(R Z4272 u102 102),Z462,Z462⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5370 u102 102),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2220 108),(R Z6738 u28 28),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u127 Z3254 127),Z7266,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z695,(R Z4583 u106 106),Z695,Z695⟩,⟨(R Z1577 u63 63),(R (R Z5588 u100 100) u106 106),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2463,Z6860,Z2463,Z2463⟩,⟨Z3446,Z7468,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z35,Z3722,Z7705,Z35⟩,⟨(R u116 (R u84 Z1000 84) 116),Z4929,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1789,(R Z5781 u106 106),Z1789,Z1789⟩,⟨Z2746,Z7037,Z2746,Z2746⟩⟩,⟨⟨(R (R u7 Z317 7) u8 8),(R Z3992 u76 76),(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨(R u71 Z1158 71),Z5214,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2031,(R Z6494 u28 28),Z2031,Z2031⟩,⟨(R u57 Z2946 57),Z7160,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z515,Z4356,Z515,Z515⟩,⟨(R Z1363 u28 28),(R (R Z5420 u93 93) u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 (R (R (R Z2292 u76 76) u100 100) u106 106) 108),Z6758,(R u108 (R (R (R Z2292 u76 76) u100 100) u106 106) 108),(R u108 (R (R (R Z2292 u76 76) u100 100) u106 106) 108)⟩,⟨(R u126 Z3304 126),Z7299,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z758,Z4666,Z758,Z758⟩,⟨Z1639,(R (R (R Z5653 u100 100) u102 102) u106 106),Z1639,Z1639⟩,⟨(R u57 Z2521 57),Z6889,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3506,(R Z7523 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3789,(R Z7745 u28 28),(R u65 Z67 65)⟩,⟨(R u84 Z1017 84),(R (R Z4968 u93 93) u102 102),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1842 u44 44) u52 52),Z6018,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u126 Z2809 126),Z7062,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4036 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1206 u8 8),(R Z5270 u106 106),(R Z1206 u8 8),(R Z1206 u8 8)⟩,⟨(R (R Z2077 u100 100) u102 102),Z6602,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7195,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z605,(R (R Z4474 u100 100) u106 106),Z605,Z605⟩,⟨Z1391,(R Z5464 u106 106),Z1391,Z1391⟩,⟨(R Z2347 u125 125),(R Z6796 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3351,(R Z7356 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R (R Z809 u76 76) u79 79),(R Z4776 u76 76),(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨Z1659,(R (R Z5670 u100 100) u106 106),Z1659,Z1659⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6909,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3572,Z7572,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z156,Z3833,Z7784,Z156⟩,⟨Z1077,(R Z5005 u102 102),Z1077,Z1077⟩,⟨Z1923,Z6174,Z1923,Z1923⟩,⟨Z2855,Z7099,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z421 65),Z4100,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1227 84),(R (R Z5329 u93 93) u102 102),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u121 Z2126 121),Z6716,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3060 121),Z7231,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u46 Z656 46),(R Z4535 u102 102),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5510 u93 93) u102 102),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2423,Z6831,Z2423,Z2423⟩,⟨Z3388,(R Z7424 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z869,(R (R Z4822 u76 76) u93 93),Z869,Z869⟩,⟨(R u65 Z1704 65),(R Z5726 u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2635 u52 52),Z6937,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3616,Z7609,Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3633,Z7620,(R u1 Z5 1)⟩,⟨(R Z885 u20 20),(R (R (R Z4839 u76 76) u100 100) u106 106),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1717,(R Z5732 u102 102),Z1717,Z1717⟩,⟨(R u116 Z2645 116),Z6950,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3841,Z7802,(R (R Z189 u76 76) u100 100)⟩,⟨Z1105,(R Z5010 u102 102),Z1105,Z1105⟩,⟨Z1931,Z6206,Z1931,Z1931⟩,⟨(R u127 Z2862 127),(R Z7108 u28 28),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u65 Z430 65),Z4196,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1242 57),(R Z5338 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2160 u44 44) u58 58),Z6723,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z7248 u28 28),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u46 Z665 46),(R Z4548 u102 102),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u126 Z1542 126),(R (R (R Z5532 u93 93) u102 102) u106 106),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2429,(R Z6840 u28 28),Z2429,Z2429⟩,⟨Z3417,(R Z7445 u28 28),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3689,Z7675,(R u65 Z23 65)⟩,⟨(R Z938 u20 20),(R Z4889 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1765,(R Z5764 u106 106),Z1765,Z1765⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z6996 u28 28),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨Z287,(R Z3931 u102 102),Z287,Z287⟩,⟨Z1129,Z5044,Z1129,Z1129⟩,⟨(R u71 Z2007 71),Z6374,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2914,Z7138,Z2914,Z2914⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4286,(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1326,(R Z5377 u106 106),Z1326,Z1326⟩,⟨(R u108 Z2225 108),Z6743,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 (R Z3259 u125 125) 127),Z7273,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨(R Z704 u110 110),Z4610,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u127 Z1588 127),(R Z5608 u106 106),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2488,Z6868,Z2488,Z2488⟩,⟨Z3471,(R Z7491 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3757,Z7713,(R u1 Z40 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z4943,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1808,Z5958,Z1808,Z1808⟩,⟨Z2758,Z7045,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4007 u76 76) u102 102),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1169 71),(R Z5233 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2038,Z6522,Z2038,Z2038⟩,⟨(R u121 Z2952 121),Z7179,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z4396 u93 93),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1372,(R Z5433 u106 106),Z1372,Z1372⟩,⟨(R u46 Z2304 46),Z6773,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3319,(R Z7310 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R Z780 u8 8),(R (R Z4739 u76 76) u100 100),(R Z780 u8 8),(R Z780 u8 8)⟩,⟨Z1646,(R (R Z5658 u100 100) u102 102),Z1646,Z1646⟩,⟨(R u121 Z2544 121),Z6894,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3524,Z7532,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z87,Z3806,(R Z7753 u28 28),Z87⟩,⟨Z1046,(R Z4977 u93 93),Z1046,Z1046⟩,⟨Z1893,Z6050,Z1893,Z1893⟩,⟨Z2826,Z7074,Z2826,Z2826⟩⟩,⟨⟨Z386,Z4064,Z386,Z386⟩,⟨(R u84 Z1213 84),Z5279,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2083,Z6634,Z2083,Z2083⟩,⟨(R u57 Z3032 57),(R Z7205 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z621,(R Z4490 u100 100),Z621,Z621⟩,⟨Z1424,(R Z5470 u106 106),Z1424,Z1424⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6810,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3359,Z7370,Z3359,Z3359⟩⟩,⟨⟨(R u1 Z825 1),(R Z4791 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1674 1),(R (R Z5708 u102 102) u106 106),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 Z2599 116),Z6918,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3589,(R Z7589 u28 28),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3644,(R Z7645 u28 28),(R u1 Z11 1)⟩,⟨(R u84 Z892 84),(R (R Z4851 u76 76) u102 102),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1724,(R Z5736 u102 102),Z1724,Z1724⟩,⟨Z2651,Z6964,Z2651,Z2651⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3860,Z7818,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1112,(R Z5016 u106 106),Z1112,Z1112⟩,⟨(R u46 Z1939 46),Z6294,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u127 Z2869 127),Z7117,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z441,(R Z4216 u106 106),Z441,Z441⟩,⟨(R u121 Z1271 121),(R (R Z5353 u100 100) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2209,Z6728,Z2209,Z2209⟩,⟨(R u126 Z3201 126),(R Z7252 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z681,(R Z4564 u106 106),Z681,Z681⟩,⟨(R Z1547 u93 93),(R (R Z5539 u93 93) u102 102),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u127 Z2435 127),(R Z6845 u28 28),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3427,(R Z7450 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3694,(R Z7690 u28 28),(R u65 Z28 65)⟩,⟨(R u84 Z945 84),Z4921,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1771,(R Z5769 u106 106),Z1771,Z1771⟩,⟨(R u116 (R u84 Z2710 84) 116),Z7010,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R Z296 u102 102),(R Z3974 u76 76),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u7 Z1139 7),(R Z5198 u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2016 71),Z6406,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u116 Z2921 116),Z7146,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R (R Z492 u76 76) u106 106),(R Z4328 u102 102),(R (R Z492 u76 76) u106 106),(R (R Z492 u76 76) u106 106)⟩,⟨Z1338,Z5382,Z1338,Z1338⟩,⟨Z2234,Z6749,Z2234,Z2234⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7282,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u7 Z714 7),Z4628,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1614,(R Z5612 u106 106),Z1614,Z1614⟩,⟨(R u108 Z2499 108),Z6875,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3489,Z7503,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3778,Z7722,(R u1 Z44 1)⟩,⟨(R u84 Z1010 84),Z4950,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1816 u100 100),Z5978,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R Z2767 u125 125),Z7054,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4014 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1175 71),(R (R Z5248 u100 100) u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2047,(R Z6546 u28 28),Z2047,Z2047⟩,⟨(R u121 Z2957 121),Z7183,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z547,(R Z4432 u106 106),Z547,Z547⟩,⟨Z1378,(R (R Z5444 u100 100) u106 106),Z1378,Z1378⟩,⟨Z2334,Z6785,Z2334,Z2334⟩,⟨Z3326,Z7326,Z3326,Z3326⟩⟩,⟨⟨Z799,(R Z4745 u76 76),Z799,Z799⟩,⟨Z1652,(R (R Z5663 u100 100) u106 106),Z1652,Z1652⟩,⟨(R u121 Z2551 121),Z6900,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3548,Z7541,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3824,(R Z7760 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1056,Z4985,Z1056,Z1056⟩,⟨Z1909,Z6102,Z1909,Z1909⟩,⟨Z2848,Z7083,Z2848,Z2848⟩⟩,⟨⟨(R u1 Z395 1),(R Z4080 u102 102),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u84 Z1220 84),Z5289,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u57 Z2095 57),Z6662,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3047 121),(R Z7217 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R Z4520 u102 102),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨(R u84 Z1431 84),Z5485,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6815,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3376,Z7385,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4803 u76 76) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1692 65),(R (R Z5712 u102 102) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,(R Z6922 u28 28),Z2613,Z2613⟩,⟨Z3608,(R Z7594 u28 28),Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3651,(R Z7651 u28 28),(R u1 Z15 1)⟩,⟨(R u84 Z902 84),(R (R Z4863 u76 76) u106 106),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1734,(R Z5745 u102 102),Z1734,Z1734⟩,⟨Z2657,Z6976,Z2657,Z2657⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3864,Z7834,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1119,Z5021,Z1119,Z1119⟩,⟨(R u7 Z1986 7),Z6322,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7121,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z456,Z4256,Z456,Z456⟩,⟨Z1288,(R Z5366 u102 102),Z1288,Z1288⟩,⟨(R u108 Z2216 108),Z6734,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R u126 Z3208 126),Z7259,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z689,(R Z4575 u106 106),Z689,Z689⟩,⟨Z1564,(R (R Z5548 u93 93) u106 106),Z1564,Z1564⟩,⟨(R u127 Z2444 127),Z6856,(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3441,Z7463,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3713,(R Z7696 u28 28),(R u65 Z32 65)⟩,⟨Z969,(R Z4926 u102 102),Z969,Z969⟩,⟨Z1779,(R Z5776 u106 106),Z1779,Z1779⟩,⟨(R (R Z2740 u54 54) u61 61),Z7022,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z314 7),(R Z3986 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1146 7),Z5206,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2022 71),Z6430,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2939 57),Z7153,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z500,Z4342,Z500,Z500⟩,⟨Z1355,Z5408,Z1355,Z1355⟩,⟨(R u108 (R (R Z2289 u100 100) u106 106) 108),(R Z6754 u28 28),(R u108 (R (R Z2289 u100 100) u106 106) 108),(R u108 (R (R Z2289 u100 100) u106 106) 108)⟩,⟨(R u126 Z3301 126),Z7296,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u7 Z722 7),Z4650,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1635,Z5617,Z1635,Z1635⟩,⟨(R u57 Z2509 57),Z6886,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3501,Z7513,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3784,(R Z7741 u28 28),(R u65 Z64 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z4958,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1825,Z6002,Z1825,Z1825⟩,⟨(R u126 Z2800 126),Z7059,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4028 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1197,(R Z5266 u102 102),Z1197,Z1197⟩,⟨(R Z2055 u8 8),Z6574,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7191,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z4471 u100 100) u102 102),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1388,(R Z5459 u102 102),Z1388,Z1388⟩,⟨(R (R Z2344 u110 110) u125 125),Z6790,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3335,Z7337,Z3335,Z3335⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R Z4768 u76 76),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨Z1656,(R (R Z5667 u100 100) u106 106),Z1656,Z1656⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6905,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3566,Z7552,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3828,Z7770,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1074 u93 93),(R (R Z5002 u102 102) u106 106),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R Z1920 u102 102),Z6142,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2852,Z7090,Z2852,Z2852⟩⟩,⟨⟨(R u1 Z402 1),Z4091,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1224,(R Z5317 u106 106),Z1224,Z1224⟩,⟨(R u121 Z2121 121),Z6713,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7224,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z652,(R Z4528 u102 102),Z652,Z652⟩,⟨(R Z1443 u76 76),Z5494,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2403,Z6822,Z2403,Z2403⟩,⟨Z3384,Z7415,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4817 u76 76) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1700 65),(R Z5717 u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2632,Z6926,Z2632,Z2632⟩,⟨Z3613,Z7605,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3663,Z7661,(R u65 Z19 65)⟩,⟨Z910,(R Z4870 u76 76),Z910,Z910⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5758 u106 106),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u116 Z2693 116),(R Z6992 u28 28),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R Z269 u8 8),Z3881,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1125,Z5030,Z1125,Z1125⟩,⟨(R u7 Z1993 7),Z6346,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2907,(R Z7130 u28 28),Z2907,Z2907⟩⟩,⟨⟨Z465,(R Z4275 u106 106),Z465,Z465⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5373 u106 106),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 Z2221 108),Z6739,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u127 Z3255 127),Z7267,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z700 u110 110),(R Z4584 u106 106),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1578 u63 63),(R (R Z5598 u102 102) u106 106),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u46 Z2469 46),Z6862,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3447,Z7469,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3750,Z7706,(R u1 Z36 1)⟩,⟨(R u84 Z1001 84),Z4931,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1790,Z5802,Z1790,Z1790⟩,⟨Z2748,Z7038,Z2748,Z2748⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z3996 u76 76) u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1161 71),Z5216,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2032,Z6502,Z2032,Z2032⟩,⟨(R u57 Z2947 57),Z7162,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z517,(R (R Z4379 u93 93) u102 102),Z517,Z517⟩,⟨(R Z1364 u28 28),(R (R Z5421 u93 93) u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z6759,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨(R u126 Z3305 126),Z7300,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z768,Z4686,Z768,Z768⟩,⟨Z1640,(R (R Z5654 u100 100) u102 102),Z1640,Z1640⟩,⟨(R u121 Z2535 121),Z6890,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3517,(R Z7524 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3792,(R Z7747 u28 28),(R u65 Z68 65)⟩,⟨Z1023,(R (R Z4969 u93 93) u106 106),Z1023,Z1023⟩,⟨(R (R Z1843 u44 44) u52 52),Z6026,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u126 Z2813 126),Z7068,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4038 u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1207 u8 8) u20 20),(R Z5272 u106 106),(R (R Z1207 u8 8) u20 20),(R (R Z1207 u8 8) u20 20)⟩,⟨(R (R Z2078 u100 100) u102 102),Z6606,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z3018,Z7196,Z3018,Z3018⟩⟩,⟨⟨Z609,(R (R Z4475 u100 100) u106 106),Z609,Z609⟩,⟨Z1392,(R Z5465 u106 106),Z1392,Z1392⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6798,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3352,(R Z7357 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z811,(R Z4778 u76 76),Z811,Z811⟩,⟨(R u1 Z1663 1),(R Z5685 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2587 116),Z6910,(R u116 Z2587 116),(R u116 Z2587 116)⟩,⟨Z3574,(R Z7578 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3835,Z7786,(R (R Z162 u8 8) u20 20)⟩,⟨Z1079,(R Z5006 u102 102),Z1079,Z1079⟩,⟨Z1925,Z6178,Z1925,Z1925⟩,⟨(R u127 Z2856 127),Z7100,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u65 Z422 65),Z4108,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1228,(R (R Z5330 u93 93) u106 106),Z1228,Z1228⟩,⟨(R u121 Z2128 121),Z6717,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3071,Z7232,Z3071,Z3071⟩⟩,⟨⟨Z657,(R Z4539 u102 102),Z657,Z657⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5511 u93 93) u106 106),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2425 u63 63),Z6832,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3390,Z7428,Z3390,Z3390⟩⟩,⟨⟨Z873,(R (R Z4826 u76 76) u100 100),Z873,Z873⟩,⟨Z1706,(R Z5727 u102 102),Z1706,Z1706⟩,⟨(R u116 Z2640 116),Z6938,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3619,Z7612,Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3635,(R Z7633 u28 28),(R u1 Z6 1)⟩,⟨(R Z887 u20 20),(R (R Z4842 u76 76) u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1718,(R Z5733 u102 102),Z1718,Z1718⟩,⟨(R u116 Z2646 116),Z6953,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3854,Z7803,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1106,(R Z5013 u106 106),Z1106,Z1106⟩,⟨(R u46 Z1933 46),Z6210,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u127 Z2865 127),Z7109,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4210 u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1248 57),(R Z5342 u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2189,Z6724,Z2189,Z2189⟩,⟨(R u116 (R u108 Z3105 108) 116),(R Z7249 u28 28),(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨(R u46 Z667 46),(R Z4556 u106 106),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u126 Z1544 126),(R (R Z5533 u93 93) u102 102),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u127 Z2430 127),(R Z6841 u28 28),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3422,(R Z7446 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3690,Z7677,(R u65 Z25 65)⟩,⟨(R Z940 u20 20),(R Z4890 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1766,(R Z5765 u106 106),Z1766,Z1766⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z7000 u28 28),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨Z290,Z3939,Z290,Z290⟩,⟨(R u7 Z1132 7),Z5048,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2010 71),Z6382,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u116 Z2916 116),Z7139,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R (R Z489 u76 76) u106 106),Z4292,(R (R Z489 u76 76) u106 106),(R (R Z489 u76 76) u106 106)⟩,⟨Z1328,(R Z5378 u106 106),Z1328,Z1328⟩,⟨Z2226,Z6745,Z2226,Z2226⟩,⟨(R u127 (R Z3260 u125 125) 127),Z7275,(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨(R u7 Z707 7),Z4614,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u127 Z1597 127),(R Z5609 u106 106),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2489,Z6869,Z2489,Z2489⟩,⟨Z3472,Z7494,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3763,Z7715,(R u1 Z41 1)⟩,⟨(R u84 Z1007 84),Z4944,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1813 u100 100),Z5962,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2761,Z7046,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4008 u76 76) u102 102),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1171 71),(R Z5236 u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2041,Z6530,Z2041,Z2041⟩,⟨(R u121 Z2953 121),Z7180,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z4416 u93 93),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨Z1373,Z5435,Z1373,Z1373⟩,⟨Z2308,Z6780,Z2308,Z2308⟩,⟨Z3321,Z7314,Z3321,Z3321⟩⟩,⟨⟨(R Z782 u8 8),(R (R Z4740 u76 76) u102 102),(R Z782 u8 8),(R Z782 u8 8)⟩,⟨Z1649,(R (R Z5659 u100 100) u102 102),Z1649,Z1649⟩,⟨(R u121 Z2547 121),Z6895,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3545,Z7533,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z88,Z3818,(R Z7754 u28 28),Z88⟩,⟨Z1047,(R Z4980 u102 102),Z1047,Z1047⟩,⟨Z1894,(R Z6062 u28 28),Z1894,Z1894⟩,⟨Z2831,Z7075,Z2831,Z2831⟩⟩,⟨⟨Z387,(R Z4068 u93 93),Z387,Z387⟩,⟨(R u84 Z1215 84),Z5283,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u57 Z2086 57),Z6642,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3033 57),Z7208,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z623,(R (R Z4514 u102 102) u106 106),Z623,Z623⟩,⟨(R u84 Z1425 84),Z5475,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6811,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3372,Z7372,Z3372,Z3372⟩⟩,⟨⟨(R u1 Z827 1),(R Z4793 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u1 Z1675 1),(R (R Z5709 u102 102) u106 106),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u116 Z2602 116),Z6919,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3591,(R Z7590 u28 28),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3645,(R Z7646 u28 28),(R u1 Z12 1)⟩,⟨(R u84 Z894 84),(R (R Z4857 u76 76) u102 102),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1726,(R Z5738 u102 102),Z1726,Z1726⟩,⟨Z2652,Z6965,Z2652,Z2652⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3861,Z7820,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1114,(R Z5017 u106 106),Z1114,Z1114⟩,⟨Z1977,Z6306,Z1977,Z1977⟩,⟨Z2874,(R Z7118 u28 28),Z2874,Z2874⟩⟩,⟨⟨Z446,Z4218,Z446,Z446⟩,⟨(R u121 Z1276 121),(R (R Z5363 u102 102) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2210 u44 44),Z6731,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u126 Z3203 126),(R Z7254 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z683,(R Z4566 u106 106),Z683,Z683⟩,⟨Z1553,(R (R Z5542 u93 93) u106 106),Z1553,Z1553⟩,⟨Z2438,(R Z6847 u28 28),Z2438,Z2438⟩,⟨Z3428,Z7455,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3696,(R Z7691 u28 28),(R u65 Z29 65)⟩,⟨(R u84 Z948 84),Z4922,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1773,(R Z5770 u106 106),Z1773,Z1773⟩,⟨(R u116 (R Z2713 u100 100) 116),Z7015,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨(R Z297 u102 102),(R Z3976 u76 76),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u7 Z1141 7),Z5200,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2018 71),(R Z6410 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u116 Z2923 116),Z7147,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z493,(R Z4332 u106 106),Z493,Z493⟩,⟨Z1339,Z5392,Z1339,Z1339⟩,⟨Z2235,Z6750,Z2235,Z2235⟩,⟨(R u127 (R u126 Z3292 126) 127),Z7284,(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨(R u7 Z716 7),Z4636,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5613 u106 106),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2500,Z6882,Z2500,Z2500⟩,⟨Z3491,Z7504,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3780,(R Z7734 u28 28),(R u1 Z45 1)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z4955 u102 102),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1817,Z5986,Z1817,Z1817⟩,⟨(R Z2769 u125 125),Z7056,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4018 u76 76),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1182,(R (R Z5258 u102 102) u106 106),Z1182,Z1182⟩,⟨(R Z2052 u8 8),(R Z6550 u28 28),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u121 Z2961 121),Z7185,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z548,Z4434,Z548,Z548⟩,⟨Z1379,(R (R Z5454 u102 102) u106 106),Z1379,Z1379⟩,⟨Z2336,Z6786,Z2336,Z2336⟩,⟨Z3327,Z7332,Z3327,Z3327⟩⟩,⟨⟨Z800,(R Z4746 u76 76),Z800,Z800⟩,⟨Z1653,(R (R Z5664 u100 100) u106 106),Z1653,Z1653⟩,⟨Z2556,Z6901,Z2556,Z2556⟩,⟨Z3550,Z7546,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3825,(R Z7762 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1070 u93 93),(R (R Z4991 u100 100) u102 102),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1911,Z6110,Z1911,Z1911⟩,⟨(R Z2849 u63 63),Z7084,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4083 u106 106),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u84 Z1221 84),Z5290,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u57 Z2099 57),Z6670,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3048 121),Z7219,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R Z4523 u102 102),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨Z1433,Z5486,Z1433,Z1433⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6818,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3378,Z7404,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z847 65),(R Z4805 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1694 65),(R (R Z5713 u102 102) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2625,Z6923,Z2625,Z2625⟩,⟨Z3609,(R Z7596 u28 28),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3656,Z7654,(R u1 Z16 1)⟩,⟨(R u84 Z903 84),(R (R Z4865 u76 76) u106 106),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1735,(R Z5750 u102 102),Z1735,Z1735⟩,⟨Z2658,(R Z6982 u28 28),Z2658,Z2658⟩⟩,⟨⟨Z247,Z3866,Z247,Z247⟩,⟨Z1121,Z5024,Z1121,Z1121⟩,⟨(R u7 Z1987 7),Z6326,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7122,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z459,(R Z4260 u93 93),Z459,Z459⟩,⟨Z1296,(R Z5368 u102 102),Z1296,Z1296⟩,⟨(R u108 Z2217 108),Z6735,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),Z7262,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨Z690,(R Z4576 u106 106),Z690,Z690⟩,⟨Z1565,(R Z5553 u93 93),Z1565,Z1565⟩,⟨(R Z2449 u79 79),Z6857,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3443,Z7465,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3715,Z7698,(R u65 Z33 65)⟩,⟨(R u84 Z997 84),(R Z4927 u106 106),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1787,(R Z5777 u106 106),Z1787,Z1787⟩,⟨(R (R Z2741 u54 54) u61 61),Z7024,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z315 7),(R Z3988 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1148 7),(R Z5211 u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2023 71),Z6446,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2941 57),Z7155,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z503,Z4344,Z503,Z503⟩,⟨Z1358,Z5413,Z1358,Z1358⟩,⟨(R u108 (R (R (R Z2290 u76 76) u100 100) u106 106) 108),Z6756,(R u108 (R (R (R Z2290 u76 76) u100 100) u106 106) 108),(R u108 (R (R (R Z2290 u76 76) u100 100) u106 106) 108)⟩,⟨(R u126 Z3302 126),(R Z7297 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z723 7),Z4654,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1637,Z5622,Z1637,Z1637⟩,⟨(R u57 Z2512 57),Z6887,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3503,Z7516,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3786,(R Z7742 u28 28),(R u65 Z65 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z4961,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1831,Z6006,Z1831,Z1831⟩,⟨(R u126 Z2803 126),Z7060,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4030 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1203 u8 8) u20 20),(R Z5268 u106 106),(R (R Z1203 u8 8) u20 20),(R (R Z1203 u8 8) u20 20)⟩,⟨Z2064,Z6578,Z2064,Z2064⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7192 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z599,(R (R Z4472 u100 100) u102 102),Z599,Z599⟩,⟨Z1389,(R Z5460 u102 102),Z1389,Z1389⟩,⟨(R (R Z2345 u110 110) u125 125),Z6794,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3337,Z7347,Z3337,Z3337⟩⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R (R Z4773 u76 76) u102 102),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨Z1657,(R (R Z5668 u100 100) u106 106),Z1657,Z1657⟩,⟨(R (R Z2584 u52 52) u58 58),Z6906,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3568,Z7558,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3829,Z7776,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1075 u93 93),(R Z5003 u102 102),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R Z1921 u102 102),Z6146,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u127 Z2853 127),Z7095,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u65 Z415 65),Z4092,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1225 84),Z5319,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2123 121),Z6714,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3058 121),Z7227,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z653,(R Z4530 u102 102),Z653,Z653⟩,⟨Z1461,Z5495,Z1461,Z1461⟩,⟨Z2408,Z6823,Z2408,Z2408⟩,⟨Z3385,Z7416,Z3385,Z3385⟩⟩,⟨⟨Z859,(R (R Z4818 u76 76) u93 93),Z859,Z859⟩,⟨(R u65 Z1701 65),(R Z5718 u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2633,Z6934,Z2633,Z2633⟩,⟨Z3614,Z7606,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3665,Z7667,(R u65 Z20 65)⟩,⟨Z915,(R Z4876 u76 76),Z915,Z915⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5761 u106 106),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u116 Z2694 116),(R Z6993 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R Z270 u8 8),(R Z3895 u76 76),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1126,Z5033,Z1126,Z1126⟩,⟨(R u7 Z1995 7),Z6358,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2908,(R Z7131 u28 28),Z2908,Z2908⟩⟩,⟨⟨Z472,(R Z4276 u106 106),Z472,Z472⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5374 u106 106),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2222 108),Z6740,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u127 Z3256 127),Z7269,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z701 u110 110),Z4592,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R Z1579 u63 63),(R Z5599 u102 102),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u108 Z2485 108),Z6863,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3449,Z7474,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3753,Z7707,(R u1 Z37 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z4935,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1791,Z5833,Z1791,Z1791⟩,⟨Z2749,Z7041,Z2749,Z2749⟩⟩,⟨⟨(R u71 Z319 71),(R Z3998 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1163 71),(R (R Z5224 u93 93) u102 102),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2033,Z6506,Z2033,Z2033⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7173,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z518,(R (R Z4383 u93 93) u106 106),Z518,Z518⟩,⟨(R Z1365 u28 28),(R Z5423 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 (R (R (R Z2294 u76 76) u100 100) u106 106) 108),Z6761,(R u108 (R (R (R Z2294 u76 76) u100 100) u106 106) 108),(R u108 (R (R (R Z2294 u76 76) u100 100) u106 106) 108)⟩,⟨(R u126 Z3306 126),Z7301,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z770,Z4716,Z770,Z770⟩,⟨Z1642,(R (R Z5655 u100 100) u102 102),Z1642,Z1642⟩,⟨(R u121 Z2538 121),(R Z6891 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3519,(R Z7525 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3801,(R Z7748 u28 28),(R u65 Z69 65)⟩,⟨Z1025,(R Z4970 u93 93),Z1025,Z1025⟩,⟨(R (R Z1844 u44 44) u52 52),Z6030,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u126 Z2816 126),Z7070,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4042 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1209 84),(R Z5274 u106 106),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2079 u100 100) u102 102),Z6610,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u57 Z3020 57),Z7199,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z611,(R (R Z4476 u100 100) u106 106),Z611,Z611⟩,⟨Z1393,(R Z5466 u106 106),Z1393,Z1393⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6799,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3353,(R Z7359 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u1 Z814 1),(R Z4782 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1666 1),(R Z5691 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2589 116),Z6911,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3575,Z7581,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3837,Z7797,(R Z163 u8 8)⟩,⟨Z1082,(R Z5007 u102 102),Z1082,Z1082⟩,⟨(R u46 Z1926 46),Z6190,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2858,Z7101,Z2858,Z2858⟩⟩,⟨⟨(R u65 Z424 65),Z4112,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1232,(R Z5332 u93 93),Z1232,Z1232⟩,⟨(R Z2131 u106 106),Z6719,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z7235,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u46 Z659 46),(R Z4540 u102 102),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R Z5521 u93 93) u100 100) u102 102),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2426 u63 63),Z6833,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3412,Z7436,Z3412,Z3412⟩⟩,⟨⟨Z881,(R (R Z4827 u76 76) u102 102),Z881,Z881⟩,⟨Z1712,(R Z5728 u102 102),Z1712,Z1712⟩,⟨(R u116 Z2642 116),Z6939,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3620,Z7613,Z3620,Z3620⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39092 ok39092)
