import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s38047 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391829) (lf 7969885237237047148570) (lf 57349)) (node (lf 55528894341157) (lf 1116987273641295896) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933703852103) (lf 8634103147273783115830) (lf 48933703852103) (lf 48933703852103)) (node (lf 1908841) (lf 134703328395332) (lf 1908841) (lf 1908841))) (node (node (lf 1663115) (lf 3473789) (lf 972867685371740196) (lf 1663115)) (node (lf 103915728511141) (lf 1026943867054456856) (lf 103915728511141) (lf 103915728511141)) (node (lf 53331750363153) (lf 1035933474257289280) (lf 53331750363153) (lf 53331750363153)) (node (lf 1900720) (lf 1044923081459761160) (lf 1900720) (lf 1900720))) (node (node (lf 7748434236364146507923) (lf 5771788299) (lf 1044953873154637912) (lf 7748434236364146507923)) (node (lf 34638307581975) (lf 8486457131592242069548) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426767385) (lf 1008926169741606998) (lf 66526426767385) (lf 66526426767385)) (node (lf 16577847519) (lf 6051198665889813790732) (lf 16577847519) (lf 16577847519))) (node (node (lf 103364831641740) (lf 1116998269764829248) (lf 103364831641740) (lf 103364831641740)) (node (lf 106115557105825) (lf 1026937269984591924) (lf 106115557105825) (lf 106115557105825)) (node (lf 6913024067) (lf 1103512759985618956) (lf 6913024067) (lf 6913024067)) (node (lf 3309863) (lf 972878684514615316) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597573) (lf 3539291) (lf 855785095008075808) (lf 1597573)) (node (lf 100617059360931) (lf 100061329932312) (lf 100617059360931) (lf 100617059360931)) (node (lf 99135754527523827993837576) (lf 981894675969933370) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 136904835915977) (lf 101164465094664) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 647199) (lf 9060171800) (lf 101166210482214) (lf 647199)) (node (lf 7449468967) (lf 981879282806980652) (lf 7449468967) (lf 7449468967)) (node (lf 981901281160872082) (lf 9150639008433912496192) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2023651) (lf 972868784883023880) (lf 2023651) (lf 2023651))) (node (node (lf 47830836371475) (lf 100059450884107) (lf 1044943972181082182) (lf 47830836371475)) (node (lf 9076653869361651925158) (lf 9150593961442522431532) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608357357961290) (lf 9150593986731289870426) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3318163) (lf 6493929530858903093260) (lf 3318163) (lf 3318163))) (node (node (lf 10671579287) (lf 1035944469373550603) (lf 10671579287) (lf 10671579287)) (node (lf 13356277955) (lf 1035951066443415604) (lf 13356277955) (lf 13356277955)) (node (lf 57731139018789) (lf 1103509462121775126) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391797) (lf 6493974572352735019030) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2483134469) (lf 3359079) (lf 8191327234213792120864) (lf 2483134469)) (node (lf 7046832137) (lf 900825483422728216) (lf 7046832137) (lf 7046832137)) (node (lf 14698537163) (lf 136347495612474) (lf 14698537163) (lf 14698537163)) (node (lf 130857656139978) (lf 999880487445102600) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1695919) (lf 136348502523928) (lf 828759099868315690) (lf 1695919)) (node (lf 4362477613) (lf 9150404810258172526636) (lf 4362477613) (lf 4362477613)) (node (lf 1098997070630109332) (lf 8634058121173113978952) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 8121147479) (lf 104465953177608) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143619768329) (lf 1116992772206690358) (lf 18143619768329) (lf 18143619768329)) (node (lf 11585104749883086422042) (lf 1053942375476805684) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1826911) (lf 134699569741832) (lf 1826911) (lf 1826911)) (node (lf 3326221) (lf 101164465651724) (lf 3326221) (lf 3326221))) (node (node (lf 15100813471) (lf 1117012562409111563) (lf 15100813471) (lf 15100813471)) (node (lf 11953940565910847266820) (lf 1116992771199549494) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 61029942616135) (lf 134701180911652) (lf 61029942616135) (lf 61029942616135)) (node (lf 3309887) (lf 7969741119849947774998) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1237127) (lf 3506547) (lf 792723699739787300) (lf 1237127)) (node (lf 26941055131685) (lf 1008922871206674456) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465223) (lf 900825484362317888) (lf 5436465223) (lf 5436465223)) (node (lf 16040943791) (lf 765696601867108360) (lf 16040943791) (lf 16040943791))) (node (node (lf 1204243) (lf 1035922479140667403) (lf 972881985465417790) (lf 1204243)) (node (lf 3557187619) (lf 8412580083304722071596) (lf 3557187619) (lf 3557187619)) (node (lf 48934106603545) (lf 1053958868151484500) (lf 48934106603545) (lf 48934106603545)) (node (lf 136905775456441) (lf 108857020432392) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 120407194820755) (lf 126452897726522) (lf 120407194820755) (lf 120407194820755)) (node (lf 12953575583) (lf 1008911876090232884) (lf 12953575583) (lf 12953575583)) (node (lf 53332689952801) (lf 134703462531080) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326231) (lf 8191075026037589147668) (lf 3326231) (lf 3326231))) (node (node (lf 12013838499) (lf 1117019159478976523) (lf 12013838499) (lf 12013838499)) (node (lf 56630687883331) (lf 8412670160794827784246) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407277777095) (lf 134702523875376) (lf 131407277777095) (lf 131407277777095)) (node (lf 3260743) (lf 7969885235038023893014) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548871) (lf 3539285) (lf 738678305187987488) (lf 548871)) (node (lf 94569074278532) (lf 109955995041816) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933166964745) (lf 9150639002936354357302) (lf 48933166964745) (lf 48933166964745)) (node (lf 66527500755017) (lf 1103500669249847366) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 11611021453) (lf 9059893259) (lf 8560289139485441769508) (lf 11611021453)) (node (lf 846773498580123788) (lf 1035953265466703896) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 12396644407632502259728) (lf 8486484164185122619456) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 974899) (lf 101166075904008) (lf 974899) (lf 974899))) (node (node (lf 46732801155093) (lf 123154362794036) (lf 891817185193279550) (lf 46732801155093)) (node (lf 11437512784544503578646) (lf 1008900880974135340) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136903762026697) (lf 1117012562409111638) (lf 136903762026697) (lf 136903762026697)) (node (lf 16510730462) (lf 828743704692031500) (lf 16510730462) (lf 16510730462))) (node (node (lf 4228128799) (lf 109960223178824) (lf 4228128799) (lf 4228128799)) (node (lf 869299194305052832) (lf 119852807929908) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15772459235) (lf 134702523645972) (lf 15772459235) (lf 15772459235)) (node (lf 3522857) (lf 7305793440084505690132) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1204363) (lf 3408225) (lf 999900283084193824) (lf 1204363)) (node (lf 1035927981061849222) (lf 1053942375476805656) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128106595147973) (lf 1053952271081603130) (lf 128106595147973) (lf 128106595147973)) (node (lf 16712016073) (lf 675621309442588680) (lf 16712016073) (lf 16712016073))) (node (node (lf 1187975) (lf 109960223064088) (lf 1071957877524906022) (lf 1187975)) (node (lf 12819243183) (lf 1053936877918650412) (lf 12819243183) (lf 12819243183)) (node (lf 51133264076821) (lf 8412670170690432434248) (lf 51133264076821) (lf 51133264076821)) (node (lf 1859763) (lf 101166478606344) (lf 1859763) (lf 1859763))) (node (node (lf 84023517438318590189256710) (lf 100064618528822) (lf 1044953867785797712) (lf 84023517438318590189256710)) (node (lf 9076653868811560468630) (lf 8634112148975479734316) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825607806998102042) (lf 8634112174264247173210) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3547567) (lf 7305631306099873546252) (lf 3547567) (lf 3547567))) (node (node (lf 14966579351) (lf 119856096297046) (lf 14966579351) (lf 14966579351)) (node (lf 13624729795) (lf 1053967664244621364) (lf 13624729795) (lf 13624729795)) (node (lf 107598678058756990325784612) (lf 1103472079396962336) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3522869) (lf 7969714098252183502870) (lf 3522869) (lf 3522869)))) (node (node (node (lf 10000375941) (lf 3359083) (lf 7305658340891777351716) (lf 10000375941)) (node (lf 1400875) (lf 1026926274868150296) (lf 1400875) (lf 1400875)) (node (lf 15772377291) (lf 1053962166686400570) (lf 15772377291) (lf 15772377291)) (node (lf 7315742821) (lf 738672804676943880) (lf 7315742821) (lf 7315742821))) (node (node (lf 2214731789) (lf 94561490010123) (lf 8560181056392919564330) (lf 2214731789)) (node (lf 11215908654132681342992) (lf 94563771826220) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232775720983) (lf 8634085142770878251080) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986667575) (lf 12348686344) (lf 7986667575) (lf 7986667575))) (node (node (lf 48930482233365) (lf 109955995090955) (lf 48930482233365) (lf 48930482233365)) (node (lf 1564735) (lf 116553870164020) (lf 1564735) (lf 1564735)) (node (lf 12913153249393756454942) (lf 134700240912392) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3260687) (lf 828744804740546580) (lf 3260687) (lf 3260687))) (node (node (lf 15101075617) (lf 1035951066443415563) (lf 15101075617) (lf 15101075617)) (node (lf 14295834821) (lf 8265006136212335362102) (lf 14295834821) (lf 14295834821)) (node (lf 61029808365607) (lf 134702523793446) (lf 61029808365607) (lf 61029808365607)) (node (lf 3408193) (lf 792716003158392854) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1677860873) (lf 3408249) (lf 891813892295540772) (lf 1677860873)) (node (lf 59926672416805) (lf 1117009263874179096) (lf 59926672416805) (lf 59926672416805)) (node (lf 6375989323) (lf 8633977051981774651456) (lf 6375989323) (lf 6375989323)) (node (lf 1958063) (lf 972862187813158920) (lf 1958063) (lf 1958063))) (node (node (lf 1812127763) (lf 100064618266676) (lf 999906881764573252) (lf 1812127763)) (node (lf 12282388643) (lf 7822320301741961707564) (lf 12282388643) (lf 12282388643)) (node (lf 66526426882121) (lf 8634058127770183745620) (lf 66526426882121) (lf 66526426882121)) (node (lf 1121531563521933496) (lf 1071965570347876360) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12684894363) (lf 136348502523962) (lf 12684894363) (lf 12684894363)) (node (lf 1581121) (lf 1116998268757737524) (lf 1581121) (lf 1581121)) (node (lf 12986944728738332016672) (lf 666609718516678668) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3244315) (lf 8560027921910960783380) (lf 3244315) (lf 3244315))) (node (node (lf 15235080355) (lf 94561490010136) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821735768226848774) (lf 1008906378532274230) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108608413863) (lf 1103503966308384816) (lf 128108608413863) (lf 128108608413863)) (node (lf 3490121) (lf 8191327228716233981974) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 286739) (lf 3473751) (lf 7305658338692754096160) (lf 286739)) (node (lf 1026915284114751620) (lf 123151745187864) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120437257) (lf 981890277923356730) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121032805) (lf 1103509466550960216) (lf 8121032805) (lf 8121032805))) (node (node (lf 1155205) (lf 109960223064075) (lf 7305703377987562766374) (lf 1155205)) (node (lf 3288719403) (lf 1117019159478976536) (lf 3288719403) (lf 3288719403)) (node (lf 6107603027) (lf 8486511185782886891584) (lf 6107603027) (lf 6107603027)) (node (lf 811091) (lf 972867685371379720) (lf 811091) (lf 811091))) (node (node (lf 14295408787) (lf 126452897726516) (lf 8191246189211708604484) (lf 14295408787)) (node (lf 105015777091751) (lf 8265123224305089069100) (lf 105015777091751) (lf 105015777091751)) (node (lf 136354476007636) (lf 1117015860944044118) (lf 136354476007636) (lf 136354476007636)) (node (lf 135255903944894) (lf 7453151215494289850380) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 6375596059) (lf 1026930675532202056) (lf 6375596059) (lf 6375596059)) (node (lf 4765294659) (lf 128649974693940) (lf 4765294659) (lf 4765294659)) (node (lf 15504007363) (lf 1103478675795738646) (lf 15504007363) (lf 15504007363)) (node (lf 3326251) (lf 7969885233938512265236) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1597587) (lf 3539297) (lf 882793493264105504) (lf 1597587)) (node (lf 2617548809) (lf 116553870163992) (lf 2617548809) (lf 2617548809)) (node (lf 118760746303684) (lf 1008922871206674490) (lf 118760746303684) (lf 118760746303684)) (node (lf 109412288176133265261609034) (lf 792714901499052040) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1302667) (lf 123154362794008) (lf 7969885243834116915238) (lf 1302667)) (node (lf 16040452267) (lf 7379517379178834346028) (lf 16040452267) (lf 16040452267)) (node (lf 102762974726248130400632852) (lf 1008916274136924232) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 958565) (lf 101166881308680) (lf 958565) (lf 958565))) (node (node (lf 819742003734659206) (lf 1008906378532012043) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 136352328261814) (lf 864791188308672564) (lf 136352328261814) (lf 136352328261814)) (node (lf 120410684874907) (lf 9150612004428334268512) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227913) (lf 8560027917512914272268) (lf 3227913) (lf 3227913))) (node (node (lf 35736342700049) (lf 125351037157387) (lf 35736342700049) (lf 35736342700049)) (node (lf 15235375299) (lf 1117021358502264884) (lf 15235375299) (lf 15235375299)) (node (lf 125909316706469) (lf 134700912476192) (lf 125909316706469) (lf 125909316706469)) (node (lf 3359035) (lf 6272631657866327261206) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221666949) (lf 3162479) (lf 8560036937906308562980) (lf 13221666949)) (node (lf 90068884532267569981440010) (lf 981894675969933336) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1654980) (lf 1053965465221333050) (lf 1654980) (lf 1654980)) (node (lf 61030076833871) (lf 882787994900283400) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 3288473609) (lf 900814492534374444) (lf 7305793455477668479024) (lf 3288473609)) (node (lf 106114751766673) (lf 1035922479140782124) (lf 106114751766673) (lf 106114751766673)) (node (lf 65426780905495) (lf 9150611991234194735176) (lf 65426780905495) (lf 65426780905495)) (node (lf 2023655) (lf 130854232637448) (lf 2023655) (lf 2023655))) (node (node (lf 1269787) (lf 9060401210) (lf 1269787) (lf 1269787)) (node (lf 35738356211759) (lf 125351036928052) (lf 35738356211759) (lf 35738356211759)) (node (lf 14967070927) (lf 90168208162824) (lf 14967070927) (lf 14967070927)) (node (lf 3195157) (lf 8191029990041315360788) (lf 3195157) (lf 3195157))) (node (node (lf 2617548835) (lf 1117015862219309152) (lf 2617548835) (lf 2617548835)) (node (lf 125907571875973) (lf 8043681236124437119030) (lf 125907571875973) (lf 125907571875973)) (node (lf 108203214782563847118798918) (lf 1103500667102363686) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3547567) (lf 891813891356016662) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1138699) (lf 3506553) (lf 1044936279626416164) (lf 1138699)) (node (lf 11068532857727317475340) (lf 126450683002904) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7449862223) (lf 8265096213702441074752) (lf 7449862223) (lf 7449862223)) (node (lf 16040943791) (lf 792721498568917000) (lf 16040943791) (lf 16040943791))) (node (node (lf 10403094675) (lf 105562176487476) (lf 972886383511928902) (lf 10403094675)) (node (lf 1387172460461703204) (lf 8412616112101741101100) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 66526963769429) (lf 8634085149367948017748) (lf 66526963769429) (lf 66526963769429)) (node (lf 1007707) (lf 127550328799240) (lf 1007707) (lf 1007707))) (node (node (lf 10805747853) (lf 954868683179196480) (lf 10805747853) (lf 10805747853)) (node (lf 175926222913568) (lf 1008916274136809524) (lf 175926222913568) (lf 175926222913568)) (node (lf 123709958062240) (lf 1103475376589717516) (lf 123709958062240) (lf 123709958062240)) (node (lf 3178785) (lf 828755799856988180) (lf 3178785) (lf 3178785))) (node (node (lf 1351717) (lf 900814488306286616) (lf 1351717) (lf 1351717)) (node (lf 1035937878814244998) (lf 8265123229802647207990) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 131407143297191) (lf 16443179088) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260747) (lf 6494019610548032061466) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1106053) (lf 3391835) (lf 8560036935707285307424) (lf 1106053)) (node (lf 3691372583) (lf 136347495333912) (lf 3691372583) (lf 3691372583)) (node (lf 57730333810761) (lf 1053947873035026490) (lf 57730333810761) (lf 57730333810761)) (node (lf 136904835916005) (lf 738667307118723080) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 647185) (lf 94560952975371) (lf 855785095410728998) (lf 647185)) (node (lf 3154468903) (lf 864785690750517292) (lf 3154468903) (lf 3154468903)) (node (lf 14295916739) (lf 8634103152771341254720) (lf 14295916739) (lf 14295916739)) (node (lf 2023669) (lf 792724797103849480) (lf 2023669) (lf 2023669))) (node (node (lf 47830433718291) (lf 136348502523956) (lf 1044942872669454404) (lf 47830433718291)) (node (lf 105015642841255) (lf 9150566939844758159404) (lf 105015642841255) (lf 105015642841255)) (node (lf 1794139) (lf 1117021358502264918) (lf 1794139) (lf 1794139)) (node (lf 3219847) (lf 8559955859918876213260) (lf 3219847) (lf 3219847))) (node (node (lf 10805829787) (lf 116557292945492) (lf 10805829787) (lf 10805829787)) (node (lf 5033746499) (lf 1035947767908483124) (lf 5033746499) (lf 5033746499)) (node (lf 8634112179769926238370) (lf 1103490770423824406) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3457325) (lf 972858889278717972) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1409359877) (lf 3424613) (lf 8191246169420499304480) (lf 1409359877)) (node (lf 7046750217) (lf 125351036928024) (lf 7046750217) (lf 7046750217)) (node (lf 1663051) (lf 1117009263874179130) (lf 1663051) (lf 1663051)) (node (lf 131407411962059) (lf 891794094777597960) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1433735) (lf 126452897726488) (lf 1044926379995037734) (lf 1433735)) (node (lf 1450033) (lf 8264961094718503436332) (lf 1450033) (lf 1450033)) (node (lf 119311307530389) (lf 1117002666804428872) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007269) (lf 972874282441244680) (lf 2007269) (lf 2007269))) (node (node (lf 819742003734659206) (lf 1035927978913873974) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 34638576050203) (lf 981884780365135924) (lf 34638576050203) (lf 34638576050203)) (node (lf 120410617757850) (lf 9150621013826612281444) (lf 120410617757850) (lf 120410617757850)) (node (lf 3195149) (lf 7969759128750899150860) (lf 3195149) (lf 3195149))) (node (node (lf 10625756950164884619280) (lf 136348770959446) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 55531042054213) (lf 981884780365168694) (lf 55531042054213) (lf 55531042054213)) (node (lf 1099004218327990436) (lf 134702523777060) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3506491) (lf 6494001593950499291158) (lf 3506491) (lf 3506491)))) (node (node (node (lf 73735) (lf 3482023) (lf 7969759141945038684196) (lf 73735)) (node (lf 1053937981860438154) (lf 1053952271081603096) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 13557596300) (lf 1117018059967332410) (lf 13557596300) (lf 13557596300)) (node (lf 13503516619794991923246) (lf 999881586956746760) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5436219409) (lf 1008900883591462956) (lf 8560181059691454447664) (lf 5436219409)) (node (lf 864788446912544912) (lf 7822284272944942678060) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1777753) (lf 981901273039814740) (lf 1777753) (lf 1777753)) (node (lf 13872496543863466164312) (lf 107757508788232) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 85232590957989897410068490) (lf 123154362794042) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11732417495893667069982) (lf 900825483422728244) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 53332690051153) (lf 16443179016) (lf 53332690051153) (lf 53332690051153)) (node (lf 3211543) (lf 828750302298767380) (lf 3211543) (lf 3211543))) (node (node (lf 3422871587) (lf 1117018059967332363) (lf 3422871587) (lf 3422871587)) (node (lf 8412670170696942895236) (lf 9150485880549023481910) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108203214782563297027211302) (lf 134702523826218) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3342661) (lf 7305793441184017317910) (lf 3342661) (lf 3342661)))) (node (node (node (lf 614411) (lf 3375485) (lf 891802891542118436) (lf 614411)) (node (lf 97318390292621) (lf 1026940568519524376) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972615) (lf 9150539929242110165056) (lf 14966972615) (lf 14966972615)) (node (lf 1949928) (lf 909815090625380360) (lf 1949928) (lf 1949928))) (node (node (lf 12013723795) (lf 109955995041803) (lf 1071967774337515594) (lf 12013723795)) (node (lf 1499191) (lf 954857684774584364) (lf 1499191) (lf 1499191)) (node (lf 66526426865689) (lf 9150611997831264501844) (lf 66526426865689) (lf 66526426865689)) (node (lf 893021) (lf 1044957166320730120) (lf 893021) (lf 893021))) (node (node (lf 87971266199692) (lf 1035933476472012864) (lf 87971266199692) (lf 87971266199692)) (node (lf 106115691389089) (lf 1117002666804314164) (lf 106115691389089) (lf 106115691389089)) (node (lf 1859683) (lf 1103492968776024076) (lf 1859683) (lf 1859683)) (node (lf 3326241) (lf 882806691967041556) (lf 3326241) (lf 3326241))) (node (node (lf 3557138469) (lf 1008900880973791256) (lf 3557138469) (lf 3557138469)) (node (lf 44535120453701) (lf 8412724203990356328502) (lf 44535120453701) (lf 44535120453701)) (node (lf 8781695141208057757862) (lf 134705745166440) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3244369) (lf 8191120065332397817882) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 90117) (lf 3424597) (lf 6125057710773940551712) (lf 90117)) (node (lf 55528357404677) (lf 100059182432280) (lf 55528357404677) (lf 55528357404677)) (node (lf 57729796874311) (lf 9150611981338590085174) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500755045) (lf 1103500669115629636) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1155085) (lf 3506557) (lf 999889283538616356) (lf 1155085)) (node (lf 97318390243469) (lf 1035951066443415576) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396644407632502259728) (lf 1116998268757917760) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1007735) (lf 747687700647411720) (lf 1007735) (lf 1007735))) (node (node (lf 1220629) (lf 119855827861556) (lf 1071975470918910040) (lf 1220629)) (node (lf 65425170161703) (lf 8634031084182186917932) (lf 65425170161703) (lf 65425170161703)) (node (lf 103971162662587912732344344) (lf 1026940568519524438) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16577847487) (lf 6124985642184786214924) (lf 16577847487) (lf 16577847487))) (node (node (lf 1302559) (lf 1116998268757737483) (lf 1302559) (lf 1302559)) (node (lf 106115288670369) (lf 1035944469373550644) (lf 106115288670369) (lf 106115288670369)) (node (lf 6913024035) (lf 1103464382010146836) (lf 6913024035) (lf 6913024035)) (node (lf 3408169) (lf 999900282278887444) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1204359) (lf 3277151) (lf 891813892027105312) (lf 1204359)) (node (lf 127005875298467) (lf 981884780365135896) (lf 127005875298467) (lf 127005875298467)) (node (lf 99135754527527676485877768) (lf 1008916274136809530) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16712016101) (lf 891789696731021320) (lf 16712016101) (lf 16712016101))) (node (node (lf 647215) (lf 3892510731) (lf 972878685722574886) (lf 647215)) (node (lf 7449600047) (lf 1008900880973856812) (lf 7449600047) (lf 7449600047)) (node (lf 1744981) (lf 954873077937373256) (lf 1744981) (lf 1744981)) (node (lf 2023635) (lf 999890383049900040) (lf 2023635) (lf 2023635))) (node (node (lf 47832446984211) (lf 864791193073483830) (lf 8191327255104513048646) (lf 47832446984211)) (node (lf 9076653869361651925142) (lf 8486529189186280128556) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608357357961242) (lf 8486529214475047567450) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3350935) (lf 6272586616372495335436) (lf 3350935) (lf 3350935))) (node (node (lf 12819095707) (lf 1117009264881107028) (lf 12819095707) (lf 12819095707)) (node (lf 13624713411) (lf 1053965465221333044) (lf 13624713411) (lf 13624713411)) (node (lf 59930162274341) (lf 1103472078994309146) (lf 59930162274341) (lf 59930162274341)) (node (lf 3424565) (lf 828750302432985110) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630618117) (lf 3408231) (lf 6272640672762163413028) (lf 4630618117)) (node (lf 1333122667527847972) (lf 954868679756480536) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 15772278987) (lf 1008926169741606970) (lf 15772278987) (lf 15772278987)) (node (lf 130857656139946) (lf 1044916484389896200) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 7600842271574581133446) (lf 136347495104523) (lf 7969786166841337839658) (lf 7600842271574581133446)) (node (lf 3288702993) (lf 864785690750566444) (lf 3288702993) (lf 3288702993)) (node (lf 1098995421161226388) (lf 9150566955237920948296) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8121147447) (lf 107764488110088) (lf 8121147447) (lf 8121147447))) (node (node (lf 48930482233367) (lf 105562176487482) (lf 48930482233367) (lf 48930482233367)) (node (lf 12953559213) (lf 1116992771199516724) (lf 12953559213) (lf 12953559213)) (node (lf 53332690034775) (lf 81371712356360) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162383) (lf 7969885229540465754124) (lf 3162383) (lf 3162383))) (node (node (lf 123708011454623) (lf 1117012563684425818) (lf 123708011454623) (lf 123708011454623)) (node (lf 14295802051) (lf 7379562420672666271798) (lf 14295802051) (lf 14295802051)) (node (lf 61029942616103) (lf 1103500666968145956) (lf 61029942616103) (lf 61029942616103)) (node (lf 3326271) (lf 8560036930209727168534) (lf 3326271) (lf 3326271)))) (node (node (node (lf 1368199) (lf 3539315) (lf 7969786163542802956324) (lf 1368199)) (node (lf 26941055131661) (lf 1026937269984591896) (lf 26941055131661) (lf 26941055131661)) (node (lf 6376005711) (lf 8043681241621995257920) (lf 6376005711) (lf 6376005711)) (node (lf 1958119) (lf 792718200033984520) (lf 1958119) (lf 1958119))) (node (node (lf 1543675923) (lf 1116987273641295883) (lf 1071961177267748926) (lf 1543675923)) (node (lf 3557187603) (lf 8486367059599694495788) (lf 3557187603) (lf 3557187603)) (node (lf 53332287348809) (lf 1117009263874195540) (lf 53332287348809) (lf 53332287348809)) (node (lf 136905775325369) (lf 972886377069330440) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 981871590588432522) (lf 126450682773515) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12819292335) (lf 1026926274868150324) (lf 12819292335) (lf 12819292335)) (node (lf 53332287299617) (lf 16442327048) (lf 53332287299617) (lf 53332287299617)) (node (lf 3522841) (lf 8560009907512451268628) (lf 3522841) (lf 3522841))) (node (node (lf 15235063971) (lf 1117019160754192486) (lf 15235063971) (lf 15235063971)) (node (lf 56630687948871) (lf 8634031089679745056822) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407277777063) (lf 1103490772168654896) (lf 131407277777063) (lf 131407277777063)) (node (lf 3293511) (lf 8560181045397803286550) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 155659) (lf 3359063) (lf 7969732118148251156512) (lf 155659)) (node (lf 125355869642914) (lf 116553870114840) (lf 125355869642914) (lf 125355869642914)) (node (lf 57729259986953) (lf 900825483422728250) (lf 57729259986953) (lf 57729259986953)) (node (lf 8121032807) (lf 1103509465343000646) (lf 8121032807) (lf 8121032807))) (node (node (lf 1187981) (lf 94567060045835) (lf 8781695104366632828964) (lf 1187981)) (node (lf 846771849111306380) (lf 1053967664244621336) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1513262256791027728) (lf 8634058116775067467840) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 1007715) (lf 891802890870751240) (lf 1007715) (lf 1007715))) (node (node (lf 46732801122309) (lf 123154631229492) (lf 8560181067388035842110) (lf 46732801122309)) (node (lf 11437512780695877238806) (lf 1026915279752052780) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136904298930377) (lf 1026943867054456918) (lf 136904298930377) (lf 136904298930377)) (node (lf 16510730430) (lf 7010429357724455305228) (lf 16510730430) (lf 16510730430))) (node (node (lf 6375612447) (lf 109960491614280) (lf 6375612447) (lf 6375612447)) (node (lf 869299194036617376) (lf 123151745466420) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15369789635) (lf 134700107169812) (lf 15369789635) (lf 15369789635)) (node (lf 3195179) (lf 882786896194338836) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335435) (lf 3440993) (lf 1044936279357980704) (lf 1335435)) (node (lf 1035927981531652230) (lf 1116992771199516696) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128107668906183) (lf 1117002666804314170) (lf 128107668906183) (lf 128107668906183)) (node (lf 1117020816129425608) (lf 720657306387382280) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1302673) (lf 116557292929048) (lf 7305793449980110340134) (lf 1302673)) (node (lf 16040468655) (lf 1116987273641361452) (lf 16040468655) (lf 16040468655)) (node (lf 48933972254741) (lf 8486457146985404858440) (lf 48933972254741) (lf 48933972254741)) (node (lf 1728691) (lf 891806189405683720) (lf 1728691) (lf 1728691))) (node (node (lf 84023517546408279848181766) (lf 100061329932299) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 136902151184567) (lf 9150620983040286703660) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610245066955) (lf 9150639022727563657306) (lf 122610245066955) (lf 122610245066955)) (node (lf 3383707) (lf 828752500785184780) (lf 3383707) (lf 3383707))) (node (node (lf 14966841503) (lf 123154362794070) (lf 14966841503) (lf 14966841503)) (node (lf 14161600707) (lf 1117018059967332404) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076771388835266596) (lf 134702523744288) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3359031) (lf 8191075027137100775446) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11074117765) (lf 3391851) (lf 747687703466000420) (lf 11074117765)) (node (lf 58827831877675) (lf 1116998268757737496) (lf 58827831877675) (lf 58827831877675)) (node (lf 129207314800843) (lf 1117012562409111610) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315742765) (lf 747680004065902600) (lf 7315742765) (lf 7315742765))) (node (node (lf 3288473613) (lf 94561892663307) (lf 101166881570864) (lf 3288473613)) (node (lf 106114751783085) (lf 981879282807029804) (lf 106114751783085) (lf 106114751783085)) (node (lf 48934106488855) (lf 9150593976835685220424) (lf 48934106488855) (lf 48934106488855)) (node (lf 2040055) (lf 118759604551688) (lf 2040055) (lf 2040055))) (node (node (lf 48929945329673) (lf 109960491499578) (lf 48929945329673) (lf 48929945329673)) (node (lf 35738356244535) (lf 5771837492) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101321435) (lf 134700509380616) (lf 15101321435) (lf 15101321435)) (node (lf 3293455) (lf 7305586274501646270484) (lf 3293455) (lf 3293455))) (node (node (lf 123708011454609) (lf 1053965467167572064) (lf 123708011454609) (lf 123708011454609)) (node (lf 15369576645) (lf 8412580088802280210486) (lf 15369576645) (lf 15369576645)) (node (lf 56631493189671) (lf 101166210834470) (lf 56631493189671) (lf 56631493189671)) (node (lf 3440961) (lf 7969786155846221561878) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4899086345) (lf 3424633) (lf 101166076264484) (lf 4899086345)) (node (lf 59926403915789) (lf 119852807929880) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449731147) (lf 9150485886046581620800) (lf 7449731147) (lf 7449731147)) (node (lf 16040943847) (lf 999883785980035080) (lf 16040943847) (lf 16040943847))) (node (node (lf 3422740499) (lf 100059182432267) (lf 1044942878038360132) (lf 3422740499)) (node (lf 12282388627) (lf 900814489246040108) (lf 12282388627) (lf 12282388627)) (node (lf 48934106505241) (lf 9150566961834990714964) (lf 48934106505241) (lf 48934106505241)) (node (lf 1121531563521802424) (lf 1044946171204288520) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10403094669) (lf 136347495383051) (lf 10403094669) (lf 10403094669)) (node (lf 35738356162593) (lf 954873077803057204) (lf 35738356162593) (lf 35738356162593)) (node (lf 12986944727638820388896) (lf 1103463281961631756) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3277083) (lf 828753600833699860) (lf 3277083) (lf 3277083))) (node (node (lf 12013887651) (lf 819749693805658136) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821735768159698950) (lf 1026920777310191670) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407143526599) (lf 134702926594110) (lf 131407143526599) (lf 131407143526599)) (node (lf 3162443) (lf 6272613645666841002010) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 548883) (lf 3490135) (lf 747685504442744864) (lf 548883)) (node (lf 125355869642884) (lf 125351036878872) (lf 125355869642884) (lf 125355869642884)) (node (lf 57730333745221) (lf 1008911876090232890) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047258185) (lf 666609712007053320) (lf 7047258185) (lf 7047258185))) (node (node (lf 1417357) (lf 9060401163) (lf 792724799251415078) (lf 1417357)) (node (lf 3288719399) (lf 1117021358502264856) (lf 3288719399) (lf 3288719399)) (node (lf 6107619411) (lf 8634085138372831739968) (lf 6107619411) (lf 6107619411)) (node (lf 811059) (lf 999889283538255880) (lf 811059) (lf 811059))) (node (node (lf 14295408773) (lf 126450682724363) (lf 8560181070686570725444) (lf 14295408773)) (node (lf 105015777091735) (lf 8412697176895033917484) (lf 105015777091735) (lf 105015777091735)) (node (lf 136354006204616) (lf 1035953265466703958) (lf 136354006204616) (lf 136354006204616)) (node (lf 3162371) (lf 666609716033650700) (lf 3162371) (lf 3162371))) (node (node (lf 4228112407) (lf 1035937874518523976) (lf 4228112407) (lf 4228112407)) (node (lf 5033730115) (lf 136347495612468) (lf 5033730115) (lf 5033730115)) (node (lf 15504007331) (lf 134702523662358) (lf 15504007331) (lf 15504007331)) (node (lf 3375405) (lf 8191246162823429537812) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1597603) (lf 3309923) (lf 8191237162221244547104) (lf 1597603)) (node (lf 7046750245) (lf 5771837464) (lf 7046750245) (lf 7046750245)) (node (lf 127556839325892) (lf 1026937269984591930) (lf 127556839325892) (lf 127556839325892)) (node (lf 109412288176133265261609002) (lf 101165002031112) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1433739) (lf 123154631229464) (lf 8560181054193896308774) (lf 1433739)) (node (lf 12819226791) (lf 7822239236948668891180) (lf 12819226791) (lf 12819226791)) (node (lf 102762974708232082422267924) (lf 1026930672914841672) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 958549) (lf 891809487940616200) (lf 958549) (lf 958549))) (node (node (lf 86871553228934) (lf 1026920777309929479) (lf 86871553228934) (lf 86871553228934)) (node (lf 16644513974) (lf 900819985864507444) (lf 16644513974) (lf 16644513974)) (node (lf 122060489244874) (lf 8634112177562782056544) (lf 122060489244874) (lf 122060489244874)) (node (lf 3260681) (lf 828753600296828940) (lf 3260681) (lf 3260681))) (node (node (lf 53330676293657) (lf 126452897726550) (lf 53330676293657) (lf 53330676293657)) (node (lf 8338874188302428700867) (lf 864791188308705334) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108474179749) (lf 1103473179177041956) (lf 128108474179749) (lf 128108474179749)) (node (lf 3391803) (lf 6493992586751244533782) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221798021) (lf 3285391) (lf 6494019616045590200356) (lf 13221798021)) (node (lf 129204227498147) (lf 1008916274136809496) (lf 129204227498147) (lf 129204227498147)) (node (lf 13557596300) (lf 1117015860944044090) (lf 13557596300) (lf 13557596300)) (node (lf 13503516619794991923246) (lf 891795194289242120) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5435957257) (lf 954857684640038923) (lf 882802289357127728) (lf 5435957257)) (node (lf 12953460909) (lf 1053936877918699564) (lf 12953460909) (lf 12953460909)) (node (lf 103367511432038939215151174) (lf 8634112164368642523208) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023607) (lf 891817184522125320) (lf 2023607) (lf 2023607))) (node (node (lf 10404224882845061103626) (lf 5771837451) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 34638576148527) (lf 126450682773556) (lf 34638576148527) (lf 34638576148527)) (node (lf 14967070879) (lf 134701314785288) (lf 14967070879) (lf 14967070879)) (node (lf 3227925) (lf 8559964871516177481748) (lf 3227925) (lf 3227925))) (node (node (lf 2885984291) (lf 1035953267681312868) (lf 2885984291) (lf 2885984291)) (node (lf 15369674949) (lf 8412616117599299239990) (lf 15369674949) (lf 15369674949)) (node (lf 108203214782563847118798886) (lf 972868787232243750) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178821) (lf 101165136740374) (lf 3178821) (lf 3178821)))) (node (node (node (lf 106507) (lf 3539321) (lf 1071957877390688292) (lf 106507)) (node (lf 11068532859376786243596) (lf 128649974693912) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 13893198023) (lf 8412670166292385923136) (lf 13893198023) (lf 13893198023)) (node (lf 16040911055) (lf 101165807435784) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013707411) (lf 105557411659787) (lf 999907981276201030) (lf 12013707411)) (node (lf 1387172460461703188) (lf 8486403088396713525292) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 53332287332377) (lf 9150593983432754987092) (lf 53332287332377) (lf 53332287332377)) (node (lf 1007675) (lf 999917870841004040) (lf 1007675) (lf 1007675))) (node (node (lf 12684894357) (lf 105562176667712) (lf 12684894357) (lf 12684894357)) (node (lf 106115691421881) (lf 1026930672914726964) (lf 106115691421881) (lf 106115691421881)) (node (lf 15101313184) (lf 134702523580428) (lf 15101313184) (lf 15101313184)) (node (lf 3211553) (lf 828759098391920660) (lf 3211553) (lf 3211553))) (node (node (lf 3557072931) (lf 954857684640038936) (lf 3557072931) (lf 3557072931)) (node (lf 1035941177416278150) (lf 8412697182392592056374) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 135805189808295) (lf 134704671424600) (lf 135805189808295) (lf 135805189808295)) (node (lf 3342667) (lf 828755800259641370) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1138821) (lf 3440987) (lf 828759099197227040) (lf 1138821)) (node (lf 6912598055) (lf 100059450884120) (lf 6912598055) (lf 6912598055)) (node (lf 48933703852041) (lf 1116998268757737530) (lf 48933703852041) (lf 48933703852041)) (node (lf 128108608659657) (lf 747674506507681800) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 253963) (lf 9060122648) (lf 882806693175001126) (lf 253963)) (node (lf 4228243499) (lf 900814488306352172) (lf 4228243499) (lf 4228243499)) (node (lf 14295916691) (lf 9150611986836148224064) (lf 14295916691) (lf 14295916691)) (node (lf 2007267) (lf 101166210138120) (lf 2007267) (lf 2007267))) (node (node (lf 30238650343447) (lf 136347495333899) (lf 8560262135479863541828) (lf 30238650343447)) (node (lf 105015642841239) (lf 8412724198492798189612) (lf 105015642841239) (lf 105015642841239)) (node (lf 51133398212635) (lf 8412724223781565628506) (lf 51133398212635) (lf 51133398212635)) (node (lf 3260675) (lf 8781316788803793485836) (lf 3260675) (lf 3260675))) (node (node (lf 10805829783) (lf 1008922873824018516) (lf 10805829783) (lf 10805829783)) (node (lf 5570617411) (lf 1053962166686400564) (lf 5570617411) (lf 5570617411)) (node (lf 1876069) (lf 134700241387542) (lf 1876069) (lf 1876069)) (node (lf 3522861) (lf 1044916484390387732) (lf 3522861) (lf 3522861)))) (node (node (node (lf 2483101701) (lf 3457381) (lf 8560181050895361425440) (lf 2483101701)) (node (lf 3288637449) (lf 126450682773528) (lf 3288637449) (lf 3288637449)) (node (lf 12175256455500754599946) (lf 119852807929914) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 131407411962027) (lf 909808493555515400) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1695879) (lf 128651921014808) (lf 8191327237512327004198) (lf 1695879)) (node (lf 3288719405) (lf 8412535047308448284716) (lf 3288719405) (lf 3288719405)) (node (lf 117112149942421) (lf 8265123239698251857992) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007253) (lf 999895880608120840) (lf 2007253) (lf 2007253))) (node (node (lf 18143619768341) (lf 1035927976698888203) (lf 18143619768341) (lf 18143619768341)) (node (lf 11585104751532957909034) (lf 1008906378532012084) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6510321755) (lf 9150639028225121796196) (lf 6510321755) (lf 6510321755)) (node (lf 3244301) (lf 828759097855049740) (lf 3244301) (lf 3244301))) (node (node (lf 10625756967207516225552) (lf 1026940571136852058) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 46734143692805) (lf 1008906378532044854) (lf 46734143692805) (lf 46734143692805)) (node (lf 1099005867796758692) (lf 1103486373316771876) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3522875) (lf 828753600967917590) (lf 3522875) (lf 3522875)))) (node (node (node (lf 188423) (lf 3359091) (lf 828759099465662500) (lf 188423)) (node (lf 1053936882281627786) (lf 1117002666804314136) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1605772) (lf 1117019159478976570) (lf 1605772) (lf 1605772)) (node (lf 16040943847) (lf 1044917583901540360) (lf 16040943847) (lf 16040943847))) (node (node (lf 10805715085) (lf 1026915279751708679) (lf 972874282441506864) (lf 10805715085)) (node (lf 1466419) (lf 864785692227010604) (lf 1466419) (lf 1466419)) (node (lf 53332287348821) (lf 1008922871206690900) (lf 53332287348821) (lf 53332287348821)) (node (lf 1693419988264583272) (lf 972885277557686280) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10671579283) (lf 123151745237003) (lf 10671579283) (lf 10671579283)) (node (lf 11732412989545260630046) (lf 954868679756480564) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332690051105) (lf 12349038600) (lf 53332690051105) (lf 53332690051105)) (node (lf 3227927) (lf 7305631310497920057364) (lf 3227927) (lf 3227927))) (node (node (lf 6644097059) (lf 1117018061242564708) (lf 6644097059) (lf 6644097059)) (node (lf 47833655337027) (lf 954863182332723254) (lf 47833655337027) (lf 47833655337027)) (node (lf 131407277777123) (lf 1103490771766001706) (lf 131407277777123) (lf 131407277777123)) (node (lf 3162439) (lf 882787995705966614) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1155211) (lf 3391869) (lf 7969885242734605287460) (lf 1155211)) (node (lf 103915460059301) (lf 1035947767908483096) (lf 103915460059301) (lf 103915460059301)) (node (lf 16040714439) (lf 981890277923536960) (lf 16040714439) (lf 16040714439)) (node (lf 15973810352) (lf 87966299193352) (lf 15973810352) (lf 15973810352))) (node (node (lf 14161207443) (lf 116557292929076) (lf 118759604551760) (lf 14161207443)) (node (lf 34638307680295) (lf 8043735273822407524396) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526963769417) (lf 8634112170965712289876) (lf 66526963769417) (lf 66526963769417)) (node (lf 1711434936395595868) (lf 5534689831825006821388) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 103364831690900) (lf 1035933474257109003) (lf 103364831690900) (lf 103364831690900)) (node (lf 106115691323553) (lf 116554004594740) (lf 106115691323553) (lf 106115691323553)) (node (lf 6913040483) (lf 134699570298892) (lf 6913040483) (lf 6913040483)) (node (lf 3211559) (lf 891813891221798932) (lf 3211559) (lf 3211559))) (node (node (lf 6778363941) (lf 1026915279751708696) (lf 6778363941) (lf 6778363941)) (node (lf 48933166964805) (lf 8634085132875273601078) (lf 48933166964805) (lf 48933166964805)) (node (lf 9076843046387410583718) (lf 134706147819630) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3293521) (lf 891813891624452122) (lf 3293521) (lf 3293521)))))) (node (node (node (node (node (lf 155653) (lf 3473749) (lf 828752502127362080) (lf 155653)) (node (lf 125905692565667) (lf 3892740120) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535120453641) (lf 8634112154473037873206) (lf 44535120453641) (lf 44535120453641)) (node (lf 57731273498697) (lf 1103512763743715396) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 9887652990688889487364) (lf 3539325) (lf 1044925280483409956) (lf 9887652990688889487364)) (node (lf 103915728511117) (lf 1053965465221333016) (lf 103915728511117) (lf 103915728511117)) (node (lf 1513254010252492816) (lf 8265123235300205346880) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 974947) (lf 765702099425329160) (lf 974947) (lf 974947))) (node (node (lf 46732801122323) (lf 119852807651339) (lf 1071984267011932264) (lf 46732801122323)) (node (lf 65424633159703) (lf 9150539918246993887276) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709622493385) (lf 1035947767908483158) (lf 123709622493385) (lf 123709622493385)) (node (lf 16577716415) (lf 6272559594774731063308) (lf 16577716415) (lf 16577716415))) (node (node (lf 2214846491) (lf 1116998270033264704) (lf 2214846491) (lf 2214846491)) (node (lf 869299194305118384) (lf 1053958868151468084) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 106993846205060452603936802) (lf 1103469879568367636) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3424553) (lf 1044936278552674324) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1335431) (lf 3318163) (lf 101165807829024) (lf 1335431)) (node (lf 819750800901554310) (lf 1008906378532012056) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99135754527527676485861384) (lf 1026930672914726970) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638241481) (lf 972854491231649800) (lf 15638241481) (lf 15638241481))) (node (node (lf 81605370723245044590002182) (lf 9328607256) (lf 999900283486847014) (lf 81605370723245044590002182)) (node (lf 11879702699) (lf 1026915279751774252) (lf 11879702699) (lf 11879702699)) (node (lf 48933972369429) (lf 8043735289215570313288) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023603) (lf 1044926379994693640) (lf 2023603) (lf 2023603))) (node (node (lf 47832447049751) (lf 900819990092513334) (lf 8560262136579375169606) (lf 47832447049751)) (node (lf 9076626847213796245654) (lf 8634103141776224976940) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 104576584825608357357895706) (lf 8634103167064992415834) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3449251) (lf 7453178237092054122508) (lf 3449251) (lf 3449251))) (node (node (lf 14966579355) (lf 1117009263874179083) (lf 14966579355) (lf 14966579355)) (node (lf 14161584323) (lf 1117015860944044084) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076773038304280644) (lf 134702523695130) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3473717) (lf 7305631311597431685142) (lf 3473717) (lf 3473717)))) (node (node (node (lf 2483200005) (lf 3424615) (lf 6494001601647080685604) (lf 2483200005)) (node (lf 1333122666856742920) (lf 105558888153112) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 14698504387) (lf 1026940568519524410) (lf 14698504387) (lf 14698504387)) (node (lf 130857655943338) (lf 1071938082556772360) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1187857) (lf 136348770959384) (lf 972878685991010346) (lf 1187857)) (node (lf 35737416605713) (lf 900814488306401324) (lf 35737416605713) (lf 35737416605713)) (node (lf 1098997070629994644) (lf 8412724213885960978504) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 7986798679) (lf 108863999754248) (lf 7986798679) (lf 7986798679))) (node (node (lf 48929945346057) (lf 105557411708939) (lf 48929945346057) (lf 48929945346057)) (node (lf 1581245) (lf 105557411708980) (lf 1581245) (lf 1581245)) (node (lf 53332690034767) (lf 134700106678280) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211535) (lf 6051207677487115059220) (lf 3211535) (lf 3211535))) (node (node (lf 12953329809) (lf 1026943869403299936) (lf 12953329809) (lf 12953329809)) (node (lf 15369543875) (lf 7822284278442500816950) (lf 15369543875) (lf 15369543875)) (node (lf 57731273252903) (lf 1103503965503078436) (lf 57731273252903) (lf 57731273252903)) (node (lf 3350935) (lf 6494019608349008805910) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1630343) (lf 3252619) (lf 8560081973902582349860) (lf 1630343)) (node (lf 24741897609229) (lf 1035944469373550616) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449747535) (lf 8412616123096857378880) (lf 7449747535) (lf 7449747535)) (node (lf 16040911023) (lf 101165404733448) (lf 16040911023) (lf 16040911023))) (node (node (lf 1812111379) (lf 1116987274916986924) (lf 891820490707484740) (lf 1812111379)) (node (lf 3959873587) (lf 8633941012189639344172) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769431) (lf 8412697198885266473044) (lf 66526963769431) (lf 66526963769431)) (node (lf 136904835801273) (lf 999907975236206600) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10805797013) (lf 128651921014842) (lf 10805797013) (lf 10805797013)) (node (lf 12819292319) (lf 1035933474257109044) (lf 12819292319) (lf 12819292319)) (node (lf 12986944728738600517712) (lf 134704670638088) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162395) (lf 828752501322055700) (lf 3162395) (lf 3162395))) (node (node (lf 11476983971) (lf 1117021358502264843) (lf 11476983971) (lf 11476983971)) (node (lf 98530627489893313900199942) (lf 9150539923744552026166) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805324288199) (lf 134701986218032) (lf 135805324288199) (lf 135805324288199)) (node (lf 3342663) (lf 972859988790345750) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 286731) (lf 3408215) (lf 8560027928508030550048) (lf 286731)) (node (lf 1026915284114751620) (lf 5771788312) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933703852101) (lf 954868679756480570) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047274569) (lf 1103512763877933126) (lf 7047274569) (lf 7047274569))) (node (node (lf 11611021453) (lf 9060122635) (lf 828755801064947750) (lf 11611021453)) (node (lf 846773498580074636) (lf 1117018059967332376) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1728595) (lf 9150566950839874437184) (lf 1728595) (lf 1728595)) (node (lf 1007699) (lf 909817289648668680) (lf 1007699) (lf 1007699))) (node (node (lf 10182836929063844724740) (lf 125353386082356) (lf 891820483728162884) (lf 10182836929063844724740)) (node (lf 105015777091763) (lf 1035922479141011500) (lf 105015777091763) (lf 105015777091763)) (node (lf 1117015867454554312) (lf 1035951066443415638) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 16510599358) (lf 7231790286609372577804) (lf 16510599358) (lf 16510599358))) (node (node (lf 2080595991) (lf 1008916276754251848) (lf 2080595991) (lf 2080595991)) (node (lf 869298094524989600) (lf 125351037157428) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 15369789603) (lf 1103472078725873686) (lf 15369789603) (lf 15369789603)) (node (lf 3260715) (lf 7453376399873705295892) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597579) (lf 3490145) (lf 1071957877122252832) (lf 1597579)) (node (lf 8486322024707295297670) (lf 105557411708952) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128107668906181) (lf 116554004594746) (lf 128107668906181) (lf 128107668906181)) (node (lf 1925227) (lf 738671705165299720) (lf 1925227) (lf 1925227))) (node (node (lf 1433745) (lf 9060401176) (lf 882796791798988838) (lf 1433745)) (node (lf 11745452199) (lf 819749694074175532) (lf 11745452199) (lf 11745452199)) (node (lf 51132995510293) (lf 9150539933640156676168) (lf 51132995510293) (lf 51132995510293)) (node (lf 1108019663920054450) (lf 972870983906312200) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 84023517546408279781031942) (lf 981884783385329718) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12886417590) (lf 9150638997438796218412) (lf 12886417590) (lf 12886417590)) (node (lf 122610245066907) (lf 8486529217773582450784) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178761) (lf 7305649320498383061004) (lf 3178761) (lf 3178761))) (node (node (lf 1318945) (lf 123151745466379) (lf 1318945) (lf 1318945)) (node (lf 15235342531) (lf 1053968763756265524) (lf 15235342531) (lf 15235342531)) (node (lf 107598678076773038304034852) (lf 1103489671583268896) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3408183) (lf 8560009908611962896406) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221601413) (lf 3441003) (lf 7969741127546529169444) (lf 13221601413)) (node (lf 90067113590792198824411146) (lf 954873077803057176) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8634058124478159274122) (lf 1026943867054456890) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315693613) (lf 792716001010696200) (lf 7315693613) (lf 7315693613))) (node (node (lf 5435957261) (lf 864785695515344940) (lf 972878686393663536) (lf 5435957261)) (node (lf 11879702701) (lf 1008900880973905964) (lf 11879702701) (lf 11879702701)) (node (lf 47834326425623) (lf 8486529204579442917448) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130791) (lf 122058139484168) (lf 16712130791) (lf 16712130791))) (node (node (lf 48930482233353) (lf 116557292929082) (lf 48930482233353) (lf 48930482233353)) (node (lf 35738356244527) (lf 119852807700532) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101321423) (lf 134700912082952) (lf 15101321423) (lf 15101321423)) (node (lf 3326223) (lf 675621313334919188) (lf 3326223) (lf 3326223))) (node (node (lf 1008911880453079184) (lf 1117015861950873696) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13490495621) (lf 8633941017687197483062) (lf 13490495621) (lf 13490495621)) (node (lf 61029808136231) (lf 1103489671985922086) (lf 61029808136231) (lf 61029808136231)) (node (lf 3506497) (lf 855785094336987158) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4899151881) (lf 3449251) (lf 972878685588357156) (lf 4899151881)) (node (lf 11068532859376786292772) (lf 123151745466392) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6375989319) (lf 954868679890862144) (lf 6375989319) (lf 6375989319)) (node (lf 131407411994831) (lf 738678302235164680) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 5570224147) (lf 9060171828) (lf 909835988728627270) (lf 5570224147)) (node (lf 100067571941522) (lf 8043681230626878980140) (lf 100067571941522) (lf 100067571941522)) (node (lf 66526426882073) (lf 8412724220483030745172) (lf 66526426882073) (lf 66526426882073)) (node (lf 1121530463204868280) (lf 118753162035208) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 12684845205) (lf 136348770959418) (lf 12684845205) (lf 12684845205)) (node (lf 175926223028272) (lf 109956934729780) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025179297) (lf 1103469879031496716) (lf 123710025179297) (lf 123710025179297)) (node (lf 3293467) (lf 7305658332095684329492) (lf 3293467) (lf 3293467))) (node (node (lf 15235113123) (lf 94561892663320) (lf 15235113123) (lf 15235113123)) (node (lf 927851487757353094) (lf 1053942375477067830) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 127008828350631) (lf 134703329247300) (lf 127008828350631) (lf 127008828350631)) (node (lf 3195211) (lf 6272640667264605274138) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 548899) (lf 3277145) (lf 7969741125347505913888) (lf 548899)) (node (lf 1368103) (lf 126450682724376) (lf 1368103) (lf 1368103)) (node (lf 48933166948361) (lf 1026926274868150330) (lf 48933166948361) (lf 48933166948361)) (node (lf 8121032777) (lf 693631310173929480) (lf 8121032777) (lf 8121032777))) (node (node (lf 139275) (lf 126452897726475) (lf 7969786164642314584102) (lf 139275)) (node (lf 4228259887) (lf 819749693805723692) (lf 4228259887) (lf 4228259887)) (node (lf 5839151123) (lf 9150593972437638709312) (lf 5839151123) (lf 5839151123)) (node (lf 679987) (lf 1044925280483049480) (lf 679987) (lf 679987))) (node (node (lf 116558232961156) (lf 128651921014836) (lf 972885277557784644) (lf 116558232961156)) (node (lf 101717107859607) (lf 8486484153190006341676) (lf 101717107859607) (lf 101717107859607)) (node (lf 136354476007624) (lf 1117018059967332438) (lf 136354476007624) (lf 136354476007624)) (node (lf 3187075) (lf 7969660049559096819724) (lf 3187075) (lf 3187075))) (node (node (lf 6375596055) (lf 1117002667811340360) (lf 6375596055) (lf 6375596055)) (node (lf 5570601027) (lf 1008926169741606964) (lf 5570601027) (lf 5570601027)) (node (lf 15772442819) (lf 1103486372377247766) (lf 15772442819) (lf 15772442819)) (node (lf 3391789) (lf 8560181044298291658772) (lf 3391789) (lf 3391789)))) (node (node (node (lf 7158066364012550996100) (lf 3375461) (lf 891800692518862880) (lf 7158066364012550996100)) (node (lf 3288653833) (lf 119852807700504) (lf 3288653833) (lf 3288653833)) (node (lf 127557845983430) (lf 1035944469373550650) (lf 127557845983430) (lf 127557845983430)) (node (lf 109412288167125515646877738) (lf 855765297221763080) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1695883) (lf 125353386082328) (lf 972868784883367974) (lf 1695883)) (node (lf 16040452263) (lf 819749695953223724) (lf 16040452263) (lf 16040452263)) (node (lf 102762974726246480931749908) (lf 1035937872303800392) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 958517) (lf 909823886718533640) (lf 958517) (lf 958517))) (node (node (lf 100065692762246) (lf 1026920779659116598) (lf 100065692762246) (lf 100065692762246)) (node (lf 136352328261814) (lf 954863182198259764) (lf 136352328261814) (lf 136352328261814)) (node (lf 122060489244826) (lf 9150621011627589025888) (lf 122060489244826) (lf 122060489244826)) (node (lf 3326217) (lf 828755799320117260) (lf 3326217) (lf 3326217))) (node (node (lf 53330676293649) (lf 126450683002891) (lf 53330676293649) (lf 53330676293649)) (node (lf 1613893) (lf 900819985864540214) (lf 1613893) (lf 1613893)) (node (lf 1099005867797004484) (lf 1103475378200330276) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3440955) (lf 7969732112650693017622) (lf 3440955) (lf 3440955)))) (node (node (node (lf 882795696851353733) (lf 3309935) (lf 828755800930730020) (lf 882795696851353733)) (node (lf 783720904639398026) (lf 1026930672914726936) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13557596300) (lf 1035953265466703930) (lf 13557596300) (lf 13557596300)) (node (lf 1648378493627121710) (lf 82468740972552) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 3288604689) (lf 94563771711499) (lf 891809488611885104) (lf 3288604689)) (node (lf 11879686289) (lf 1116987273641410604) (lf 11879686289) (lf 11879686289)) (node (lf 103367511432038939215151126) (lf 9150620998433449492552) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577781943) (lf 972881979022753800) (lf 16577781943) (lf 16577781943))) (node (node (lf 10404368998033136959498) (lf 119852807700491) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 96111964126363120197550110) (lf 128649974464564) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1008928926708908190) (lf 134701583253512) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3277077) (lf 828747003763834900) (lf 3277077) (lf 3277077))) (node (node (lf 6644080675) (lf 1035953265466703883) (lf 6644080675) (lf 6644080675)) (node (lf 14295801989) (lf 8486403093894271664182) (lf 14295801989) (lf 14295801989)) (node (lf 108203214755541699262988326) (lf 1103503965637296166) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3195205) (lf 972878684648833046) (lf 3195205) (lf 3195205)))) (node (node (node (lf 221195) (lf 3187075) (lf 7305766427282834440228) (lf 221195)) (node (lf 97318390292645) (lf 136347495612440) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972619) (lf 8486457142587358347328) (lf 14966972619) (lf 14966972619)) (node (lf 16040911023) (lf 882793492458504200) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161191059) (lf 105562444922932) (lf 1044943977549987910) (lf 14161191059)) (node (lf 11363716796102272647188) (lf 8633977040986658373676) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 66526426865737) (lf 8486529211176512684116) (lf 66526426865737) (lf 66526426865737)) (node (lf 1007725) (lf 1044953867785797640) (lf 1007725) (lf 1007725))) (node (node (lf 12684894349) (lf 1026926277217255488) (lf 12684894349) (lf 12684894349)) (node (lf 106115691421873) (lf 1035937872303685684) (lf 106115691421873) (lf 106115691421873)) (node (lf 123709958062240) (lf 1103489670241091596) (lf 123709958062240) (lf 123709958062240)) (node (lf 3244321) (lf 7305703368091958116372) (lf 3244321) (lf 3244321))) (node (node (lf 29140078338083) (lf 94563771711512) (lf 29140078338083) (lf 29140078338083)) (node (lf 1035941177349128326) (lf 8634058111277509328950) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9076870068535266394310) (lf 134705074077790) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3178833) (lf 7453250302382673575962) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1204357) (lf 3473755) (lf 7305703374689027883040) (lf 1204357)) (node (lf 6912663591) (lf 900819985864507416) (lf 6912663591) (lf 6912663591)) (node (lf 57729796874249) (lf 954873077803057210) (lf 57729796874249) (lf 57729796874249)) (node (lf 16712016103) (lf 765688905285599240) (lf 16712016103) (lf 16712016103))) (node (node (lf 647179) (lf 9328558104) (lf 891813892429758502) (lf 647179)) (node (lf 7449468971) (lf 954857684640104492) (lf 7449468971) (lf 7449468971)) (node (lf 14698569923) (lf 8634112159970596012096) (lf 14698569923) (lf 14698569923)) (node (lf 2007251) (lf 891803990382395400) (lf 2007251) (lf 2007251))) (node (node (lf 47830836387863) (lf 136348770959412) (lf 972886377069412422) (lf 47830836387863)) (node (lf 135802505322663) (lf 8486511174787770613804) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232909840411) (lf 8486511200076538052698) (lf 52232909840411) (lf 52232909840411)) (node (lf 3285391) (lf 6051207673089068548108) (lf 3285391) (lf 3285391))) (node (node (lf 12819112095) (lf 1008922874092453972) (lf 12819112095) (lf 12819112095)) (node (lf 6644359235) (lf 1117012562409111604) (lf 6644359235) (lf 6644359235)) (node (lf 59930162520101) (lf 1103500666028621846) (lf 59930162520101) (lf 59930162520101)) (node (lf 3309873) (lf 1071938082557263892) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4630585349) (lf 3506533) (lf 972865486348484640) (lf 4630585349)) (node (lf 7046832165) (lf 128649974464536) (lf 7046832165) (lf 7046832165)) (node (lf 12175328513094792527882) (lf 123151745466426) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 131407411765419) (lf 81369229328392) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1433759) (lf 128649974185995) (lf 8560262118987189125158) (lf 1433759)) (node (lf 35737416622125) (lf 8486322023603420708908) (lf 35737416622125) (lf 35737416622125)) (node (lf 119311307415701) (lf 8412697192288196706376) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023543) (lf 1044931877552914440) (lf 2023543) (lf 2023543))) (node (node (lf 13745439023113) (lf 1053942377423388726) (lf 13745439023113) (lf 13745439023113)) (node (lf 11585104751532957909018) (lf 1026920777309929524) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6241869909) (lf 9150639029324633423974) (lf 6241869909) (lf 6241869909)) (node (lf 3260685) (lf 7969786150348663422988) (lf 3260685) (lf 3260685))) (node (node (lf 87046201075363972919787536) (lf 1035947767908483083) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 11953868501719538221060) (lf 1026920777309962294) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1892455) (lf 1103489671851704356) (lf 1892455) (lf 1892455)) (node (lf 3211583) (lf 7305658333195195957270) (lf 3211583) (lf 3211583)))) (node (node (node (lf 319495) (lf 3391859) (lf 7305703376888051138596) (lf 319495)) (node (lf 1053937981793255562) (lf 116554004594712) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1695823) (lf 1117021358502264890) (lf 1695823) (lf 1695823)) (node (lf 1958123) (lf 738675003700232200) (lf 1958123) (lf 1958123))) (node (node (lf 11879456909) (lf 1026915282100977708) (lf 891817192172601406) (lf 11879456909)) (node (lf 3691421747) (lf 8043645201829859950636) (lf 3691421747) (lf 3691421747)) (node (lf 48934106603593) (lf 1026937269984608340) (lf 48934106603593) (lf 48934106603593)) (node (lf 1693419988264583256) (lf 999906875724562440) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14698143899) (lf 123154631229498) (lf 14698143899) (lf 14698143899)) (node (lf 12953575607) (lf 105558888153140) (lf 12953575607) (lf 12953575607)) (node (lf 53332690018385) (lf 134702925594632) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277079) (lf 720657309608706068) (lf 3277079) (lf 3277079))) (node (node (lf 11208532131) (lf 1053968763756265483) (lf 11208532131) (lf 11208532131)) (node (lf 47834058006599) (lf 8043735279319965663286) (lf 47834058006599) (lf 47834058006599)) (node (lf 128108608643271) (lf 134701583564842) (lf 128108608643271) (lf 128108608643271)) (node (lf 3211591) (lf 8560172038198548529174) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1269899) (lf 3416479) (lf 8560181053094384680996) (lf 1269899)) (node (lf 95119232770189) (lf 1053962166686400536) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040845519) (lf 1008911876090413120) (lf 16040845519) (lf 16040845519)) (node (lf 1949872) (lf 972865486348091400) (lf 1949872) (lf 1949872))) (node (node (lf 12013756563) (lf 116553870114827) (lf 127555697705040) (lf 12013756563)) (node (lf 34638307680279) (lf 8265096202707324796972) (lf 34638307680279) (lf 34638307680279)) (node (lf 53332287234073) (lf 9150621005030519259220) (lf 53332287234073) (lf 53332287234073)) (node (lf 2007229) (lf 5682263784414951669772) (lf 2007229) (lf 2007229))) (node (node (lf 103364831690892) (lf 1035933476740448320) (lf 103364831690892) (lf 103364831690892)) (node (lf 106115557171377) (lf 981901273039798324) (lf 106115557171377) (lf 106115557171377)) (node (lf 7181475939) (lf 1103503963892465676) (lf 7181475939) (lf 7181475939)) (node (lf 3227943) (lf 909828289731313684) (lf 3227943) (lf 3227943))) (node (node (lf 6778429477) (lf 1035922479140667416) (lf 6778429477) (lf 6778429477)) (node (lf 57729259987013) (lf 9150593966940080570422) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266164902) (lf 1103509464806129726) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3342673) (lf 101165405175834) (lf 3342673) (lf 3342673)))))) (node (node (node (node (node (lf 548869) (lf 3490133) (lf 7305649331493499338784) (lf 548869)) (node (lf 125905692565637) (lf 105557411659800) (lf 125905692565637) (lf 125905692565637)) (node (lf 57730333745223) (lf 9150620988537844842550) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274597) (lf 134703462613062) (lf 7047274597) (lf 7047274597))) (node (node (lf 1206973497100812292) (lf 3383707) (lf 8560262117887677497380) (lf 1206973497100812292)) (node (lf 846773498580123812) (lf 1117015860944044056) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1513262256791076880) (lf 8412697187890150195264) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 974931) (lf 792723697592205320) (lf 974931) (lf 974931))) (node (node (lf 29138736029701) (lf 119856096297012) (lf 7305793463174249873470) (lf 29138736029701)) (node (lf 11437512784544503578662) (lf 981879282807259180) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136904298930389) (lf 1053962166686400598) (lf 136904298930389) (lf 136904298930389)) (node (lf 16040845503) (lf 6493920523659648335884) (lf 16040845503) (lf 16040845503))) (node (node (lf 2214846487) (lf 954873081225707592) (lf 2214846487) (lf 2214846487)) (node (lf 869299194305118368) (lf 1117009263874179124) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15504023779) (lf 1103472078591655956) (lf 15504023779) (lf 15504023779)) (node (lf 3457321) (lf 1071957876316946452) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1597575) (lf 3342687) (lf 972878685319921696) (lf 1597575)) (node (lf 1035923583015338118) (lf 1026920777309929496) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119310502125765) (lf 1035937872303685690) (lf 119310502125765) (lf 119310502125765)) (node (lf 136904835899593) (lf 1044912086343319560) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1187979) (lf 105562176487448) (lf 1044936279760633894) (lf 1187979)) (node (lf 11879702695) (lf 1035922479140732972) (lf 11879702695) (lf 11879702695)) (node (lf 51133264076869) (lf 8265096218100487585864) (lf 51133264076869) (lf 51133264076869)) (node (lf 1859795) (lf 792726996127137800) (lf 1859795) (lf 1859795))) (node (node (lf 84022336846697872777953286) (lf 954863185621057590) (lf 999917870841004112) (lf 84022336846697872777953286)) (node (lf 9076653869361651826838) (lf 9150611975841031946284) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584816600607743361050) (lf 9150612001129799385178) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3514795) (lf 6272613637970259607564) (lf 3514795) (lf 3514795))) (node (node (lf 12819095703) (lf 119855827861590) (lf 12819095703) (lf 12819095703)) (node (lf 15235326147) (lf 1035953265466703924) (lf 15235326147) (lf 15235326147)) (node (lf 107598678076773038304280612) (lf 1103509462390210586) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3506485) (lf 720658409120333846) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4630683653) (lf 3457383) (lf 828753601907441700) (lf 4630683653)) (node (lf 1333122667527831560) (lf 981890277923356696) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 15772246211) (lf 1035947767908483130) (lf 15772246211) (lf 15772246211)) (node (lf 129207784521898) (lf 720658405899026440) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1140957193) (lf 94567060111404) (lf 1044936280029069354) (lf 1140957193)) (node (lf 4362477585) (lf 954857684640153644) (lf 4362477585) (lf 4362477585)) (node (lf 52232775721031) (lf 8486511190180933402696) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986798647) (lf 111063023042568) (lf 7986798647) (lf 7986798647))) (node (node (lf 18143619751945) (lf 109960223064122) (lf 18143619751945) (lf 18143619751945)) (node (lf 1548461) (lf 109955995090996) (lf 1548461) (lf 1548461)) (node (lf 52232909938767) (lf 81372115009544) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244303) (lf 6124994653782087483412) (lf 3244303) (lf 3244303))) (node (node (lf 15100813457) (lf 1035951068658057312) (lf 15100813457) (lf 15100813457)) (node (lf 125908377182403) (lf 8043645207327418089526) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029808365639) (lf 1103478676869480486) (lf 61029808365639) (lf 61029808365639)) (node (lf 3375425) (lf 7305703369191469744150) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1677795333) (lf 3375481) (lf 882806693040783396) (lf 1677795333)) (node (lf 26941055082509) (lf 1053958868151468056) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302214727) (lf 8486403099391829803072) (lf 5302214727) (lf 5302214727)) (node (lf 1958095) (lf 891797393312530440) (lf 1958095) (lf 1958095))) (node (node (lf 5570207763) (lf 100059182432263) (lf 107764488208452) (lf 5570207763)) (node (lf 3959840787) (lf 9150449846254446313516) (lf 3959840787) (lf 3959840787)) (node (lf 53332287348761) (lf 8486484175180238897236) (lf 53332287348761) (lf 53332287348761)) (node (lf 1121531563521933528) (lf 1044943972181000200) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10805797005) (lf 128649974464523) (lf 10805797005) (lf 10805797005)) (node (lf 864796144030826654) (lf 1053947873035026484) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 12986944728738600517664) (lf 134705073340424) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3195163) (lf 738671708118220820) (lf 3195163) (lf 3195163))) (node (node (lf 12013854883) (lf 1117021359777448042) (lf 12013854883) (lf 12013854883)) (node (lf 98531217785703672605851654) (lf 981884780365398070) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805324288167) (lf 1103500667773452336) (lf 135805324288167) (lf 135805324288167)) (node (lf 3457353) (lf 1044917583902015510) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 548875) (lf 3424599) (lf 828753601639006240) (lf 548875)) (node (lf 125355399856260) (lf 119852807651352) (lf 125355399856260) (lf 125355399856260)) (node (lf 57729796874309) (lf 105558888153146) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500738633) (lf 134704670638160) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11610988677) (lf 9060171787) (lf 828759099599880230) (lf 11610988677)) (node (lf 1433647) (lf 1053968763756265496) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 8412724209487914467392) (lf 5839167571) (lf 5839167571)) (node (lf 1007667) (lf 90165322481672) (lf 1007667) (lf 1007667))) (node (node (lf 10182981044251920580612) (lf 125351036878859) (lf 7969885260326791331908) (lf 10182981044251920580612)) (node (lf 101717107957927) (lf 1116987273641639980) (lf 101717107957927) (lf 101717107957927)) (node (lf 123159866671304) (lf 1053965465221333078) (lf 123159866671304) (lf 123159866671304)) (node (lf 15973728446) (lf 7305577262904345001996) (lf 15973728446) (lf 15973728446))) (node (node (lf 4228112411) (lf 1026930675263766600) (lf 4228112411) (lf 4228112411)) (node (lf 1597507) (lf 126450683002932) (lf 1597507) (lf 1597507)) (node (lf 15772475619) (lf 1103473178237517846) (lf 15772475619) (lf 15772475619)) (node (lf 3309867) (lf 891794095449096212) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335443) (lf 3514795) (lf 7305793446681575456800) (lf 1335443)) (node (lf 3288653861) (lf 109955995090968) (lf 3288653861) (lf 3288653861)) (node (lf 1044953874296258756) (lf 981901273039798330) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 61030076604459) (lf 747678904554258440) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695889) (lf 119855827861528) (lf 891803991053746214) (lf 1695889)) (node (lf 12819226795) (lf 7084369473998944649260) (lf 12819226795) (lf 12819226795)) (node (lf 102762974726248130400632900) (lf 981894675970048072) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 991349) (lf 1044928579017981960) (lf 991349) (lf 991349))) (node (node (lf 100615985488019) (lf 1008906381149601846) (lf 100615985488019) (lf 100615985488019)) (node (lf 136352328261814) (lf 100059450884148) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610245001371) (lf 8634103170363527299168) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211529) (lf 7969732107153134878732) (lf 3211529) (lf 3211529))) (node (node (lf 35736342749209) (lf 125353386082390) (lf 35736342749209) (lf 35736342749209)) (node (lf 14161633475) (lf 1117019159478976564) (lf 14161633475) (lf 14161633475)) (node (lf 128108474425541) (lf 1103490771094913056) (lf 128108474425541) (lf 128108474425541)) (node (lf 3522871) (lf 6125057705276382412822) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11074183301) (lf 3457387) (lf 8191102056431446442020) (lf 11074183301)) (node (lf 90068884478223274941366282) (lf 109956934729752) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13624713357) (lf 1035951066443415610) (lf 13624713357) (lf 13624713357)) (node (lf 1957999) (lf 101165136265224) (lf 1957999) (lf 1957999))) (node (node (lf 2214731785) (lf 864785690750451723) (lf 1044936280431722544) (lf 2214731785)) (node (lf 12953460911) (lf 1026915279751823404) (lf 12953460911) (lf 12953460911)) (node (lf 52232641372183) (lf 8634103157169387765832) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130743) (lf 127555697704968) (lf 16712130743) (lf 16712130743))) (node (node (lf 10330573015638421438472) (lf 116553870163979) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 35738356244511) (lf 123151745237044) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101321375) (lf 134701180551176) (lf 15101321375) (lf 15101321375)) (node (lf 3178773) (lf 7969669061156398088212) (lf 3178773) (lf 3178773))) (node (node (lf 1335331) (lf 1117015860944044043) (lf 1335331) (lf 1335331)) (node (lf 125908377215173) (lf 900819986804178998) (lf 125908377215173) (lf 125908377215173)) (node (lf 65427854647335) (lf 1103490771497566246) (lf 65427854647335) (lf 65427854647335)) (node (lf 3522881) (lf 882806692101259286) (lf 3522881) (lf 3522881)))) (node (node (node (lf 79791760533807327459983364) (lf 3473785) (lf 999900283352629284) (lf 79791760533807327459983364)) (node (lf 11068532859376786292748) (lf 125351037157400) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 7449731143) (lf 8043735284817523802176) (lf 7449731143) (lf 7449731143)) (node (lf 16040943823) (lf 747685501624123400) (lf 16040943823) (lf 16040943823))) (node (node (lf 10134659219) (lf 3892740107) (lf 108863999836230) (lf 10134659219)) (node (lf 29140480991253) (lf 8265042159511796252716) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332287332425) (lf 8486511196778003169364) (lf 53332287332425) (lf 53332287332425)) (node (lf 1007723) (lf 122052099571720) (lf 1007723) (lf 1007723))) (node (node (lf 12684845197) (lf 900825487650652224) (lf 12684845197) (lf 12684845197)) (node (lf 175926223028256) (lf 981894675969933364) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101313240) (lf 1103473177566429196) (lf 15101313240) (lf 15101313240)) (node (lf 3326235) (lf 747678907372978196) (lf 3326235) (lf 3326235))) (node (node (lf 8338730055520019054755) (lf 864785690750451736) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486430125394151096454) (lf 1116992771199778870) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805726941383) (lf 134703463465030) (lf 135805726941383) (lf 135805726941383)) (node (lf 3244363) (lf 828753601236353050) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359067) (lf 8191102054232423186464) (lf 77978150488493595035746308)) (node (lf 6912532515) (lf 128649974415384) (lf 6912532515) (lf 6912532515)) (node (lf 57729259970569) (lf 1035933474257109050) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257893) (lf 720652908340805640) (lf 15638257893) (lf 15638257893))) (node (node (lf 385041) (lf 94567060045848) (lf 8560081975002093977638) (lf 385041)) (node (lf 7449485359) (lf 94561892728876) (lf 7449485359) (lf 7449485359)) (node (lf 14698586323) (lf 8486529200181396406336) (lf 14698586323) (lf 14698586323)) (node (lf 111830139851395718072385586) (lf 765703198936973320) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1237015) (lf 128652189450292) (lf 999906875724660804) (lf 1237015)) (node (lf 135802102669479) (lf 8634058105779951190060) (lf 135802102669479) (lf 135802102669479)) (node (lf 1117015867454554312) (lf 1117019159478976598) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3195139) (lf 8191020978444014092300) (lf 3195139) (lf 3195139))) (node (node (lf 6375858207) (lf 1117002668079775816) (lf 6375858207) (lf 6375858207)) (node (lf 6644342851) (lf 1026940568519524404) (lf 6644342851) (lf 6644342851)) (node (lf 15772442787) (lf 1103489670912180246) (lf 15772442787) (lf 15772442787)) (node (lf 3440941) (lf 8781541973183208931348) (lf 3440941) (lf 3440941)))) (node (node (node (lf 872488965) (lf 3391845) (lf 7969885240535582031904) (lf 872488965)) (node (lf 7046832167) (lf 123151745237016) (lf 7046832167) (lf 7046832167)) (node (lf 127557845983428) (lf 1053958868151468090) (lf 127557845983428) (lf 127557845983428)) (node (lf 109412288176132714901618730) (lf 882786895388639240) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 1302663) (lf 125351036649483) (lf 999890383050244134) (lf 1302663)) (node (lf 16040583343) (lf 8043600165833586163756) (lf 16040583343) (lf 16040583343)) (node (lf 119311307530437) (lf 1053952271081717832) (lf 119311307530437) (lf 119311307530437)) (node (lf 2040053) (lf 96762392346632) (lf 2040053) (lf 2040053))) (node (node (lf 100066162565254) (lf 1026920777309929483) (lf 100066162565254) (lf 100066162565254)) (node (lf 16644571321) (lf 100061329932340) (lf 16644571321) (lf 16644571321)) (node (lf 122060489179290) (lf 9150639026026098540640) (lf 122060489179290) (lf 122060489179290)) (node (lf 3178765) (lf 7453250294686092181516) (lf 3178765) (lf 3178765))) (node (node (lf 10625612834976808763408) (lf 136348502523990) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 46734143692867) (lf 954863182198292534) (lf 46734143692867) (lf 46734143692867)) (node (lf 1099005867797004452) (lf 1103478676735262756) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3473723) (lf 8560027923010472411158) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1105927) (lf 3342703) (lf 7305676355290286866468) (lf 1105927)) (node (lf 8633859947400709554314) (lf 1035937872303685656) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1654924) (lf 1053967664244621370) (lf 1654924) (lf 1654924)) (node (lf 1648378493358686254) (lf 972859988789870600) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 5436088337) (lf 981879282806915083) (lf 7969885249331675054128) (lf 5436088337)) (node (lf 12953460881) (lf 7379562415175108132908) (lf 12953460881) (lf 12953460881)) (node (lf 103367511405016791359471638) (lf 9150639012831959007304) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2039929) (lf 891820483057057800) (lf 2039929) (lf 2039929))) (node (node (lf 10404369013426501148682) (lf 123151745236999) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 11732417495893935505438) (lf 136347495383092) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1843297) (lf 134701985955848) (lf 1843297) (lf 1843297)) (node (lf 3162391) (lf 6125039689778361270292) (lf 3162391) (lf 3162391))) (node (node (lf 2886000675) (lf 1117018060974129252) (lf 2886000675) (lf 2886000675)) (node (lf 15369543813) (lf 8633977046484216512566) (lf 15369543813) (lf 15369543813)) (node (lf 108203214782563847118569510) (lf 1103512761730449446) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3227973) (lf 999900282413105174) (lf 3227973) (lf 3227973)))) (node (node (node (lf 352267) (lf 3219847) (lf 7453376408669798318116) (lf 352267)) (node (lf 103915728511147) (lf 1008926169741606936) (lf 103915728511147) (lf 103915728511147)) (node (lf 16040714443) (lf 8634031095177303195712) (lf 16040714443) (lf 16040714443)) (node (lf 16040927409) (lf 891800691847462920) (lf 16040927409) (lf 16040927409))) (node (node (lf 10403111059) (lf 109960223064116) (lf 972888582535184458) (lf 10403111059)) (node (lf 1387172460461588500) (lf 9150485875051465343020) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 48933972287513) (lf 8634103163766457532500) (lf 48933972287513) (lf 48933972287513)) (node (lf 1007709) (lf 1071975465952673800) (lf 1007709) (lf 1007709))) (node (node (lf 12684796045) (lf 1026926274868150283) (lf 12684796045) (lf 12684796045)) (node (lf 106115691389105) (lf 1053952271081603124) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101264032) (lf 1103490769752735756) (lf 15101264032) (lf 15101264032)) (node (lf 3277089) (lf 792714903646765076) (lf 3277089) (lf 3277089))) (node (node (lf 55528894275619) (lf 981879282806915096) (lf 55528894275619) (lf 55528894275619)) (node (lf 1646665) (lf 9150566945342316298294) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266394278) (lf 122058139721822) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3211601) (lf 765696604417376282) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1335429) (lf 3490139) (lf 7969786161343779700768) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 954863182198259736) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333745161) (lf 109956934729786) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638257865) (lf 792710503452475400) (lf 15638257865) (lf 15638257865))) (node (node (lf 385055) (lf 100064618266648) (lf 909828290939273254) (lf 385055)) (node (lf 4228243495) (lf 94563771777068) (lf 4228243495) (lf 4228243495)) (node (lf 14698569875) (lf 9150620994035402981440) (lf 14698569875) (lf 14698569875)) (node (lf 2007219) (lf 91264834125832) (lf 2007219) (lf 2007219))) (node (node (lf 47832447000599) (lf 100064618299446) (lf 999907975236288582) (lf 47832447000599)) (node (lf 7010591510958326464662) (lf 8634085127377715462188) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 50033349713947) (lf 8634085152666482901082) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293443) (lf 6272568601973985820684) (lf 3293443) (lf 3293443))) (node (node (lf 14966595743) (lf 1035944471588290644) (lf 14966595743) (lf 14966595743)) (node (lf 6644392003) (lf 1026943867054456884) (lf 6644392003) (lf 6644392003)) (node (lf 59930430971941) (lf 1103503964563554326) (lf 59930430971941) (lf 59930430971941)) (node (lf 3375413) (lf 6125039690877872898070) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1409392645) (lf 3539301) (lf 1044923081460154400) (lf 1409392645)) (node (lf 7046733833) (lf 136347495383064) (lf 7046733833) (lf 7046733833)) (node (lf 99740291233317385788735498) (lf 125351037157434) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 129207851638955) (lf 972858889278226440) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1695903) (lf 136347495104519) (lf 8560289140584953397286) (lf 1695903)) (node (lf 4362477615) (lf 8633895976193365557292) (lf 4362477615) (lf 4362477615)) (node (lf 1098997070630109380) (lf 8486484168583169130568) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 8121147495) (lf 1071953475719790600) (lf 8121147495) (lf 8121147495))) (node (node (lf 48929945346069) (lf 1053942377691824182) (lf 48929945346069) (lf 48929945346069)) (node (lf 11585104751532957843482) (lf 1035927976698888244) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6510321749) (lf 134704670924888) (lf 6510321749) (lf 6510321749)) (node (lf 3293453) (lf 891813890684928012) (lf 3293453) (lf 3293453))) (node (node (lf 12953329823) (lf 1053962168901124186) (lf 12953329823) (lf 12953329823)) (node (lf 11953940559313576148996) (lf 1053942375476838454) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 57731273482311) (lf 1103490771363348516) (lf 57731273482311) (lf 57731273482311)) (node (lf 3277119) (lf 747680006884605974) (lf 3277119) (lf 3277119)))) (node (node (node (lf 581639) (lf 3424627) (lf 7453277329477995986980) (lf 581639)) (node (lf 1417261) (lf 981901273039798296) (lf 1417261) (lf 1417261)) (node (lf 5436465227) (lf 7822320312737077985344) (lf 5436465227) (lf 5436465227)) (node (lf 16040943823) (lf 747682203089190920) (lf 16040943823) (lf 16040943823))) (node (node (lf 11879587985) (lf 1026915282369413164) (lf 104465953325118) (lf 11879587985)) (node (lf 3959857203) (lf 8265006130714777223212) (lf 3959857203) (lf 3959857203)) (node (lf 66526426882133) (lf 1035944469373567060) (lf 66526426882133) (lf 66526426882133)) (node (lf 1693419988130267224) (lf 1044942872669356040) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 14698111123) (lf 125351036928011) (lf 14698111123) (lf 14698111123)) (node (lf 12953575599) (lf 981890277923356724) (lf 12953575599) (lf 12953575599)) (node (lf 53332690018337) (lf 134703328296968) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293463) (lf 7969714097152671875092) (lf 3293463) (lf 3293463))) (node (node (lf 11476967587) (lf 1117019160485757030) (lf 11476967587) (lf 11476967587)) (node (lf 56630687899719) (lf 8265096208204882935862) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805726957799) (lf 1103509463463952426) (lf 135805726957799) (lf 135805726957799)) (node (lf 3227975) (lf 891795194960723990) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1400971) (lf 3441021) (lf 8781541981979301953572) (lf 1400971)) (node (lf 103915460059277) (lf 1117012562409111576) (lf 103915460059277) (lf 103915460059277)) (node (lf 53331750412361) (lf 1026926274868330560) (lf 53331750412361) (lf 53331750412361)) (node (lf 15973810352) (lf 999887084514967560) (lf 15973810352) (lf 15973810352))) (node (node (lf 14161240211) (lf 9060401204) (lf 999917876880851032) (lf 14161240211)) (node (lf 30239992635415) (lf 8412670155297269645356) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769369) (lf 9150639019429028773972) (lf 66526963769369) (lf 66526963769369)) (node (lf 1999036) (lf 5903624713299868942348) (lf 1999036) (lf 1999036))) (node (node (lf 103364428988556) (lf 1053947874981527616) (lf 103364428988556) (lf 103364428988556)) (node (lf 106115557171361) (lf 1008922871206674484) (lf 106115557171361) (lf 106115557171361)) (node (lf 7181492323) (lf 1103509461450686476) (lf 7181492323) (lf 7181492323)) (node (lf 3260711) (lf 101165002522644) (lf 3260711) (lf 3260711))) (node (node (lf 29140078338053) (lf 1053936877918584856) (lf 29140078338053) (lf 29140078338053)) (node (lf 40136939708425) (lf 8486529194683838267446) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870067985174806694) (lf 1103490773510832196) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375445) (lf 972878684917268506) (lf 3375445) (lf 3375445)))))))
set_option maxRecDepth 524288 in
private def p38047 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a768bb85fe82af01d40ab529b80f6020422b5277873249da94cc7f509111fb643b87eca52f01fc15280c2a52b0b54061479d814a1e74094529381ba4a3a226c08108994a460418456a51f018c15380c2a51b1044241528b831e01d4074830124114a262028484a50f0aa433e528581ba116a3a5c0a50e96209442a8656a5070a9c33e527f88be01641cc927ea503016493fc40507cd1d0e044828c8e2b029438a8742a4fb47ec042474d8e9a029293dc4bd0a2d49e602c8141025149de317843ea4eb0be411252738ac2454a3edc7150fb549c639887f8a4df1d0c0525263a4c6029242ec87d10ba1a5a936c557091149ae1698388a4d300dc042526780b200f420b806ea4cb158424452638e921efe42987bea4c347d43b44719802e029438c87168f1f20943c7525f81de497209ac0610269497603081a9026549560c7807524a9495e03080ef24ad1f5e43287d6a4b7082c10781df051149660309257833604ca3f2c7c50fc949561aa81530f8220943b651fba3f60292929c04b04fa49460ef82088e8b1d14052471d8672029438e8152a49f0e0c19b5153814a12248a98742a49b0aac33c524ba4520dc2924c0dd05b1491e3ba81b6a48b0b4c14451f383ba47ca91cc1412471490e03081a70261490602c80c7010a01bc91fc7310e75093619c824c8a4714ec24985430a45477e03191dea47b024c145523b84861e1c43751af85820dc23c2d1af0f091ece43e87b2a47301640678187036e049c8fa87748ae313642b8523785a6082291ac6e5066d48ce244923180e60214917c7fd0f8a1d02916c78f104a1cfa915c0dd05060b62914c86b0f95489e1538224a44b1b6c911c6fb10d221f443d52218f4a1e1e42c8786a43f018407781348e4f1c9c40351df854e477a90ec82b0acd206643e8818a4371b0c36d8307046e0db2435c86d10d548663a580a4900321f440047b18d6a0b7c179472b86da1cac3d8521785be0bc290ac6032279484e35782df067a1ec444388670db5481e35a9206a3cb01840d391e4a40f0b7c9035211857219f23c5c0a50e321e2a907c1d70b9a087a3bec8650ef948360d38313026d482e3ba873190ca1cc209bc061026d482602d80a50f3a04b2903c2f1235a0cf2902c8870f61480e1d1845aa4031ad417891c30db51ce643b8738a2871a5c37d914310b5479e34b91e7106947fe43b878aa3fb029404391fb8e8621d439b47238fca0294391874ca3f31d1c05247df90ca1f7a8fbc79d01491c8639080a4a3eb21943ad479d8eb621943a347218e9245b409342c985921c843ce475790ea1d5a8f9c2b300c60c44112476b90a61daa8f8c1fd1a1547be0c681268ecf21dc3b347f190ea1f6a38ec7670e3321dc3a2400982aa1d9c3b587190e3a1d143f880a5001210ea8f6c77103711dfe05582d88ebb1d74429877ea3d71d5c43a872ca3d31dcc3a8c8770ea1479e443885a842701fc10951638102458a3c0c7210f01212e43e884aa3cb0c4c09851e38f020294390874a84270abc12c420b8416007c109416380fa03dc0b151e180c60acc8efc1dd0449477625e8114a3b701941d083f0a3b30084019820890f321e437d51d780fa058a8eac4790add474e3008678a3a3198c38547af8d760f2425f47298e521eba8d6d1ad0f61473e0f381e90d5946261a29188a39b1adc28486210dcd1c9e3938870a3970d148e4c6bb0dfd471e045845aa38b1afc30486d8a33f467c3d851c390d21e8643e87a08e4b21ac39287cb06d9470615c836c8e2b1c543fa8484a37f1b141ef84d2a37b1b3c35b832b0dd5467635b919c8f8f078c01a472b8e561f1a8ddc1b306dd46e61b78309236f1f1c3d5c8870f5546d63148678a3671594400887d105146c60d989fa8f471e8c1b791af8e4a1f2a8d6c8870f3d46ae17991678df6459c3d146dd8d5e1b728d4c6b70dfd469e08f8308a34b0b7410e830690bf217c34b480390da200a8d1c6cb0e1546863ff8817910e205a8cfc88710cd467630e86e6a337037c16c51998d6e18a43735197839215da8cac4d30ffe202e443880aa3274634356519190da1e8a8c7c2d7059e030a8c6c02f006216628c5c1ed0562095a8c4c1c5011605f28c3c6c909ce047c26a51858d36451a8c1c2af04a946061568256a2ff0f4c228517d88921142415c86b10da20aa2dac6b90b6945ee35984dd091e12ba13dc1df04f609528bcc47922b145de040847307521132203c4071dda100c7714407a2e23bc42038ee0a2eb02ac0578554a2e70d0c37f51718832100477343ed80ca0fb28b7c7e122db214c3ae516b87de17762ee85e50d5945a637d883922cf21b443f41e383c2078c356516580ca11cc1f6516388ea1132000c401000145863728516a2bf19e434082ab22bb11f4061515b81ea12828acc19f0aa9455e22f84868ddb142c37651558d6e1b2c375400188c2001c00084c70aba0f9424187db22a721d43fa51518df60db443d887d0f91453e36184ff0db9453634e914b868e1bfa8a4c69d228f0d1437f51458a421bec40b9143910e21e28a0c2b104b144fe0f28254a27b1abc36d85a7227721a441bc87d106d44e635786c109da1b7289bc6af0c2a13ec36f51358d5e1b0c36e51338932126c01a51318d5e1b7434482f0a25f1bcc172834b067544b629d86f10a86124c290512b843a090a36cc6af0db1) (ReplayFast.packedGroup 6 0x4db6169867ca6d70d249b4c65d0e154d9e16f8340a6cb14248cc536383be095a9b0c07900ee4d6a9afd2230db94d764da86cb13c2139436986bd1276258c03a807705ca0d043da886b0db94d6e2be8634a6b31244293535780f211ac417535580f6036c0615353803a08229a8c3a1084e0fb29a7c33906b5480e901844ca69b013c107534b88f2066429681c70aa94d263ab8736a68f1ae410753458b1e19029a1c03d07fe0f9c950d2a100dd4d060c98301024d4cfe066804301094cf60d38132a56f165c95b533b806203cc07a83f50bd717ac2f786aca67316643565309806e4c2299bc6d30e114cd61d683ab0d594cce03b829b0e391d2603b829b06721d22998c3810dfd4cbe1a382d8a65b199c384532b8552037c1bd82d8a653124429050f9855206741b350ed88ca118487c90ed0bc24c9e21483eea64b118c417532386fa1bfa990c2f9026d4c2e01b841126154c7e20d931d80de4c6e39a87fd09114c6601b8086a62f19bc38451ed8eae47b298ac5890b694c4e0d382a906ee0c4c1b353118cba1912987c53b10b54c3615582d88f1701843c5530ba4de01ba984c737010d4c1e0d58366a60b0a1437f515d83564572981c39107c94c0632f80c2a5ff0d1c14552fd83721dce04387390ee54bee1c88716a5f311e41fa515d856e457297bc47907e54bd63a9873aa5e71d4408752f1a41606e2977c3a125db11e41f652eb8e76021a974c2df06754b9e90b91ad06754b9617887a10f920db2971c56303714b8621483eca5bf17841fa52dd87420fb2245d27109154b6e3728512a5b3133c09652d7905e47b296ac4ab021d4b4e094926102a94b464298654a5774aec1b352cf8eaa1c6a966c3a107e94b2e0128208a5930be41b352c78b7a0fd2962d2bd242d4b0e0f18210a58311ec1d083eea57f034420d927ca57b1c7c3cf52bb856e1c22953c39107cd4a7e1d0842907b14a362d983d8a517069c09b528987420f621d3c3a7074a1ab2940c191105d49f62328484a4f31eac3cf526982e61bfa3bdd2690ef549de0778132a4df1cbc934c739010d499621583f2a48305dc37f5213828247ba907c3f70a290c9e0ba86fe863f0c7c35283268e8f018c3a3400980f20022903c07324f945c63619212a2d701948b5488781b24a22442c467253d093603b824c9107034c946488188c6499243fc07924ed21f614f928a90ef017c907487580e64902203c601080d21b60c392a690cb061c93c486388c24a0242fc07324d12166379920690af013c1044855883645c2376c6b70dd901be02c806e8c6f1bbc31b46358dde18d2319c6ef0c6518c637786308a531bc429445258de21492290c6f10a4116a635885a88b571ac42d5415380ea054a127c077049d055603a815482b301d40ac43e780be0f9a042c073010910f603c843c87cb017c1f243eb80be0faa1f4c05f07d1087e02e821e825b016c096412980b604a2095c05b0255049e02d8126887701e421d408780e6021a17ac6b505e90bce35a82f285ef1ad417b44b38d6612ca25ac6b3096912c635984b085e31ad4178425180ee094221fc079087d1b6e35786da86771bcc19d45278de2149a1a0c6f306810cfe379833e867b1bcc19e46df8d5e1b7a257c6b3095d16b635885ac8b4b1ac42d245a78d62169a428c86d10bd21164368844901f21b4407483990da20e2427c87d10c51e5643e87948ea721943a9482f90ea49ba389c8750e251fae43a88508fa321d43f547cf8fa21f3a3ddc7d10f751ea63e887a88f371f443cd47898fa21e223b1c7d10ec520b6417882c903f20bc40f4813905e204a403c82f100d1fa641787e890932164427484790b2211a3f3c8590fcd20ee42c883a8e3f221c38f4841910e2122413c88710811f163e28856904b1f1441347fd8f8a1ff23ecc7c50fb11616412858490a7209442a482390a6208a40ac85310291dde42987768e2f21dc38b47d590ee1f5237dc8850df521ee44186fa90c721ec37d486191021bea42dc87f0df51a5e43186969067218434b471f90b61a5a2c2c8330b09005e38f80168e371c6c00b47178e2e005a389c713002d0d5619c818f05360d528f7c0e900b647ba93ac18524e9489e0319226a42f1ad490b45238de2148a8e6c6cd2399462e03f918aa30301fc8c0518380fe460a13dc07f04f516de35c85b6844b018c112422d80c608b2114c0630451089e03182268457018c115425d80fe097212ac07f04a9095e03f825684b301fc12c513f80fe44fa12dc07f04b51b9e35b86e689831aec26043ef80ca0fba09cc061027104ce03081328b771ae42dd45b98d7216e2262c6bb098912fe35d84be89871aec26146e98d6e1ba2375c6b70dd50fc603283f087e701941f9519d8d9a46728b2c3a922c94ae60a681b8a4eb01d493a52b78b2a00d295ac7a50f3321643cc52b386860a1a958c19b026d04c6030819b0261498e3fa84868a8f151c931835a87eb01941fa52af8dca1452956c65d0e1d1f0641287c08fe71f143f952ab8e6e1d9643a8764a55301cc065826700820212953c0e30276049a8a0c56309051e2e0cd80c28e931e2c128451f80fe450228dc51f0a36450a052c749014949d607281528eb7123c8a1475590a61d523a3c059014a01643a388650eb649d409352a580ee4822951c5e90cf14a863f8872ca53f016403c872324fd)) (q (ReplayFast.packedGroup 6 0x52ae1d886aca9530a6410f54a7832604b2969c18d01d204ec9694791849e1e443e28652a89f513c32954a58366528e4bd86dea9430d1c0be949f830203c48eb549da406115aa4dc8410f3d52660a8833c921b07ec0fc890ca92f018c113802b0185525643488370b49524e33194918da21c229cec6bf0db1202628487ae89670ee440484b30d221a542d5945305e52026402880910761ea49ce548f877252362be85a4a8771a1c344943aa9171b4c1ae870ca913112422c461b8b0e186aa43c347290b024c14451678d6a459aa41ce9b21360ffc84e5481907e1e24121547f843a429aa3ec85b23220bc230dc61b0b6951ee1a491d18da24742a3cc2671e6951de0fd85ac8a6f020403e8536a8d70a64417401b80f600a400d807d286a51aaa3ac6290dd151ce0818178a7934f242b3546fa39651ba419c83328e3201c257546f868a51b603d8029003601f4a35c11502fd51a61009216a8cf155495654658aaa1c3aa31c65b0cf5518632783490e15517e43487a10f615176179945b8f5221cc36e54598c9e1c2aa2bc07b003601fc015820f051551562d3945390761e92a28c2dd05e5510e1a2807b00fa510aa27c853243151361bf86fea2cf459c90b544b8d721bfaa24c8690f42485aa23c57d0b4d5116040807d0a9614daa21c1c902f95106279943f892212c2a1ac08100fa50d28d3c6c9234d50f624784e1096150ee258943985e650de3d48808a86b125c29c5433803600ac10445db8bb61ab2922c343248950c642487b6a85f0a2ca16c01b0056083a4d0c9a10c6550ae18494298e521b6a922c07b00fe4912a13c6f3109d5096040807f262150263799408a8431b0ca1054238f661eb2a0bc7a9282d508618486dd0e531ca4439541f85be46aa91fc03700de48fc42f541da4f20c228dcc6c305ca0d2c8dc49dd93ba216a9cad395095d506e32e867ca83320dc427868b0b4d505e43986daa82b1c8c1f25413855a07941135411a4ce503e8f58126a81b0a9ca01540b8d0a1a4426954098c96092c43c92050675501e0f581ed0d59501603b82912431500e0ee8226a80301740e88712a64f0e8499353ff81be0e0c16c53fd8b9a0fa29fdc0e90f394fe603c8469105d4fde12090a6a7eb0a7c0cb91f8a7e703440699060a7e3037c9f7c19d01854fb606f93eb833e030a9f4c47b07e54f9e152827527cb077c12a53e386f60d9a9f0c0e9031a016c3a291f924121c5c3be83e1043d44c63e487cb0f4221ac89853dfa2761b6a9eec57d0b554f6e357922322694a8695083e4a7b33c540a28efa8dd70cb437553d781b63c4a9eac51d08754f4e0278114a7a306340748152a79f0aa41b353cd85520b629e5d27109094f26416887aa5ab011c96a53c78c5e19529e2c07f055e030a9e1c0e301d23bf29e0c0fd23ad1e7602d879ca4c306340a9926102514aae9558084a77f014c9dec5b3041d4eee0298034a7731b5435653a388e64e8a8fbc18723ee04aa9dbc1a3055e0d9a9dad1910f954ece0498180a76315ec2d353af891e136c25853ad904e20d29d5c3c909894ea624b87aea74f125c25f53a58a0e4e429d1c3a907dd4e8631186e6a73f20e4426539d85ea1a4c2d5539b8d6e452a9ccc6e70d4216da9cbc2dd0f520bc29cac80710f54e4e29d8566a723125c26053618c924d829c7c49709854e3631285b4a7170f3c262538981be15bc0cf915e8f2721043c95387889214e29c2c3d30b714e0e3da91910f614e062c48640a6ff1124299537d876a12fa9b8c3cf0b694dbe2c68034a6b321c436e529580ea01e44b184911036277640184b093ab0f2c22d49c990d21b724dac113098523862c6858b00692086278881d895e15c61da845a84f7277413d89c9104226d42a6854f0ae220743cc889500e201cc03b86790cfa0ae44ea89e104de23824f0c2cd2529275644a80710ae2206c435935913c2188c8d189d50552193406182d511c14d6630086c10db5208641089dd8cba4d644ee48218ae220843dd870f06924dba9acc571103a212441087bb00ea01e403b864f0c6e1a4c9b849bda6f21c222b8c27b139226f444a80710ae24de438749638a7a4d622b8c34904f627244de889500e201d403b896326f21c2434c8571067d4de6334866726e724ec2b9535d8cd2030a4bdd22906dd24ee0e381c10185244e0d685728ae31b2c4f089130f661f242b889dd0dde1b4c49d807506921c0c8b886010dfe19ec1a282b906da25ea2b8c6cb13c21b4c35e86a104f627244de865d255a1bfc3218349068a0abc9b783670f6a070443585710db926f603a80790a82152c4de89b50a53124c2944d7989be4d7a4d0c84910c114961a4836e84f7258c9b986f926ba01d403c807300ee09ec4ea86490c9a2774470865d068e024c384870b0dfe35e42a0834908920cfc4de87b9103e149213dc27b13424dcc37c807500f201dc35c86ff068e244c47082df0c960d044ee87b90b12197440f864126b211244de427ba6e64d7435d86ff068e2384326864b13aa27741e985890cba16e43858643055e09ea9b9c07500e601dc9b9853f13421aec37f8347122623844b182df06824de43db5373a6e6258a9bdc6fb0d061b729bcc79903f209c29bbc5890b6d4dce9b986f300ea01dc489887905be48141a05375a4461b629b9c6b512254dc61a08962a6df01d403b833f12c5) (q (ReplayFast.packedGroup 6 0xfdc0138019080a0fe4a904723aa263b1208dd5350c5222a446695350dca542c05b80a900c601840118019039a53fc081811b063e04541a48509128e25bc86588f70f461ec208dd5350c5202dca8580a9039a2334a9a86e511760194031806100ae224486589252046403c7398fa32052118418080d30236047c8108707205a0a8439193fcaa87019476284031d9d55060328e43080638e2a9fc53f0acd54f603280611cb6100c729553b80ca3a042018e76aa7301b4306953787be3b9aa9ad50b0d6e02e405486812a67452c16c55318dca1adc9918680a8ef1934a3b552f891e46faa96c4050822188c1ec90e4aa435484761551580ca545420284111f1154560328e3907f238daa7fc06129fd544e202841121c924e61808938a9931b3c19586e8a0171b2c3744935880a100c77c48cd919a236636586e6919b236446688a90c4624d2466d4c9237a54543138621126a2334a894935a99224d4a8a8063003200948aa820f20164054826838304764252805c231046a402c1c19062aa47188446654c9a99253661969154a99324d446c95150d9e1b9ca6486291151532605b80a9039a0064012901504625324805493591b2545405b80a922aa1b2c3738935039a39f431490ca926b46f40318ea100c2395c00c802529b2083c748822f1d720ddc76a830111d207f449a48d9aa2a22ec0318019004a455436586e711b2548c7508623041e3a441178eb906ee54ae33b91a2aa4746f40328063080a42c4036952a91b301940318019004a23642029523216123661fb80651dc623648ce94de91b302dc05481cd1cfa019477188d907be54b48ce89c6aa5b06cc8ce8978aa574674466552980ca3bcc2029122aa4f019403084051fc2050481b5525891e12baa91c6230462083c83d52e585ba4b92a90c62307b14d0e1c8934292eb23c40fe8974a12301940318e9d2093412411d9090a1270194031840108363a72825c0631d3e412c11d9092aa3f4af417854d98c32189ca6c551d843a2442a8dc22f04623ae2a87d45305e14e860328ef70b9a3b8a45dc8bb2a1e54543658eed003200949d082310dce532484053a1a742544aa87c6cb11764e84a8580b70152073445d8019004a083ca879515201608c4776500b80c23ed67da8e910282402aa8cce2d027e3922a8bce4d027e38c2a8ac6cb23325432a87c019004a083c80a8faf2a1e139c48481fd1389405603180611d423f040a09014aa27226c0318019004a083c45a81fd2099544603180612a22392c0a58f46aa23018c0a2813f1c5d3ebe03180611f5d543e00c8025041e018c03088ad11fe26bc0fe8faf9d0605147d7550daa1a543c4d584fd1311543e27384eb1319543645888a909c622b2a85c6b7228d5426497821d138d2336466889eaa0f01940308ef31cb2132c77255059366087449455039d96050c72754ffa9fa53fc71980612a0304ec72754ff80c239cca7ed4fd0282051c7a454fd9eb204f47d1475d843e1d7409654fb9caa04ec71e54f98046006408a4fd3827a3f4aa7bc0b7015253d61a281cca9e7018472c8e7f02763902a77c0b70152451c0e654eb8d9e1ba2a72c22f1d79538e1a3809305194ece1a393b2a3671e8417950cb931a22a40d9896ea0a705040a38f4c91b326ac0d989729177432c37291b311760cac36588d900c6006401294e3041e0824a6890531de23a7c11b82d31d6d414e031806100da24944c9821d21723efc120814121260e0ca7248d98d96018c00c80251152227ca7194ef041e53c4a6890b9119b087445c48bb8d6e02e40548019004a53ac46688d90dfe226c1a382d90412225c12a88a10cf60b040fc90530cba092c45d54f180ca018c2058239215d53be03280631dc23bc474f85c50c2622e4a76d4d1116923660d9898d00da02e40548019004a1bfc484834705b2082446c82c103f23a1a466c96f114e01b405c80a900c6006401286ff11e20d1c16c8209119a07e47418e95046e3a1aa75c0b701520734a7254e98692468a8d9d0cb0dca136428491b2921b09d416c48dd9136485c45048c7921a231c0fc81fd11b925364a688ed021222827abc0631ec63d5c11c8e2aa46f50dc3d851b3816e02a40328023003210cc1da92370656073408a94e5236622ac4cd81b312e146ce03091b3121253a445851b38a7e53ac456848f236612baa75c061036623c4a74c1091e9a050471e54e580c639ec8098239207d48dea7186810032009491b832ca9c7018ca7194e529cf412c11c8e8ea9cb018c119823f1d3d538e0318ef1217208c484250cb8d961ba431486cb0dd2187431190caa9c301940308fd11d8a050481150cb816e02a403290ef21960734a6b94df917222a41ef88aca1973b2403190a10032009411a8231219641ac169820ca9bb018c74d908f0476411aa6dc2350462416aa6cc925043a264aa6bc0611fa63b240a09024a9ab019403186630bf9534e1188ef0a9a3019403194cf8b0e17eaa66c0651d8a08c483454cb8032009410754c98c46083aa63c06300c20d7418f54c582124ebaa61c7330fc210141f2800700dd46de8db836ea9831a9c35581eea97f068409954bd88760ef43eb87eea97711ec1f754b98bd2500aa5bc0bf015e0732a5ac0e502a952ce369870a8a5b14b48eb54b1a39e0892a57c51d02b10d6e0cb82a306b552b60c680e90259) (ReplayFast.packedGroup 6 0x53e428388ad11821b0444d88a11c8b516c3d84e41a04a10148114e2fa05e10148184d43897a53e249cc023003247740328061127210148888fd90ada552a49cd1171fb615b40a090308b9f40842e745fd8c2e0f622e7c5cf0bfa03ac49c84050812390477b89c71c5e3b1a49cc5fd0236273449c8ec7138e18246a18ef4927339142e785fd0236273403086011a863bcc72b8edd1dee271c4d584d112721b64300806500c621a441b89cb1ecf198c2ff4ef787be26aa722d4f901d539061ff89d7880a44522e7c5fd0236273403285cf13ae266c27a8ef71c6b3b8c88784112239275e81085cf017602dc0328d4322464fec25f45cf8bfa046c4e680eb00ca00944eb84bd07a6224c4e2860f1a8644942e78ee293af046c4e68065004a266c27a8e3513ae224a71ac3f724f538be03180252acd350e2fe811b1a862732716c8690f4251426a3c3012211350e27489aa93af3b8c0ed85cfa69a08c42e7489380ca018c8589093215d173e83d841b20f1076e0ed841b083a44920edd11d083e4482075c1db01d6019471c85fd0b9d076e07580651c723e3c20e841b082254541fb80651c7201847a58f931f2215b47ad81411f2a3dec37280631eda230428983d3115a22d436086d910d2219c41b880b281608c42d440eb81d610142058f9b01d60ffc20281db1f15173e03688b083b75574aa78f6681d739042fe83f701d6046ca8685151c7d03ae0318e2f00c238a471980572ae638ac0c395771c7e38f4a8a954108c2100c1fc80d70dca03ac1ef84cd09a2076c17f81d9073701cc03c8e13089e38ea17fc0631c5e0a841498e450cee38c20ecc187014a48643bb878103b1076e71f8e330dca351c0318e2f1a8607440ed80ed1c5a20d443385b30b521b644eb41d9830e087c17c811f066a0da40de40ed83b6076438f40eb9a8e018c71780611c52350c02b8893136e0bfc1cd829f060247e490487df002603ac07683eb0b9e172cabd439b9c6a391217fc5cd054247e43ef83eb00260e741cd9209060a0bfcabdc6d92af31c7c4335577828655d626588acaae715b4aadce3f080238f271ac7071c69556639386d893970ed42bc85af0b1e27144e586490b4917f62ab85fd02365564aad920f1c7d55c63f087df22da47e40058128aab7155caad55598aae5562ab7c3fd1db1556eaad811b29f21aeca9f555b8bfa556c00c80251ab23a2437f8347041153b62be86490b4d471646086dd238a1b7c35e88b90c02183ca76555b8bfa556aab6c5870b6d274e304860f13a54cbe1be80b901524cbaa72d4e51d4955ae36f84250fd31fa44384edd817602dc25f84970aaa3bcc1fd8edcaab7549c7648d630236556c75b95698dfe0df419b555b80c608bc74f553f8dfe0d1419b45fda04254fc20483ff2ab617f4a938063004a4454ab3d565269b16cc9a65565a10208c485a553f823654fca9380652239435e11a90d6aab73b1caad556387fe4462ab0c23521b1556e2fe83f700ca556cab0841f082e558cab28e0929de40daab2c11b00ca49ec6ff94ef205d558e20b83f702360194030956524f63f640a09562aacb107c0328063047242c2ab1c8c10c1222e2ab0c3f7023654fc032811b0a2a4492aadc3f702360ffc20584092ab6145488d555b8812046c1fb85fd24f6102ca9391288bfb549caad85fd08163e6aaafc7a105ed17f6aad806500c63db411c8f948bf317f435085f8aab7549caad80651f1d556ea9383ff1f16556c1e9955d29963d9aaaec06304623dbaaadc3f707fe3e2c0318f6f251a08c47b35559823654faaabc6bb29dd555611a90ccaaa743bcaa8c3ff21cd4a3601380192519553e2d994caaa5b14bc22b55298a5e113c0bc5527aa4e54b4208841d083611fc1fb811b017602dc03280610a2a54a47f08f910aaa04f49c888c1115a22ac36f853f0e4e45eaa93d52d083611fc1fb811b00ca549ca7b85151c121bfaaa6c6950d12134aa93c1032a5a107420d847f07ee046c28a9527118222b436086df10d2219c3d0880b11360bcc34a84d2aa970504817554980ca01847d2813d1eb5551e2248640aa8b0a1416c552d823654b4a9fc4fb09c626daa9ac06300ca3a74150829f1dd21c1c76944818a5e1202a96c06508fe408477154d58126116a9fdc4970aa94e861bc81cc9def0fdc08d850c88ff046c23f8403080a10049078ef49d8f1b44a6a447f87f2101420083f708fe3b1c76d4961873210ea23fc3f702362584286847e912b06349fd4481816e008c8eb447f804e00641fb896107b216cc30b84050806100423f8481023654a474880631d42018472b89392a5a1c1c9d0899f112a277c77b86df030e21c4416953eaa5b018c750870b0cee08bc75c4961880a100423f8481017602e405b806300c2009435d90212a52395c750855527221bfc0b68e6900ea063477b865d0cc61c1c12e8ed51d5a21f419c83df12c13bde0318ea100ae3bdc9d082a10e9524e60318ea100c2395c36987010da21c149d089391da9548643494cd8f420bc297ac1fd242d40b6a2f86dea0430fdc763c11b0a29233605b80a9039a53fa45dc08725ea043a448c07300f238842278ec6823702dc05488bb119a542ca9a86e502360fdc44881cd204210141fc8ec3097a53fc30e94dea0431b940328063213a188ca6594cc91230fdc032802700322244a968ec49123)))) (q (q (ReplayFast.packedGroup 6 0x43bc8578fdf01c63e241b483771a8e48e27c4c103017202a47add3b305b13b960a78345068e02e40548ee49dd354b48eb48138d82134c40993589dcb0b643a88e509da701840328d990dfd3aae03280631b9e1bfa728d10f00ca4244711c23120b91d4600c92ca829f01940758ec50ea2388c73b814f1dc2155c03280611ca604ec6b080d71ca21bfa73ac5612a4d399e01f80c9010d388e0328d6129de01947118ee300c2394c2b68ee5032a3aaa711c06500c2394c09f88ac8ea303ac03280611ca6038c0318e9d1d8a053c7708f5b1dc604fc26484dd1dca15dc73a8e671da64d043ac875100ca018472980e302ea043c01f8e229ccf3e241bf806500c2394c07180b9016e015c0b48e6700ea0d9c17c95350e0e3ba423281750e4203347114f8d821e1da63a987689f1301940308e53031a05a47334f5b80ca053c07580611ca63d6c09d811d1cee3aae0328ee10ada3b9423180631d3a358405c8057004a1bfc0ba83471c460954039803f019a021c7558f6da8d61cda7adc0651dc2053c2ab80631d3a018472980b900ae00944448f5b0ada3b940ca84631cea05d41a38e2304aa033475582991fb13d6e0328ee1029e155c76280eb1cee035c7288e7580ca358437f4e5180ca0184729818701c6018c74e80b9016e015c0dc877523ea21b49a082f922123b4a45dc03f019222ea0a7c14f01d5351635384c290af0f4c7ad47e98db21fa4210414f80ca01847298d6107ee5434771851502363b840a794ef1ced053e09d8561116103ae42b814f00ca39440a7885701d6351271bc0651cea39ec1fc8e769a8b01944498ed71dc2103c773489392263b7c1fc8ef081d7224c7b68857029e01940758d451c6e39dc9348e389c770a4c7ec4e379a8a38ec71b92691ce938ee1fc8d451c7649a473d4f6f80ca39467628ec307f23b2271ec0611ca20fe472a4913880655ba075c91301d538eea8a8e3c9a8b008c00c86bb022a351242bc06500c638ec7b7841110ae42ba7bbd1490985215e7b78417082238ec0a7889300ca43bc7c79093224244443728025066e45cc42b4f6f9c76053c44980eb00ca43947c48dff1ede244c934902e922715044894f6f80ca443420e91131edb1b949074f5b8b0e16d27a6c86f0dbd38ee03680eb1126053c1ff840b1c763d2e26788ac9c7701847e78fdd0dca01846cb953e9c630fdc30b806d29bd053e4498023003247740a74e2b8dbe26da6a1cf0305ff08d4783414f829e03ac6a1846d1f220fdc49c806300c238f42058f9b1e9a3dbc0ca82ff1e260e6c11a8f76873702e40549323260a0b6217fc3f7127200dc06382ff1eee4c8c0318f6f017202a402b82d90cee097c7ce82a1240d0bfe03182351edd053e0758d4308da3e4444983f7080a100c721814f07a60bfc2ab916085ff0e6c17f80611c52065405c80a900ae3f6406b80d91c5638c41c182d90ec70d1ca25414f9a8610147c88403112603ac0308e29099e11b47a58e4305fe1b940308e29032a015c0a78e2b01ae121c3fa93f9105e38ec039844f1c25053e26c81ad115a26dc0a7876310e61b7a7a5c02700320fdc1ec8d43080a03ac05b80a90aae158471591cb0399350e1fb893901d601946a18f8f1e96155c2b094ef1eb53d2e0328e39083a3e547b680611e96065423180d300ae3e347ec4f758ffa121a7b6c06300ca3db414982a11eea19dc7cb4f8d80ca01cc03c8f0f089e3e326a1cd4311254cbe125912ea4f71ea417b511f84623d9286bce331ef610147bf4f9191263e446a18f7e9f233e4444984051a8638ca7c8c89300ca350c7bd4f8b8d821b72449c0eb00c600947c58f911126435c2e7911f1d723bb475083f91db64d341178e90a23f15041fb856f2a19435e032854100c23b847718e530aba13242b789aa9127019488f889321ae106c86ac23521a9435e03290d71125447e0318409080a42d411a90daa22f1b6c8e182f2a2130dcc1b34f999aca1bfa7c8c06522123e647c8841b1f1d3e6620484051f314426032955b1c713e2e7c5932f2063019481891090812101487d5109a1e2106c87745cf80ca0ff420385cf08023bc27c5c3f700ca1bfc49c8f8b212610141ff84092229424e70384111bfd0ff620483fc8b9f01942038ef487fb1014205912881d7442484980eb0b9e0ff488b81730aed4476a2985aca22f0fdc1ff84090dfe380e49c8e02a12703ac2e783fd2212019401281db1126424c20a841b221a4d34888c23120f1424e0328e092125443e15c8235212144261fe85cf01d644240328d61212544268848d65212544262008d63212749a42bb503180ca3b1476584011d913e2e0328d651ac20fec6af4ef780c60a4c1488e969dbb02e4012825f04aa3b7470c82611c393b7613182671d0924e601380190d761ae41ec43fd81d624e476e83fd1f160fe477b5021830e118402b8fd9905e498a77bcef71a863b0a77bc023003247747c98ef71dbd3e4e01180190d7604527c5c0eb12723b741fe8d631d923bc477bc6e52a7d0ff620183fd1a863b6276ec93901d601947708edd081e350c76b4ef38a7a50fa76ec93900ca3b1477386e500ca3b140328d612a7d24e626c85cf01d6019403180611272104420b83ff29f2141c88f90af1fbe15b481a8141118222b436086d910d2219c3d0880b2a9a08c417a889a927303ac2e7893909b2) (q (ReplayFast.packedGroup 6 0x1b5473d837f06612446013801907b22444a6886e30a2524460318ef11222171474f4911933e042448844818a0e046c26783d3135e184c77843dd81d604ec1edc14f07ee3b1ca6f41d987ee03ac240813b1cea222406b8187029e100c2028939043202e4031839b03b2389c752844f1dd60f7475e83db264601149158e9487bb0a4c76a43db829e0e64202840300c63a94075813b030e035c73a839b1c4e222423080e3043202e475e932324563a54a009262873700fc97e41d981d6120409d830504321b9446086af07ee39d444480d7030e053c2018461080a24e426c80e300ae22b41ef83db09a2133436c886f10ce21cc3c387cf126a0764022839b07ba50047348771053e0db40de43dd80c63d2c70d439b87ee04ec49c80b900c600941178e1b07ba1bfc77b827f04a9076603180571d0638646a8839b01da3a1c14981d8926b222402b81f1048e38ec1224481829e10141fb83050432120444592af2a75222ea7b89390dfd1206240814f080610141fb8939060a0864075893511160c9c713488b9272553c372846100c61bfcab4837f064e0d1c0b48e1b1c32387c1988edd1c2a01140e880d905260be444593e0926b1014a9d8935008a38ba49ac4051c2e113c73c839907ee24e4a9d86e508c2038c49a8e25a2fe144a49ac079073639c406c8557090e1bfc3fb94cb1c491206948830501d6053c10c8eaf080a0fdc49c806309020f4c37f94f71cde54ec3729569299639c41178e6c890303ac0a78219060a3abc066803f080a0fdc49c80e30a0e1204a9d856d126a133c7354481860a03ac0a782191d5e141c066803f080a0fdc49c80e300c61204aa7856d1cd655a42678ebb1d4608bc749448181d6020c2b9848128e53abe01f83f725b63aba735c56d0dfe0dfc0b4808706621cec17c91f5295a04b40ca8e6a9d5f0fdc49c84051eb60334039840308c202e40318057004a54ec752856d0dfe24d40ca8347010e095439b946b1d5d3d6e1fb85170dca53bca9d4f4b87363a621eec18701c6015c1ee81b89dab035c8104ead8e4a1b7a755c1b91eea1de2734c0d7030e11841ee8721037a0c041b64e2faa9e39b2712c06300ae1fb438b843d0c5a389471781d703a63a0a717c0631d2e07447424e258172009413f82569c07061c06a879c9c0308242dc43dd8eea1dc48fa882f07ba04a24e5c3ff080a102c03280631c5e404c81f954f046240222e7c9391c010c161fb85cf029e0c14202840907fe018c7018219017215dc4e590db0dfe4ffc14095649397018c11a90b48b9f053c182840508120ffc88a8063216a173c075810307ee02ec05b89cb099e449c2aa9391251a08c484049cb81d60c1409e88ac88ff4bcc3ac430581d60c140a7813f2ae90c1623f83051cfa3bb473a857711610c1610c814f1dda03ac071847f08c20c140318ea100ae0e0c1bc8eb91daa0a4c06c83010326222439047cd905a1f32448c6a30d560ca223fc0eb043204ec73e8d65289a053c075813b1cfa3bb4182cf9908c2018c75080e3017202dc02b802502ea05a41a38e251cd20954039803f019a0634756829903ae4ccc9f092c91da908660758219060a11fc09e813f1d9511fe182814f00c2393c2048fd4860b03ac10c814f00c20c1472784051fa50c160758219027a3dbc182821901d604f46ac810329fe053c764846108fe23342b68ecd032a224437f80631d3602e402b802502ea0d1c7108255019a021c7b68ea888ff11fc10c80eb02060724a7f447f843203ac08194ff29ee04f46ac86fe860b0864075813d1ab2040ca7f803f064e388210cceab00c2393c0a78f4b04323aac0a78ec907f23b0caa18403206213640318e9b00ca0184766856d08fe0c14497831f0e0e1c1476883250b9a1aa42ff89c6860b046c4e68ecd00c2393c0318e9b00ca0c041828ec10db221a43838705106e3b442e689c7139617fa10cceab1d92053c23080eb00c2393c02b8e731112061c06b8e751eb647d443692d700c6086474d4f5b80c2393c0c3877503713ca60b486fe9d57053c205840500ca018caa990a121fa08c4aa7906a9ca3062c0dc4d47832a133c094414f80ca053c6a38e512a2643ba728c14f00ca351c031909d1ca208e487a4e5180ca351c0a78063213a00640128231277a41a26a3cf29029e351c7558f5b2a9e39427c4c195024d3d6e755806500c63d6cab090b29eb71074a784f29829e01946a390931dcb0c9c22d4eab87ee0194755893921253b4e7698411082e4482769d10d083a444a755c0b91b5f1bfc1a393fe9a8f053c07580651a8e408c755901d1da601946d7839a9da7019401c8f29018e4bac03280611f4a038c03190110206552401c83f70ea608c40878239200e128c81d928d205e104481a4eab9a8e053c0318065046a40426a3c14f00ca018c0308d471d56061c7de82351f8d3aae0a7806500c63aac86a90ae9d57053c0758147019e00e41fb806500c60184208841d1cea06e43ba87531ca23b4c11a8fbd21563aac8594ed380ca018486890d91f8e3aae94680e30946043a6a3cee500ca351c6f786fe9a8f03ac08180b90152351c1bb8f5a9ceb155c73a4d4787ee03ac0a78d47082210747728eab1da6038c7c783691f113e3e0a380cf007201940c39239036e0c043ba8231220e442c3a99075021e128c9464d47829e03ac032806300c2) (ReplayFast.packedGroup 6 0x4e72848d43b212152be26f8b8aa95b0d241b654a98b0e185c2db54a583fa4ec2a4ac6030db5523e369870ca107420c25a520f8c3a483aa3fc6b526bd4d369a68d30a8e712442478d02a8d71bbc2be864928b745a42d3544d85ba5482a20c4e914a950fe13b867ca83f0ff436e540b822200d29fec54327914fee9fa8cc50a022a029fac4fb09fe2952415c56710561b624dac3d513694df626c937ca7e31abc3588baaa7c30d2c888499581d626524b7c0eb12dd4f7635786b5123140c63609030a75f1b148a147cd8f9a0dc29b3c15126cd208627888210dbd4d6e01791d6a6b3040c179533382120bca013c0272665492e92586dca69f19249ad534d89b6345299dc3371b714cde018802102294cce05d844ca6170ec4226482190d22004410530593c219f297ec6ef0afe1afc42e928ca5e71bcc35a941ea57311dc15892b8a5d71b442ff52db8e1a1b4c5a052cb83da077c2db52c98c9e39e295cc25d00661132957c4df1a1d4a561e5861aa1231b7443487a110024242948d5210dbd4a3643486daa50721a436f52618c32161c90752238dca39ca907c6cd0be947de8c882f6a3db1e7c17850ab89e642aa1fed55f10d1076e0ed83fca34312444b191a1095d47ae9da8370a3cb036438a51dd8042083a8e2c6990dfd46b623b867ca317009405c825ca3034d9c8d69216a2ff188c2db5171877245ea8b0c6290d01453e285856ea2830f2c2dc513f80a6116a893c3cd08b5444e3d482f29c5b38b489a511192f644d2887c625079610ca885c6af0d662e1a884c1990185441e1eb845aa1cb016c8fb50db81d623da86cc4ef09e2334286acf7f1eb215847c150d3a86e0bda4c3c0eb130d43460f282ad04b942de365870ca15b13bc27884db197142ae27784db149d424e2728a5ca12312c4841c69505e541d691186dea0bf1bcc3778b54a09313bc2788b78a06313949af502f89e213cc50c502389fe52923a4c18f0e91408637991709c4f034c7134893819e224a182c60306090e6e064839aa03b034ca6150098c1651fa803c05d27e93f7e06792b89fb70a6c9a74fd388f64cea443c465110d2216069888490ab1b0442a4fcf8a7e5312489c40b12253f2629e94409f8f0644a574fbf8c92523a7cec46f27f93e6e06680869f330aa49f84f9781d249827c8c0cd2615093614d824c9103035c440487f88ce21fa43bc29d10ed21d601b88749c6f079c71b4e2380a6388a4e9c45f13a53e3e32493dc9eeb03dca5f4f6f8a7e4eba7b6c53d252921b602d886c90bf031c42f4f678d5e453a296c1a50a593d6e31d918a9e970ab489f4eb580ea01dc9b34e8d9d6a3a3411a905e9d6b08bc1188eb49def11e49a84eef840209c2775c5050add3b760e485729dab07741124ebb821250f2757c6c10db13a961ae94b29cf30d24a594e758c0e07ec32693b09cd70a9c1154e698c0e07ec3268245276220dc3c14e49805e00741074e3d81ba551271dc22b056a4a0a71bc30f045138c60ee82289c5f47ac0374e2b83ae52a242ac4df091e135a203c4051da5076e0ed840687fb076c77888551de9076e1fe81da8a5b03fc2964e2788364502711c2750b66385e0ef820c9c2b125c29a4d518b2600d24e9c3930875272e2f094ba933f07948c0493981fe14c48eb4911a09208d47114893831a05048f6921291174cdc1b345cf81ee47922cac595088e1902268c0df2a6512061538226884b01d4074818d0e310f6e27084e709da33ca1bfc39108c2010c99f92070e7604743ef83e4860b1afc2bd94950db507660ec899b09ca26620ecc4f109be26aa0a7c57b0c061b6c434883710ba1bd42d240eb80c2053c07581d9060a10242028fe4860b018472b84011ca908661178e4883b303ac18280611caa54f40a781d90432553c724421980c203ac1828e5507ee08640a781d9127254f437295691c9a018c1178e4a860b053c0758061043210142058fe70dca03ac0a78061080a0fdc0ec893904320c14ab48fc8860b03ac030814f080a018c11a8fbe83b3018471e83ff080a3f6a075c3050432053c07583ff080a102c0ec91190dca0fdc2e78063215a08d4ab490d281d7076418280eb0432053c1bf813b07b60fdc28986bb1dca38da1bfc1d9060a08640a7837f11820f6e372889286ff0764182814f01d6040c1fb806500c61b5ca6f851309861a8c3538f6683b30c1426c821901d60ed40ec837f0c021b941ed813b118255ac1ed80eb060a08641bf86e50276230430084d9029e22b426886d910d220dc1fb86e50c0224e41da8e31116a51dc44b9173066d0f761fb851287b70c1410c837f0dca03ac0ec83dd07b618041da84d9090210943f3886f238912060a789cb07bb0864182837f0dca07641fb84d9029e03acaa78481007204f444583dd10564712445c13d00c615b445684cf216e08c4841448187ee08641bf83050dca18040ec83b509b2053c21287e710de222c2b68eef099e38aa23fc53d092212ba1eec4d901c622c428b8569094611fc6a343db827a39ea1bfc1d907ee0c1410c814f01d6018c1ee83db027a3bc4488848106fe267c73785c513be0f4c4e9499f87ee24e40318e9f0b8a53bc2b689b3099e3bba1bfc3f7127204f448886ff09020194031837f0bf6163c1fb8939027a244437f8481096e145473d80bb004e15b4193816908ae24d629a844c86ff))) (q (ReplayFast.packedGroup 6 0x40c25f8c53d17e15a6e8c7838ca8fb1ac4a3e569986925082addd5bb0b4d35462c88d50ad2f0f24228556f8d8655bab4ac3c309855a4e27f84e513e959ee358864d2cf55a46358967aacbb597429156758c9207ecb3a556f8afa1924ab7551f81ae1c529becf4d0b4d16ae100864d0d62547c24682010d860b7417887a50f5220ec43985ab26fa1b72b47d50f1f1d595e41c919105ee0bc408186932cae130ab32c20105ba5992b46c3b509895a2e0d9811f1f4544ee324913aad13139427f8a6aaadf1844ab7568788721142b42c2b904d95a0e3ca87c8ad0319343248b2cacff48bc241528389e214fc358935f109e55cc2d09282acfb0364242567b84024d7ab3cc6630cf159de3e887369e9b20ec7a656758c2244ea4e4c6c3139112b63248b16895312b425384a92b3959ce33194eea88f19343248b02a2771b6489d9446ace313e426f8a6cacdf06cc73e813d1f5148a61b79229227159b621c934eacd71b3430e86e8896b50dc25a56698cd2463cae880c2ab7b0bccade84d4accf01b4123551f85ba547ab32c6c9257a5342b31c4790bf1598628788d8acbf0cb4805533385ba4ccab2ec15102f5596e10082c104d9596628486e6a4f714fc084927aacaf0ed42d556558a7e5632b29c57d0c6547de10091f704e1592e0fe964aa2d31bbc8b456518f3620fab27c53f0a763392b26c53f0a7632925bec53f0a762df2b25d4d128a6511ab24c2012c8f543ca2356458a76587ab21d1bb276a0bcab20c21d0ba558fe8d1847d216d4ff629d93fcac7b11d42aa563b88ee52ac226547d840251f2b1cc605276158dea2985aa8a4b150429290b689670804259563593f6047c58555618d625582b19d33507e951ae358946aa8730424a1c563182f605f4b17c049022958b616e8fc8ac5716d40298208ac2f585c65184e714995866b0c8cb109c2294ab14c62711b1589e27e8cacac4b0b04895562381820ac4a3256218da21c2aa74c64f29d1587e0d9953d0df5587621c83b508a1586e0d993c8ac33137427b8a6cac2f138c27e8a5ca30f124c2a191869f930424a1c8fc8ac2b00bc01984a0aa5b0424a96561382123f22b08c6670cf1559e27c95668e271c4c3e983be9af31b046bc560f8a821c32b06c1b306e1582e2a09492a7731a1c9ca537b8d72161c9dc535fa6f61ea4178868f0d124d7ab03c60b2c0d582634782f0ac0b5814afd56078c2a32aa883c091220d581627984f71995580e16e86c3060d580629f853d1a4157f6160836ca09341245bc8ba509de2e1a824d5fd209213ec5b555fd96e213d45bf4c858a7e14f464255fb950e296c2778a68aa6b03ac45451a18a7a4682856d535215a577c53483db19c554d6afe95352bf557fe29d8ceaabfb336c67984e9194d57ee66584dd1a21555685195551d9557e60848f80abef04cc18f55f589ca2db2af9c47508ee5432af8c6f10dde2e6aaf7c6c30d822cdaaf6c515097d57aeaf58a0909ce2db2af5c4fd09c62832af4d5e7142213b45c555e789fe139450655e5833a05ea83ac6af20e9578e50084e7161d578653f84e71a11577e27f84e509f6293aaeed5dd09da140465855dd94a613a453655db80fa01ec0bf51ab8d6a46aaaecc6f10dde34aa9bdc87326f5575e1528256abab03042aa55d3821e47a40dc55d1838a0e229acc48d0d2a4d62ae7c1f905e157362fd85f72b9711ec1f655c9820651729acd3590985571e0f18208ab8b054429351f7a3ee1e5aae1c1f929a151fe361947eaae71bc4ab955c18a7e14ec67455bf860a2ca2adec7a11019203e269880f1035533689e88690d265332addc6892a1d0ff61fe86de9a1f343c2768a84ab73183c9ba55b7a8a64ec29cbc64d272d56d62498520ab67080458a539784024e5aad8c6d52b5f164c35655ad9a4e14ec69855ab81220f5422d55a985ba5172ad3c6af26bd4dd63579374a43b487436e559ba32220e417a959b0b55569689d86d8ab47161c30b85b4ab4345942fc559f8afe553aaced53f1f1d5576324955cab370ed408184c2ab33040c9c85597892e014c02784c2ab2b139467053978d6a4e5aac9c2c122a156466768e7515f9563e5ee853b17bd563657d853b15f91c9639286daab17193c90853df8c924f7ca4655278572549aac4c49319c551c6326884e9f7f0ee47df94711079561e2478d08a2d345a4a465585844a17faac1c109096156063058bacaaff14f429f8d1eaafb13bc1dc84aeaaef20e43e555758d7e51faab9c4912729272616e885d139155be0fd913caad714f429f8b94aacf0424848556589e22fe2ab0c20128d555763258ae0aab7543c9d855538a2615baaa7c3df0c1213a436e886f108e174290ac57b0d7e4852aa5c2dd0d8e1c7aaa4c6490c962a92aa2cf990cf9550e5d58605175d4dbe2dd85b707ae4dbaaa0c349238153c632794f0aa7f514c17b524da49a1a02a9ec7cf235d54ee31186cf0a1e1b9aa9ac4df09ea32c29cac6b3272954ce100944da89a44d2256c6dd10d220dc3d08f8f095a0bdaa96d4391d75549e0d68370aa43183c7df551589f2284aa86c6cb0e1153de2859198a92b1afca4a54f1857219faa77c61f0cf1537e10094d185ba0bc2a55c3af295549ee93d86faa98b188c33c43b1806600841d85397a72e1beaa61c2b90d01380634e853487630ec41d18e00a97f1ae48b9543b8c06) (q (ReplayFast.packedGroup 6 0x186ab29c1d91346136c4e65571a80e0972a9ec5f121ed3f6e0c78fdaa3d704ec8f5548d81261162a38c6492d6150e63249652a57318f495c54198c9252329f8c6b527e10dfe02d837e8a371bc428d521b8d5e486a0a7c6b1029d1c8602d8720a1db117c87652a180b655c28f5c18702514076208803d00dd21960a0901d080a45b44328013000a4a8244ac075112930168f587b097eb1ac4a38493f8d625062165c2d10596030a33ac93f17c61aec8a3953d145215cc2a781372e9e19d435d86ff2d4e0cc40bb94fc927f54f4ba78bf517da2efc514853d168224f675d82df287119d633a953d0ae6152c49f854f127a5a925ebc08b2d4d19d6a9e85772ece19d4602976517da152c5fa84930a821364285850717ae2f8cbae880d237d5d9ebb28bed0a962fd4249854101821b2ca9e91a3056615dc26c850b0a0e2f5c5f1975d101a46fc602861d0bf217dc2c8c59107d95d963658709056e42dabb1c5131be55d8636886750e155d7e8c7867caebb54f440088190ae615042a58bf50a7a5d3623f961d0a4155162a78572aa7b54f449f893d2e9a1534aa2975d0e155516aa2974daa7a24fc49e87090e1a4cb415b893aaa8b153449f893d0e0e5512a9ec6cb181207245e686bd035a54f4ba6924b057219f449f893d0cce5d76334893aaa7b07245e686a30d321af43688c050d9630248a58abf17da06b4bae953d10e55d7636e949509b213a460084bf079e2f5abadc97b0db54d76333935caeb3110429957578a9a4cb2baac2ab27d95d4e1b0835f01855d460e58388ae9f152c2b9574d97c6137c5f6574b9f023b2c09e8fd4ae9301340288178ae8f190c7a585feae8b01ecba1c08108b15d0603e80810a712586234851d12c15cfe332867eae7b1a8c3528100ae77162c1e385b4aae714f4ab9498b89da14044c557398ece1cbab9bc4f909ea293ab9ac34503920602b99c6d50bf55cc624b849b23ad4b2e965825cae5f06648eb572d830205f407893d2a17b0bac8eb5087a10e3bd411890bcae570a2c14682cd04b95ca6b53856eae4f1984b8b867cae4b092c13657238c16319aaf1c60b19695406af18b20a9fb53f473995011c65526e12596f5293618cab80c1f92e015c86130836cae3f1264261547987a6568a9adc65b0c85430e90b826125d143061a495fca0b316cc22d4f4fa18251e482a4f3da6b6095279cc0811e9d3cbe79790c31e7a09948314f2f9e5e09841338f389e5f3cbc131905895bf2b6429f8adeae3b029c05982d8ae370a9412c5719ae1a115ab87c0c12e1d5c5e15282ab0c855c562c494a90cb64f9c3215713854a0952b88c24b0675589e2c485b72c4e014c2da54638c2e518a3bfc0bd0efd5c3e05782d8ae1b0ec42264f9b80863e6ab85c1df04b558ae35481e12c555bde0d191d6a6a7092c8c04f5f805e4d4a7a7c3a3006938fe71f8c2309ea30c271fc4f12ded1f0e72b8f5f1c7e05047a7435786ae19543e287c2ae13002c417412981c604a2b83c2d30519395eb838e57028e3ea2b83c13b027a39f2b64d6c915554cf6192933d06411e8e3d182f0a2171ad488557058566089a0adc15b02f6066c0805703899e2252b80d5fd276a485ab57c5892702191c0ef96aeab1311142284e419c8239caac3d5892b0e33aab7fc15d0a695bf636a90fb0d595bee0fc9180abbf0b7ca0455ddabbe5772b7cc1f904855bde27d8c1cadeb07e490b56f3864a5bc607d86acaddf4334836826121895b265ab824b17615abe323866104a9589e2c4864724a216dab02c16f0dfd43ee17490faabf73b2c866823b20d9536e57b8b2109de2c12881d1032d5d4bf635792fca1c35b0c8705103ad92536a87dc2eb006943de15a8226a1c35814afd962719e53ffe87d90f7214643848788ecb22063ffc15085cd031e2212b76c15f0a715b2611d822f1d355b1eb6496c6a19f3b3c8678235214d5bae899803502221302b74c09308ad585e87090cd06d6409a855d0ab2c2d536e84794db1d615b9e17683a6adcb014408a40f581e603d435656e381f60ca2b70c2eb06415b7eb68908f04723ac2b6ec2df05ba2eeab6dc60b138d5b664c096d78c1625e2b6ac1d70e915b4e044817ca94324ec0618089294157de19b95f6a5cb0d2c97256d1846e090474d56cfa4420bc2b66cb0715da13ac4fb56cbad9a5b2c27b84dd14895b366368c5f09d6290ab63d6c718f15b26b6484df2d9213e45224cd999b2137c27c8a6aad9729042708c6094cf299c26f84f914e55b2663684ed1485336652f84ed19b15afe21c8456ad7b5afcb5e84f709c232e2b63cc8309c2292ab53d6a708ad5b1627a850114b927d6b628aeb0a0227d2b62c4e909da27c22d5c6c30b5527ce4f984df09f227d24f9caf909da27ca533cce109da299ab61d6c309ea137c57556c395f213a457456c1877245a2229d3a908a55afe6718a6909d632b2b5eca5b09ba29d2b5dcb05161e1384500511da23a0bc2229c3c90f5e131424c85770ade05c48b1845291a303ac46856b9849210e431a56b7965608045d756b58af65992b59c56f0aee153449d56b18afa18c2b57ce89208e08d482d56ad823e3f52b55c6d50bed5aa619686e8aca3594413956a788ea480ab32c6b12cc95a962a680c301165272b51c54d0e1d56262489588ad43342c2768a80ad3f15fc319569d89ca13fc53750318d5e) (ReplayFast.packedGroup 6 0x223e447823506e1240e032806300c23e7c2679010911f436c27380650f921f2c400886b2272246428486e511f614fcb5895248eab1b8c27380b70152223c3aa88e9291623c40e681b31119223e447948b123d223e37184e7016e02a40e6888d0366250a446c06500c2240a3aac6e309ce223c0ec80b7015201940308755111a073472b88ed130206cc481cfa9099e40da476c6c11c892236030948b0e1a25041bc86c11cae39123aac0eb03b242dc1a48755111a46f48cc8924911b46644b7475585be1b8c05b80a900c20da4b2181cd2cdd0d3e37180ed0a8603ac0ec889b115222bc450834f0e9e4664460474f85be1bcc35a84e50d823e2c722886902061e844009391242e22ac0f8853f091e35e4a92885d0b460ed42bc85b911690d3e371889f114203b42a188af11360d3c2b4c0eb1152230428884cd8d820f2408c434f9142522c85b83490d6e229cb80914b112d046626c86d71c8a1444081938e81db03ac37180b70152018408d80ed1182226c44f84e50d823e2ca45886910ce073445388a10f42202c0da8e45242e125402281190a22128c087874f0eaa1d5c399806f1cfe21b472c411980c6541c11890ba81db076437180b70152018427380ed1206541c7f48141208207341bc870c81db046c37180b70152018c28880ed02322504a458981039a3e944b481b30206301473f8235202d046607686bb0dc6139c7c586c10232451c08d86e3016e02a41988923039a37da08cc8690f421b8c05b80a9291607347a881031c8a250c0d982f7249608ec73f40ed8dc6139c08d93dd016e02a4032806300c2015c48c888d11d23e2c360948b10ce21c443988f1039a23b441687cf03663d44379924b06de3eac2b48e7f202e40e425e829501a20d3c266811908c240cc3a280ed007a4bea7e6c4cd0e3d3d8601180190a1204527a8c06129e63f347b081411ea13f3609e81471f553e9637180b7015201840e6898129e606cc7b0813d1f55277e26484c70abe3e92481c06500c23f5c87f84cb21e515663d7899483b31b2c371855903b215644db86e31173139c46045599c5215642b588b90236277c36989410dc602dc05480611205277e2ac88b9023626da45cc55911721b2c4db490391820734198968a91731b2c2ac86d31c521b444ef832f128202e405b806500c6018445c8fd1213a0c041b38fcc9173018c03084cf043a3eea447c06500c243c42678fd48ad71b2c4c045599c52156445388f10dae1af4369892306620b74ae488cc8ab322e437185590ad622bc2a188ac8ad71b4c35e86e30dba21cc3e786d71c5202dc0548063036607341b883311ce608d480745598d7a1b8c48186dd10d21ecc45c85410d4614d40a88559036615ac447895106963ef2447ce291172156437181b30ad60be436b80b9016e0cc41b388a106963f322b5c6d3113d156645c86e3120615ac2ac888f0dae38a405b80a90da6073419894d7113d223e45c86e3120615ac2ac82f90dae38a405b80a9039a0cc4812456b8d7a1b8c36e88730f9e0dc4438882d0ad6036402b836f052a065c23188690f66223c0758714920722e42a086e30d461b4c474913510d21ecc47f85431206438c1a588eca1c723b429a82e529313f3603280611f9a133c86e41b590e61f3c438882d036a15a406c8370892b038c24a84d4a0530d24afb48b98dae38a445c86d3066240a446688aca05322e436986bd020623fcad4892891731b4c45c4df7836640a245cc6bd0dc61b5c71486dd10ce1eac19880a9016e073403286d12eda226c45388b9113e37dc380870511420d2c4e290e30b9a4372bb6c6bd0dae1b7443387ab10d21e84198806129fe040cb6d87b1123e0b7408f82f5061608c472756db80c223c4b4588e89bef1abc032806300c237dc7eb90f3214a3b3481484cd028222e444f85cb1391594e3d98fbc92cb1bcc3778964aa13092c31a521d86660e1a0ecc4e503b1223e75a888e83b303ac4c486a303b1482e2a1811f115d3ef616f833c9e8f0f2426141d989b21ebc0ec45c785ca0c1a17ec5c705fa1c7a0dbc0cf036e3b1e905806e9c531a648a349cd879e4e324d5c53f09e248724cdc06500c6427426790a4931b04f409d8e8092b31bcc16f871e925f1e8437982df26b21c7a484ce9b0b9a3b12458c42d09851b8e05b80a900c60184011801912b2273408d80eb131a18a44d586e329921b3c4849365116207344cd811502123d5c714892f1e8d38a603284cf028238e2497c0611c523d4a371c92f12b22734075898d1356046c032806300c222c408f8ec7239a4d94a8486e3098e3ef2763c959139a03ac4c689ab125e22c408f862900c6018401180191336242408a81091ea63d1c714c2391c511b8e4ac89cd00c6018436695091f761b8c7e049c7899e21924e2c2e506960c1a4acc0eb131a594c31289c51d8e5b6c4e386bf0db621a43d0890925ea2562bb5c649106e212c9d8943903e2092414356539d8e271c35f96db2ca64a32bb4c2d30d015d9e32e9380a95b52b4a59575d85a619eab29c0eb131a594cbae89c4aca726ac075898d1d8e271c36b97692ece0f24b29576981d6263403284329f87047c7e15767900203ac4c683b5060a1be4a9283c913355d76032910e9d8f03ac4c6861f1d8d5cce032806300c21b54b9986a9065135166a285b8ad630ed421956a5879e))))) (q (q (q (ReplayFast.packedGroup 6 0x2d4c1258bac837715840dd50bb81c6061cae95041959e07f454b5039aa4213d4ad25033aa4a123c8ca502b8d661ad450550298b1e4d6a812c65b2689405e37e817aa023345c54884e119f93fa6158825c9fcb0ce461c4fd78d8e08744e2472ba25e0d2c3954fcdaea61c327e5c5070dcd3f060fc81fb17553ed67da8b3d03f22aea7dac1fd03f62a527d5c03b00dd3ea6a81814d02823f527d2cfa5029a05047e54fa59c9a050c75c4f9f8456089c18b91ce9eaf0d140be4f51a80e09527a3d40723053c8e01b806e9d9b569c36186c1179d39fe36095a6867b0b9419e4e59835204da72bc07700ea3c8a72ac03300625b9a3ecc7d90e81391e06b92e29c6f079415682249c0311cc1d483f49bef11c423285648cb311c432c4c0580b6017418549df8a9614d24e4c2b5045526be08491b292d325a434295ba92d3533436d49518a864e4a4a0c6b5139124b633185f49207117c242421180a6084246ec223041122e64f996ba916b163c2fb465fa35a197c32048af8f52485a454c34324d5229e0298f38912f142c373452591b2136442793c90f921492447c5cd0b8643d2446d2b91c020ac431e82590eab09dc37f474f8bd24c9a2ecc03901ca033c0aa973900dd175e71b83f52c6600cc18b82288ad3065426481288ab7119c1cc83e48ab303940c2815483db096412a81ed0c810e7e0ca92d8869f399c9a4886c83b3162432141258bb23f3418541238cba19ea08dd6530f91046632e864281db08742eb40bb8dc603b447f88ad023226dc27f811b0c021b7c43487a10176040c09140bb81da23fc08c89b70236049419b80ed11fe04644db811b0dc622b427f86010dbe21a43d0812303b203b447f8119136e046c09288ad01d6262405d80b700c6018408489990666522c1ae83290aaa1aac4589390824b1b8c45684ff0c021b7c43487a10246040c08488cd23962662091c7b112a1046e07688ad0dc602dc05480630236048c4b981cd036640ac7398239201d048e08d86e301da22b408c89b709fe0184092974b29fe555c288411b8dc603b44568119136e13fc47f81d900c601840918125036a0d3c194973305b626cc35f945d0212046c4cc434f82320cca0dac35d066504967c991468247046419b411b81d62624031806106521aac7a3411981da23fc0758989115a0764371811b0a821c3408c8f610a1226640848123201604947ab85410e1a06cc4b983732351048e075898900c61b9431088cd298e54147b5411983b203b447f80eb1312046c08c85410e1a22b40308019004a4554b148125135e083c0fe8fb4823313648cc40ed83b21b8c032806101da0464091811b11b245542a0870d024a277c092811b05f203ac371806500c622342b081b5023e133c4549523216106d60308fe4824b02dc05493a082471b8c076834f036a047c46081250d6a04642ad8122869f139445c41b5823203b417c806106663f52092c11901da0be4371806300c2436c44d84e7023e3f047ea833311b21884a8e411981da04640ec811b0a821c3417c950b017202dc1b3411989b203b436482f927ba144428a834f1136230416e8f8b10d21e8408c8331114e534409286e328ba040c7c58867101621a440c87a1017602dc03193590986125c2aa88af0de2150c896885d036a43a42698ecd214a119c2e59342824b0f3c0fe88b4823313641a788c11136145428893dd01da1b242b481230ab20462091c0ed024604943718f8b10e220b4433880b0f5621a440c87b30f42226c16e88890d92076405d80b700ae155490588af0e1a1bc429d8493225a0d2445088dd0aca159c42e84d308ce0e7cb0192e911da075406b8299008a1c622acc4d90ab1046644d8119114115a626c834f11823e2c433880b10d21e84076889b05ba144428a86c903b250841a4870d0a8213549ac85598d760f3c45a953322e6225a266c3492c1d0d3e07685112396047c17c86e3016e02a40318061039a0cc4a7f96db1f46393c7dd810305ba06cc4c0913910d21e8411882f481db1b8c05d80b7015203b42a0855502360d3c0e6855909b215a426688e90662248c4a094ff03661b040818e73249608eca0f44cd8ad202dc05d80ed0aaa150408d86e3069e02a40e685590a22125c28a874f11e2260426689428e9f02dc031802303661d3c48c913910e61f3c814836e8e9f02dc03180230e9e25a416f83c90986040c81496428e9f44e443987cf205246ea2b4c0b7017603b42aa854102361b8c1a780a9039a156444d8569114115662ad8061004600642738e570f86045424b85590f5e436a2acc55909ce03ac47687af128d0d3e0768541023602dc05d855501d61b8c1a7874f11d2249444f8941227221a44008fcf2752249a3a7c1d900c601841ae83290d3e451a2adc89b11821d3c450434f81da150408d91cb0a2103b607586e301da150c1a787550ab6522c4748925125a247c4478509180a249a447c0eb124a144426689408ab703b41a787550dc6139c07580b7015201840e6888f120615842ad81b32196250c49e89710a122604476814702763952602c53f1279240e07680a9016e0734481834f0eaa019460284cf1cee538411c83370dca40ea602c0ed015202dc0e68903069e1d540308fa31c8e08e419b86e51f59223e03088f10366240c6028fa3111e391a602c1b3120601942678e7729c2) (ReplayFast.packedGroup 6 0x36c49158da5247e35ea6b7c57102b60b4c12f8dff1b9a35bc6d68d751b4a21d26b7c6b705a6362c35c8053041e0774012827502b60b4c6d286b90d761bf435b82d304be05f443a8d711ade35f43fc877d047235fc6b98677253e0cbc6c08d7710ef0be443b4d7d910212146be845d034a361280bc2d31b99381622f93ca8ae315c46ffc2d30506373635b933a9b4b1aec0a393d323e1362e19b8daa9b0b1ae437e82d513c24a5c03d942e82b71adc16983371b16056c0698df082b7008c0148dcd13c211740ad80ef1b2603c46d2818d00ea362c35c8e491b7200ec070802f0dfa0b5416682d304be37fc6d581411b0a05f413c8dd906ce199c17c8dfb053a1c826ffc031003a117435c86bb02e207346b98557010a37c43a087fd09120fdc20883d91bd9373605f815b01de03c435c8e491b72362c0118029005e0b346c28f990dfa363e049817c9b0b1a6434f8323044a08c46e4415b804600a434f86fd0d3a0b54166815b1b0a38146c582d30d6e0cdc35c8e491b7237c406980e10062007401786bb059a4c7c1ec8d8f1b99361607b90170336008c01482d30d6e0cdc6c28df30d320b546ff81cc9c0b362c16986b7066e47c46c28df3004600a434c82d5059a04f40a38d931b561e2ca5b8dff8ada26f26e6c23f1bf1365ea9e92a29b1f117435c86b70cee18ac6c78d970e5a3eac118901d080a37342f48dfe9b2f1adc35c862b08ba1d5c3f582311b2e381423984509c0b16f434d86992b0a0be4093809f0cad375e35c86b719a207f45bc4d978b7a38146eb93430bd238326c7c5bd1b2e17a41188d8ea63f362c01d845d07ee4f2c03751f18d6e0cdc6c44d8585aa0b341698d8482b7056c0614d8589b2008c0148d850aee15bc9f684752dd13f96069931e9b0b1a7c37e869d1b0a056c0e6414f829e041a6c2c6b91c921adc6c2814f2675362e1698968829f1adc35d8d8b029e136c2728b86829f362c35b96e7029d362e35c86b71b16053c26f81fd1a61362e35c86b70d76136c27293889b0b1ae40838fe51b0e362c6c2856323e15bce23d83f4adcf137c5d2522fa45e1212b6fd413281a0a2a944c04d2511594e35c86bb00a6594a9e3c29d278d5b6e36688b58cb622d2b5dc01307c9433e84b9071a0e2429c1188ecea12f425c11c82331d11425e823823f1d35400e7358e3720513a0eb6f90ce9cdf58ac1054e6da00608e47364e1f847e08cc73744b382121934259423da12e08f470f8e83212e08f470f8e86847b425c11e823f04663a62741c2371d055ac6b8b86610cf55a2e94282d88f9b06cc3e68566acdf10141fc8edeaca70f641d1845684230f640198210925b1a9c351892cac97123c26f84b0a33f44d48cf912eac8704540bc564187a65d129c5c50527154bfe16f8fc880ff01ec03f92feac67020403d83cb08a9507635286a90be94116364811f28393b4e300840b1da5387e11c8241047e411270ed221242d386670e96331c32098470f563384c609947435629816602c4a3783669d0b020403f86469c3b387474282671d4d583e28493aaa87f1974a1f8118abef161c2c583f5221d576e019803105d9574e1a2944a9a8b0f4c6a255c98c92592aad7c6d12b5d444ea0c93df107e1a24889518b85160a348c59296ab775694a0c55a98df246f630891bc840b1634102938494bb1ae452e55a7880a36faaabc4430c81547635b86bb0a2536662028e089b2f366c6cc8d9701a64d0a7f2c6b70d763f945bd55058a5e45626f2c0d301a23792a70c46109094e260fe8cf8a4a71b0ca0b94d09fcb40bc5c54d4d973e07ec5514d4183fa07e458d4a5d8506082a252c69305e10b260fc86b90d7607f457f414f8d721aec67681fd16fd041e0a7810709f213fc0a581490d6e1aec6ac8337094a336a083c14b02921adc35d8a5d2a3a2e1c08389690592353239fc20f03be521a164c3690d761adc5c386b919f207f46ac8d4f06f20e0c6ae82c902ce494c6a58fe51aa90b266ab82950d721aec35b8b8719f207f46a7820b04be3504065808505921cfa4b4c6b712d1297635b84a512d30cdc6ac44a5839235320a7c6b714ea283435d8a5d12d25414a7084d9095612942788a6d2e6e22b49c4814f14e14e2630f938892d31ae453748b391662a0a177c64d12d1053e2bd86bf0db6053c43482ef106e16a28f3d1e70b494f160d593c48fa71fc43e9552381a640728b4c64922d15486361975aa5131ae435d9288aa3b1adc27981091749541e50c82011519541608186fd2bb5540e8748678a7131a049c48576a9c3540c35b86bb29c2338aa81c6b90d6e540c5c9810914e9540e30894f389f229baa72ca9102122ebaa70c6b90d76184466e54d78e0e19f2a66c2df04960d02a63c6c72c81526632e8678a7bb2724735867aa7434884b7c539385ba1b1c10e95cf0ba6209c3cf535b8d76452a9a4c1fb29d90ebe1d7852b08994bee1908325034e5bcc09952e386920cea4b4c20112d14b66747840920f149ae15983112961482e30e9678916759e48ca8a810c3a2a1c30088b3142246f60fe89689167465454088b30dc6193432489f9150a19ac812949323a2110c0d59304a3670f4c25f51958cc643fe30b8678a1d311f4baa50e388fa11d49a250cb8da219ac2fb45c7843a171a84bd09729ca3a5284bd097046a08c48325097a0a208ec84b4aa7954e)) (q (ReplayFast.packedGroup 6 0x5df49df8f1902823bec78486e52eee3c3c067818300b2069c78582a303423bf403a80a51046486442991f90fbe06a478b92650cb218b4b8f83f7085a47c41f3571f9e2e3bf40c180bf0a2a144c2ab8e150a921474788844d07465c7abbbc42b26a20fb428983ab098549962de85cd24ca3c3a7d5d77d277e3c6402c819b0332067c0ce8efb1dfa3c5c7858fab1e065ddc0698f12aeef0a8c03a8183017e1d3443e87c5099e195c78785bd24c94efe78480bd04723c0c7d58efb25430c54bbb4fab82823bfc02d80691f55439626783e89f57067478582a3033e3c5c23881991dfa01d40c180bd014a1d343df87c50cae16f4115941305f23f6c78245d7a4ce3c6470980cf1e16060c05e80590bae0be476a8e3704563c0478285e90bc63c3c78d846f285e1cc47d584051e25175e9338f191c26033c78580bf1ad64efc780823b1e0e3c2433b8f1b21ca3c3c2f485d6a1cb060c151846f21ca133c78b81a51dfa4f0c03a8720a1cb4a8487280772e67003c78283eb0b7a504a9dfd2671e32384c06780bd03ba52e4a018f0f0b7a178c78d846f26864efc78652679c26033c05e92671e365ccc11f8f011daa5034bc182f90b7a3c3c20597791e2e069477e92130ec245b43f2873300de001c4318f12ae675c2470952679c26499cb84c2411e0d56be11d8f00a4cf384c06797331dfa069478b84712b5e060c05e80b7016201646b5823f1e023c240ee8ed52ef2503417c8317061e3c3c2f686ad01fe4eec786926728225c243965783817a17c4a015779819e133c23688651e255cce709973303ba5de2b99d5af1c265cccbbec4651e255cce0748075030602f43a355af9c260a7414b8f051e0e4f9cbbc47dd85f20892090c1e51e0a01dc0ee8f011df65ccc15984cf1e2e06ac0e785bd1ad65df43ee95af1e220484789578184763c1aad7c0af03ca079c2c995af2eff190c1d747dd9e023bec2678f17039e00ac01280c308ea3c4c7888e1302430e6402f803b24fe22143ee81210e2d5df60ee8f012eaa00ccb798f0f2ef7133c3838f16ae67079478281dd1e0200cc0158025053a3c6cb99915d1e2e133c78785f12de55cce14e8f1b05223c1cbaa9732aef308fc7804dff9bfe3c12bbbc225005e04d2bbac2a7281a08aca168f00aee7037c3c5577188be0e4c21e576f8cee3c1aad3d5a71e0d5db62de8f13055a3c1403b82a71e0e0ad478d805b051e0364232874aaec70ce40ac475d8326016c180800d23f248243be8011043d0036005800d0eb95d5670985e32e7308fc78c56f181f25bc2b99cf132dce384c1188f03015a5ce47879733044d5ce606f8eff1c2605040c3807700b23c4c062840510ca133c7d58f170e5a1cc4417942f053a3c2c3838f1aae6700cc05783f4adcf117c23096df9e223804787527388c649cab29c2411e3147ce78491f31e0158be316825cab4f19dc78c558583120a54417542f80ee0a6c8fc4db188c2117c23184651e1e3c4478b8f1b010238048748db11e0d50b61188f09062a3c0a9ddc3a72775501678483151df54ede07b8132a71319dc78d533b9df64c7e7ba8efca54708ec709526386ee3c2209cc1391df548fe1c18f08a3e30e44786501781b212227d1c4051c251fae6f58f0303ba0364429846f00be1fac2de941328063c1415994051e16064c77d82291e430c5478447eb880a1faa3c8c29d0f213c7623a83ae9bff38dc6fac3111e1137be17c8f05276e3bf26f5c2351c25376629791769baf18b43294db18be2178478182371e311fae23087eb052e118432b4dada8263c123f5c7eb1b4b1fd4b3e4d9988c23c4a6cbc183026d177e9c18fbc8bb7177c2ed49cb8852272a6c5c347011206026c2d5fd276a573a6c0d35d0cf9275e6c089d71db536061fc83ff1dd90a2e377828a9aff13e427f8cec9afb409c73981451f450f761ee826504c23c821eecf1d04c63eca145c6f10de63122094c2d3025225a2141c62b0cf1056e23d953d0be200cc1fa414f81c61c82094c6b705a60cdc145827900f60a0c0ad86b70d760b3416983dd02e247c46ec92591b2604a40a78d718a2237ca094cd710aae04f401d8df101a604a46f9856f1fca4fb423080651bdd35c62ab813d007611746f880d31fca04a46f9448b9b32383a094c0590aae15b46fa846324c637d40ca80e300ee1d5c41781291a8e0a6c14c829d133637bc6f58dfb08f63e621eecd710aee1aec0ad828b2c5e0b4c35b8dab23e20a0c6b885571be20f740a380cf09163eaa6b8c28b0506056c35d82d32c5e47c40a78df30d6e1aec288428b85a635f46c080d31ae236146c080d31ae21bf414181f1051600ec35b86bb05a6097c19b8d7d010a1cec3ef823f046237e46e486772dbe07946cb8dfb0b7a187c6f784651bae0fa427697629ae31adc1698d7f0d6e0fdc35d82d308360cdcbb142839bfe405c6b88dff05a635f46c08dff202e1ae4a16828302b60b5416682d304be116c06986b70d7648fc42f8741066e5b948f887fd027a12146c9845d0f15361612f923e9b030b4c35b8d7f866e37c26bec6b7066e35ca6bac3931ad935be2b884849adb240c31785718fee1fb421e4283859a0b4c14180cf018e36a49158d6c850715c46b783f71aea0a0c6de8dc12512569a6bac3f71ae23704202845722ca36fa6b8c3f72ca6116a6b7c15b059a0b4c12f8d6f1b82) (q (ReplayFast.packedGroup 6 0x3c843a687f3014a1dac070802f1e2e5b54788851d1f8e0ce4782825d0c5a10fc1cc916eadab3bf449a962f80ba18b431e9321adaa3c128b7d6f31e1d3c86b7985eb9b323c3a052c1d10e2203dc77e818f0be63c0c02e807501f603e404b8d6b014a3c4c230845f1e1e3c442f58e008f0337ac78341d183a21c46bbc8f128cb318b412e8f0483a33c6c38880f71dfa01d404b818f0be63c0c02e878d0e9a1fcc90c88530f0200c40e88f170cb217342e18f0f1e3238041f88f1108523c4c28e89d31e1919662f98f03012e00bc09586590c5a097478293211c5507463c6803125f23c3c72c85f31e06173402e80f71dfa01d404b818f24321e0417c8e2b043e3c140e88deb1e024f9c783478d88de11acb6f471182561c4436a81368e233c6c07b8efd031e0d242f98f0300ba01d407d80f9012e0384018802f1ad61ab42c7825d1e0a075c19c878d04a218bc788977d014a1dac0ac851922c61c423c6c075012e03843c691ff0ed61d140ac846f08d6146478791771e2117ce790916e8bdb17b42f986aca30758bc21f4703825604da04bd1831e361c0c3358097051e5d560178226a307025c147802f044a0a8c7858df5012d45be01782248e07025c147802f044a025c3818f1b0546175a4e3c12d22de156a381c097051e00bc12e8f0505363c2c113975523e5025e78182931e0e04ac014828f2eea384c14f8f0b00463e6477f80c31e260a6478282a11e36028c04b8031005e35ac12e918305a20d9c17587070e0619ac78b80fb2de63bec4e38f0eaeeb3c0c1508f1b05323c14147802f0cde0972381c7030c761ab26cbc7090d421902189c1971b2e0c4c785533b832a064499d4e2f80b215742319779105e1fd4441457188ca3c44717862f072615c221ec03307ea3804b7983f108ba11e47888f1b1e2e10f478181e51e0a18bcbba842b08523c547098f0d0aba0e4c2b88882aeeb07747808f19047e384a21ec4791e2e117421e976f9e325c7e11c8e12a787062c939443d885610a478a8e131e1a15741c988830fee08c43f68f01087a077c9bdc62f1e094d06a0195ae9b5b178ca0140138326016cbbc814126f64efc39687310fe21d5c093800b00264d0478d815b1e1e1184431942f0b7a36b29dfd7791ad6407478683a700de0fdc202841d1e1e3c642f483f0a6f7064c02d97790006001c002803b024e3c043b091f5281a1f942de88631e1e17c478d934188ca0a8c8fc531f80ba3c1403b872d105e499678581931df6063c98f5213825604ca872c5cd07cd38bebbc8f1108be120a43bc0cf029a01ba0ccc199032e062c7858eff24c60aa46b584d083331014bbc846f00be0a7403b80a50e9a45b43f2819910ee17347818e6b05f25dd477d84cf2d760e7a43bc077053a11bc0cc805f2ef248643c0874d0fca101409590e51df65dd47818877026d066602f97790e9a1f94202812b0b7a439477d8133026e0bac07d942d26f63924780412b9c2604ac78993bf1e1e02fc20d841124ca3c52095cf132ef24efc787812b1e060664232846308be3c6c78b8f11035206ac0d2819f07523bec7858efd1dfe0c047098141242608e48b68f190e66272c411d01d1e19066670981991dfe3c4cbbc812b1e06208c03a800300163bf40d081a31df63c2c0a08e2f2681208e0958f032e3e208c78d812b1e0608d4bb748239e265de49df8f0f02563c0c02e8183017e208c15091f90e62407478692e187424b820cccf132ef204ac7818183033606640ce8e131df63bf49e18f0b00ea0a7c1808721046a08e441197839e0e4e2478c577981a6384abbbc42b2e3f08e478c53bf9e2604ac781805d03064efc77d81a7034206a40cd8f0b1dfa3c5c77f829f00ea035c709840524e5569e1fc9302a77f3c4c230812b1e06060c9df8eff01ae569c2678f17035606947858efd27860a7c18080750e425b9e0a08e12ab4f3c4c9df8eff01ae1184a9ec8651c254efe789846102563c0c0cc819f033a384c77e8f171e16034c267887ca54308d4781526784723c0a932d3511e1947c62c7863d0bed3eae7888dff8c7a09723afc0d11c25175e6fa8f0a86b717a4113412b8256384c1ad8efb017a208c78d8f091f560c5476a435b817a0d6c17c8e130256208c0a0806d1e363bfc7d58199033e0774a0193c31e2e54f42de8f0f073e133c23687610fca0fa21adc0bd044a07740958e1310463eac78d412b830602f4709812b2806504c1158f011f563c1417c942d1e3601dc14e8efb1e120c442eb8f131dfe5b9c069819927861c82095c35b1e32384c02c81830b7a178c2f48f1b1e1e11bc0958efb034e06840cd8f0b1dfa3bfc1518075019e1d2a095c35b1e32178c78d85e91e1e11bc7098dff02563c5c0d5819f0ebd37fe1ad8f19017a08940ee8f011e1237fc30e832e9bff384c784823b1e0e0e0c1bb875f8bae3bfa095cf0f099e3c6c2de818305f204ac3b087e521ca0fac035800f00261c84151829d1bfe3c2a1adce13030602f46b591f1047e090478b8f011e123c1c76a9403062a0c4418782f9062e3bec78592671dfe06649ff8efd278609d48f790291e0a1d643af83390ece1f047e3815906b63c4428c963b1e3547c60d4819f1df6499c77f4fab9e0208fc11d95a69047208c78a93d9029a066c77f482390463eac77f4823817a050477d8f0910464a847814823817e) (ReplayFast.packedGroup 6 0x36017800d1e06074415987dd001a3c0c0e882b300d23bec0ca80991e1e133c0528efd01fe03f404b80e1005e35ac1cf87610fca1c44904807700f2003c7828f1107d616f4868822d0c7e0c7435643738b7a089a0e8cf0b01323c3c07080691df607441cf87610fca47d40068f03032a133c02d80970e224824a17973283a3003478182f900d23bec0ca802f04525db4112400d80d23bec006830106e63c2a006c0991e1e074478d85cd00d23bec0ca84cf012e0384388800d24110dce6f58f0703a2150417c8f0906ee543419a41d19bd63c1c0348efb032a026478784cf012e038409582ab0e220d5490481d105f20c0477f93e31e150d56017807700f23eac78241d18e2201a477d819501323c3c267809701c25b9c3ce4101856237fa052c0a50bb63c6c0808f0300d23bec0c6807501323c3c04b80e1004600a409582ab0e22074406180df1c263bfc789814108c25c0c3908f1706021c1c78541d18bb63c6c0348efb031a01d404c8f0f00b6025c22e847708fa1d347888f171e261f941cc84cf1f460f92052cf0700d23bec0808f0303a23c241808f0b05f202940958d6b06ce0dcc37f41d181323c3c6cc8f0703a23c2c3af85db1e3601a477d818d00ea0264787809701c25dec90441d1814a1d7c2ed8f1b02023c0c0348efb031a01d404c8f0f00b6025c017812b0a361d1490c887d06aa1fb43e084cf09963c1478b8f1503a20974316863d1e220e6421f85190aaa15b41ac836b1dfd02963af85db1e36040478180691df6063404c8f0f01c200c406082b705623c2c7828339014a0d540ac84670a323c44338844c8bb71c440348efb02023c0c04c8f0f08de063404b807500b6486442985cd0cad040601781010bb61d7c2408f068bb7146c2ed82ad05663c141aa8f0a8bb70404baa451b813217aa080c02f02020acc264cdf50449040638880691df616f478581011e32178c78d805b01323c3c237818d012e01d490c885306aa3c146eb90d086ab01a477d8075031a038404b805b0e39040678580991e1e3664034809902a2180408082b50e2216f477d818d00ea3c3c02d809724321d343e087e50a363c4c20183e707323c447ed8f050c7a4342080d73d283a17d43538100813301a477d809906aa3c0c78483011e16384c17c812b099237ac783837706cd132615482fe86ab384c1aa809905f200bc2f492272e123c621aac03107ea026417c80691df6025c0708031005e030422e847908e608b478b8f111e263c0c0ca80792ef20d543ce83f11c265ddc9ec43559e265de40348efb00b6117423c8f17032a025c2398f1100f220bc39680990062047c26483f11e2a109c786901d1c2502660348efb00b6025c018809908ba11e42398f171e223c4c0ca80792ef21d343fe835507e20fdc4814355813211e478b80691df611740ca8f132ef2025c2398f1100f2016c90c885308f63c6c2de8656813300c41f680690bda45b43998e1301323c0c1aa8f071e26176c9ec842b2ca5176e3af901d04823c343a78f1886ab00bc1aa82a70bb5026670985ed22da1ccc11a85f31e0e02641aa45f380d208e478c842b08524f644118f128bdb18ec78585f301420d547838e1325420acc2f645f38c763c2c0348efb01c200c40118029024e0fd470993d9028210ac77f8f191f3217ca31dc0691df6038401880230326049c1fa8e1327b205042158eff1e263c646d883550be708e478185f10cfd0d560348efb00b6025c01885f3054e0aa41528f031e163c140c9807706aa1c448fc45f380d23bec04b80e10062008c014812b1ad6030c06280df1e26384c77f8141030e049c390916d00ea000c3998efd00de03f407f83f7083a45ac78c45ed8052008c09580c300d23bec0178d6b032a061c0c68f171dfe3bf49a580fd0bda089a2edd77d1e3617c4113451b805e1f721aac77d258e38aa181d20905f208a2052c76d0f821e3c0eb8301049a0b041aa4069814a01a478d82b51e060aac3c04251839a3bfa034c303014a03dc77e807501f603e404b8d6b0a363c1c1538f0304a201a470982391e32176c2ee8f0e8bb73c0c02e846f0e221d12034c251014a146c78382a71e06017407b8efd05523c2c1528f0506720c0c03a80970f1a1d142ed8f0f0b9a384c0348a3a8bb70294060803107e9094607b8efd014a146c78382a91e160a947828339054e3c0c0eb83030182025c070803123fe1d9c12881590c5a18bc28c844d1e21146e6f58f031e120c543814303814a030407b8efd004600a40c2818f1dfe3c2c7cc82b31a86384a052c5f31e0602947858e13046a3c249898f0685f711d478841d188ba00bc23d847d08ee3c3c78b8f110a3a0e648c140a58be63c0c02e80f71dfa01d404b80e1005e063c0e88711014a1dac17d845d08f611f423b874d1e1e3c5c78887f30a3a3f1c1cc83390cb210fa17dc1d10be63c0c07d80f91ad60bec2ed976e85f702943b581d10e2203dc77e818f0be63c0c0708031005e3c848b782fb1e2258bc12e91631e0a1464bb142fb806207448b7871101ee3bf403a8097031e17cc781805d01f203ec79092190f1e02943df876b01c200bc6b48d6b0c760974782870103ae0ce47ed824d0d5a1d240ac830305f615e4325851a8c7701746b5862d0e021ab431d9320a2df074438880f71dfa01d404b818f0be63c0c02e803101f6)))) (q (q (ReplayFast.packedGroup 6 0x3fc78c80691e2600b478182a70bd209d2016cf131e0e01a4032812b050200b4232845f1e363c441558081018500b678380ff1e324e24783802d039e3c1414c8f132ef2384c02c829d00ee47e43be8e2b05f20a040348065001a04ac1288f110102030c15481391e150946783802d039e3c1414c8f132ef2384c02c8251053b0a040e78f0503ae3c24783806900ca00b407f8f190256028493282a906ee030c33b82d901023c6c12f8f110c5e1e42140c1cf1e0a0a647098f091e265de47838069005a016422e847908e611ec78b8f111e36094418981951df509463178077289d073e7098f0904623c0478997791e0e01a403280ff1e320164095929704a2388c23c847308f60e0c1bb8f0d1e2e3c4478d8eff1e16104403c82a1031249ca034cf0f005a384c7899779080a118403481cf1e2104e6180813880d301a40958081251e3c0c70980ff1e3208c47808d6b0dfe0a0482c820a84a30a9448641cf8fb649fa0ccc0131dfd01a67878d6b033201a4b87419984be03fc016845d1e32384c6b586771e363c4c37f827705023c1478081d303321e4478b862f05f501a69918f08805b3c4c0168d6b00d20a943aa82d880d35de407f8f190cee3c6c0e78f030b9a3c3c2de806927463c447098f0504a2476c786425188d610446ba406987ee073c78180ff1e3200b433b8f1b054210ac2148f131e1a0a740958065252e3c1478a85bd1c023c4c09585710aae158c128402d839e3c0c2de80ff1e32384c0958677059e0b4c78d8f13054217347878065005a0fdc21584291e2a3c3401e829d252e030c7828069010215c41bd85631dfd0a7623c84731e2e3c4403c829c805b5de4095977d1c26016401693a308f23c4478b807924c63c2c0cb874d0f8a19549e3862d2e363c12034c0ff1e32384c1fb842b1e263c54bbc8465263e21dc034429d88523c342158f151c264cec717402d80ca030c01683ee839f3c4c2de80ff1e32504c782812b0cee3c6c14e82a7292e0d647878e1308ba5de40cc8f1708ea3c441cc8e13281a3c0401d82a7044e073c73580591ad650b477d8f09084a3e7c2968efc81ff03fc2de831c86b30a9c70982751e2503fe70980ff00c6499a07fd29b1c2600340958d6b047208fc7818f011e124a3c15391df03ba0c5c22e830f0e224eec78683591e1e4d0c07f8daf1dfd0d66239845486ab473c113431d9c2608e411f8f03281a3c02181c29723f10ab623083f9254d09d6a068f012e7208b621e835a837b11e41fa81bd1e2a106cbbc8033071e0ea4788845f282643dc7828d6d1e3506f623c92f707ea10ac0168f192e1204ac052928e81ff0504a0240a59cd6037c77f8f1300273c2417c831506220c5c1878efb00263c2a04cc5890b71025e1d089ca80d348fc77f4067801a484a00ac18b27f1003604c8f0f1b323c4c0338f1b01fe3c0c0068f17004600a400a8eff21d21e0200ac711002a026478780692a7a3bea033c711002a026478780691df63c4c033953d1dfd019e033800d1e2e008c1168f071e2600540348efb01fe3c0c388809701323c3c2e6875d1e1600a49f6837b1f46384c23a970f1f3a08c478887e31e02214c13a937b0ca5019e00a80ff1e06026478780691df6025c38880671e3617343ae81bd1e15019e00a80ff1e0601a477d809701c20adc1588f0b1e0a064c18092a4802b1c4404c8f0f00d23bec2658f1501fe3c0c0068f17014a3bf40118029002a061c0c98eff1e1615b47098067046a3c1c9f6837b296d019e2b680c102be456200ac0ff1e06019c7858015037b0aa43c04015802a0d541568f1a802b01a477d80ff1e0600540338f0b001a3c5c02d80970e9a1f1410e87070cae3c6a00ac0991e1e01a477d805b012e038400a406781323c3c0348efb01fe3c0c02d809701c20c0400ac1bd06063c6c1aa87450e4200541f080ff1e0601a477d805b01c2085c38b80671c2500560348efb012e0384390805b23f21df43ef80ff1e060264787821f002a0f9c0368e12860703fc78180991e1e01a477d805b012e173415691f90fbe1df410f801507ce3e8c78942ad81323c3c07f8f030b9a193c0068f17014a3bf4018807700f209ec7828f1108ea14bc226863f25d506f60de8f07045b03fc0e8cdeb1e0506f607f8f0301323c3c0348efb00b6025c15582a51e363c142e6807723c638aa07fc0ff037a01a477d82b31e16064cbb641bd801a3c5c07f82ad1e0a0ad478d8077012e0a9c783875f00d23bec02d82b31e16064c3a687f3045a20bc3b892190f820304070802f0256074477f836b0606064c2aa8557037a047c1ac422d814a3bf404c8f0f0a3214bc43f8f1083a303fc1568f0500ee025c1538f070ebe01a477d805b05663c2c0c9874d0fe60ad478d80c1001a3c5c0528efd01323c3c11684cb1e2a15b40e891591e22146443f422d81fe0a9c783875f00d23bec1598f0b03260ab47828077012e0384017830281ff03fc78980991e1e01a477d80e1005e384c20297550b7a0fa43f0916d044a0be4a5385d681ff3c4c0068f17014a3bf404c8f0f00d23bec04b802f09963c5407f811d1c26050477f856d03a23c441b9888481ff384c0348efb1e261c4404b80e1005e03fc3a381931e1600bc26441d188ea541207fc0991e1e10140068f17014a3bf4095807900063c4403784750a5e1cd42aa87fd24d9) (q (ReplayFast.packedGroup 6 0x15342a78915122e19f44f08aa9041607ec83c8e8b083641ea486c60d043a42ca0e8c1fb03a1229e7578b908717153c2a6918f0e0e4d740e5838a910b18943e285f107961634104887f8096116a43ed597258508b61a1822c90cb20dc40085a70df250f2431c305076a5254434892f10cd1e3e2d394530f1d208e324864d15c91fce2a98d968fd7030c2a8866f1b2d1f8e2a893168fbb1b4c99e47db8d621acc65447c587964e323e0c7c109d25b123e0c7c109da13e465147c1949a137c52747bfaa061a022f3d0ab2c32329c53084eb19b5176e25e85e687bb176c1ee8f1e8f3b576c99a4791843a047c185478f85be0bd23c6c6cf0c3a4744331900b062217da3c0c46523c91df60bb845a8edf012422d432586460c9415983548edb403c7dd81411d351d7e35989dc8bd717ac386475d8a821f323a7c6c30e9b1abc912474983fa12923a3c6f305ca2172252c6b510c21bec41d87a909491d163268201106e1e84252c4a50b4d073e0e786a7270d1cf635a927a824f049c2fb472189ca3e2a38ec16f0a711c468c780128e074adc323434f9ed24034798834f1f6d1a5e01995cc8cc313b44c4465988c2219232ac187037117660a385d88ca715ec36286968c7f0b7c88e463b8c925b022fac5e3139117ce368854d0ce61c222f8c3cb0b7517b630186bf240117ae1c3838521d21c2a2f4c475061d179e028933707b1176e04183dd1f62099c7e245d78106098c7a745ada66a0fb22b8c2b3260d146e13382632085132632e8ea488b31b44386443fa5761c3221ecc230366302a0a4c1491c8e47a496a442588d24f521fac63328620cea1f5d33507e107460e8860f2b490f8636886cb0c550ebe35d86ff08b611448e3817708ea130c35186a7075e4da49e2811887b71124988439f89e24dd21b9d6510b4d0d6e8bb91f120510d660d591d0847f1ad48a8423386b208cc736823f0ac2539a11fd04f04723a4a119ce1f047e08cc75185611d3d0d661ac900d21121584842435986b20d6c11890190ac242fa1adce810ac23be21acd4d321710c865cb8aa11cea2e6218ec66126010c5e345913c8627196ca7743038d822e2418186c10d862f9c35e870b06ba31ec1b183490e12153c2a689a9134e1a246c294a1160d0c3e1d1844c86071b0435f86631a090bee1ed82fb09f213fc66d42ff810211d49f542fb87b634441ed84f319c509d613a8a8714d2136c53a42ad834a58f214ec1a523ad0a06ba582811e92052c7274281828a04fc719427584ea59c4530427589e2424a128c6a30d560c8a116c2d3070906660318198844b3ea46be421f8d4e4e320f3c3b529a9079616e89af10d244e20e8c60f0b59073e2248646837b00d4899969482735804aff8cf2825702441ea8458824f1aa435083208243118c0cb882e814b0adc9f740a3a28e0b62033d147245500b606a830280270d141c4400788c6033428e81550ede1dac3f9873d0876001c043401181ae4c92006c04d1e71002e2219344800b00140058f0305260a84b8f97828017002c77f80050146384c0068f0b052a3c1c78980130149003600280a30019002e01680df1e0e001414a8f0b05263c0c95191f2800b00146cc8f0f005a02bc0058f031e26119422f8f1b1e220ea4b8f92df1e31002e7898d991e1e384c23184651e2e3c6c2f881bc800b002c0028f03001b37d40338efb005a03140568e13044a08ac8f08f01047608fc7838f1901be17a47898eff1e1e048443240058016019c77d802d018a02bc7098059046a5c7c1188f071e323c0478480df06ee3c4c77f8141030e004441791f90e5a1f7c80e800d1e1a001c0028721043a218c9708f0e8023019c77d802d01be3bfc0c38e13028201dc03a8def024d003601680c5015e384c80e806f1e1a106c2028f1526a23c3a005c0671df600b406280af1c2601647858193001a3c1c06f8f131dfe05040058f03060208e41188f1900223c02005c00d1e0e002c78580a59c26477c780803b005a02940338efb01be3bfc0a08f130326031402c823f244e38dc78c81e71e0a179ca178731277d00360058e13047608d40068f0103ba3c0a006c02d015a384c11a82251e05002e785812b1e06073c0058f0d1e26003403b8f0503ca01e4788802d0152229c7808e1302725e02005c1cf0016000c17c80671df6064c01680c51c26074478380df1e263bfc2088141281e01ba0e8c1cf00ee3c1400582f900ce3bec0168e1303a24f5c77f836b2471074610f87f1005a02b4709824104763c64a098f012972074210fce13082236920e7c0671df6064c01680c5015a384c02c91f90fbe3c4c09c81cf1e0e3c34120823b1e323c04a5c940303a33c3c2de82ac839f384c01680a9014e00346b581391e0e3c2418783172b5e06660ee93ba827300b470980df033104ae17c80671df63c2c0c9802d018a02bc7098059025608c411c82351e023c647838f130023049c41791f90e421cb43be800500224074037821f1e1a10142de93271e1d049e0168f1300ce3bec0628e1300ee002c78281271c4645b47868733203904ae0338efb005a384c0a08eff01be0bfa07fc4e509e231b2034c3f722c900b601681d1005a01a415a921080d33c4c0168e132ca600b470980691e1e118407f85bd0bc63c6c14b823b1e021fac32b40ff805a4d0470940698bd208b2016ce131e0e) (ReplayFast.packedGroup 6 0x139c52d4faba442091a7d1c64d058207ec1b94f69abba29d465c84fd1a213d8e35286a90bed3ce6b408b270c9634ea798c1fd25ea181cadb4f238cee0762790d0e30aa93c6e369854b0e193c662d685fe9e2f181c2d44f15a3661a9c9c24f138c0e36c208dc15102353c4632e87089e1f1e842664ef38dce13647794f0d8cba5432785c6b122d13c260848ef29e0f517c89b4f058d86445a77dc60b0c2a2dd2701d67916e920a635f860b0db5133641487c9036646ec26685668a8b033477d411b82360dba187c477061d0cf61a582e5226a4444a10886910e604ec0c580e323d61ecc3e791f5225e0cf41b6877500ee0a4496980d51c0615140dc4f03833a10fa780c24920513bfe032843512dd3bf602985b3253d3bee22f92069de748dc7794ef986960cf2777cf63131a3eb2757c2df03fa36c2751cff11fda08d4730429f853e0a6c8464325866e0c9217ad43705e93a4e352869f0d5655c2736c0f924850c6635486a50bee0c6438540c9830a03222ecc1850bb1395e29f957c9c8f100cb374e35868a5742717c64b2e49388e232967c88a714142294b9b817a2e6a70fc23527ed0fae34d83ea9c2b1184ad34e138c3a5b6a6ffc07b252537d62c790ca9bdf031c791456985a64aca09fc13f0ad137ae0398e5682c706840b14d798d6635e2419c6b310650dfe1fc837e9b631924b234d6b8d6a4d7a6b4c6f125053546360954e976311748764bad8c9659225d4c64d1ddd2e8e32691f697370d7cb114b91ad1257825c2c3432e0d1f063e096bc96cf155cb2a4b5585d256c25a0d16508ad2aa635786b517390ab629782ac8f8f013c3e340c9819206e24ebc2df2af11d2e158863d26c5065e0cb874a87f72aa44eb840908020fec76c4aa99c6a2aa420a840d1dc12aa6886841b1dad1c8e39190ee949f141c2b743eb8d421aa41f54915822604446a84571879611420e8c2b30455045ea49857123a104360868601122a2ec4b3c9580821b045c5d1891517622e442728b410d821b64438882d12a22e6c4348837021a14fc6b48b85068e125c0e88aa902da130c1da83d3149d043648a8bb117221b0408b8ba309ca2d040868b67105615045aa94a3021a2d9c1a4834b25b52d060868b67022e37ac5d14a17ad0e148248acb41170a24545d4935b1552045c5d1810d16ce285c0d9920b1a862eb25bbc34b19452d0648a8ba90d6e2d0448a8ba91b622ddc1dc8117174614fc82f86b11ad621849ca883b0d22184c2d24db18c5204345b381171746375c5c28db11bd706cc50b4dd790121a8c9b24db1822e2e8c29f86b720be24545d486b1022e2e8c0868b670a4a2d068a58b40922b24546d2c627122f0f2c2da96112bed245648a89170c46366408b96609b330f4cb9d85b50d4e163426189b5281503b630680ec9b2f0d248d34d7d8d8e171a6b6c6250d0135ae6b68b9096831934554410d868a04342a08b911ada524ca458bad1682512c5d4857b0d621b1c8d491c917622e1482f8b55091e0b94abc943a821b04345c849ab8cc63a92086c34506d2045c5d1950b1762417c6b589ab26b604345c24d6b822e2e8c6b5903093572aa4326944b17511d4e0ef8fe88acb154499644958d9a4984a67956d056a3b521d7c79904e5043624786c109e214fc36e89ab10d2219c4388801101620b4b25952509aa12542b28047030e04ec08680d70ea6491a0e8ce1503a2125c08b8ba31722139436086d7122a4d6c1d7905f15522ddcaf683d317521934adc41d19c2a125c48a86f91ad20d1c55483af03a22dda1d7c3c9075d074608b8ba31722139436086d707ee57b41da83d303a22ea26bac437259a10d26b6c1171746139c50b4d6b868a35a608b8ba30a7e47245c24d439cea55dc8d74cdb844607ba076c6c907be03b2651c2e5234d298628384c0949f51dc5d448a789da5ab23ffc7ab0ffd045e45381170ae6245448b81c703824d744de870f0cfa1b4c9e749a7aab211fa453c1171db91c7621694d485fb0d8ca594117822e1c745c841178a9a153c52789a71762045c33c8601114e21cc3e788670cfa0ae448a8917231e2d9c1b683491016269c5d886af0a82152c8e8870b296657c45cd8b91175a1af45a0849309a60bf426a4a4f934e2ec408b86790c02229c43987cf0cfa245448b854f0a9a463c4f08b67155257f41a491d129662eb45a0832f1cd608748544117949e13644d38bb10a82152c3318b9b1722045c5d68b850c1614f4453886910022064a92961d2b69293e48b89150aee067c0e3935c8e3b269c5d884ed142d045e48a8917022e293c33c41179722298465183d30c0213642828ca3096e0ed44d38bb1114e219c4058869106e285c2b686c10a82245448b8ba90bb6336c22b871d1736124c26a811729fa0cdca3b8aa9115202348ae936c8e3b115c38e91c899b7152c2f44ca3922a0eba530c5770a961aec19396a6934f482c5c889a70a0e2e14247850b16ee13642a08bad0d8a0f7c8df880d102220dc400884714c2531433c8ba90c0215ec1dc91710df21692530cbad0a162ddc48a89170c9e272c5d48623149f1a042a5854f26ba293606e96a6939715ec30285d0934f2e4448a8917233a2eb4362854b0a9e1b2c46c94f70c02188c5bb92f717520f7c2bd89a70c9e4d742e88843106e39d455489a9811a5a9a4d3c8d90c462ea436594f716ee))) (q (ReplayFast.packedGroup 6 0x10d619b8000873b0b74a96435180ca10d2180c34b2e4244ba112c063047608bc75040d1868e0a1a05bc1f10be1028616e8f04800319840328001014222ac05d85050862000433080a1079222aa050c0a10002226a050c0010cc202dc21082250176041408583f700c601842ab88a109b2230445686c11f16123c43987cf06a215041ce80d10142266c7dd40a180de1ccc3bb888900ca018426980a108da06e47e8830106dd034606780d12495134e03787330e621ddc8038e5106dd0e7603280611c9e133c762435189b23e2c43987cf10ce202c36088890aae018c26984d506a20dbc1b6818701aa06e43ba87710e6247d4037886d1ab63a6ca268941073a50021a8c8890aae018c03080570692064c180831f1d36266c44f856d06a2403c85080cf08c24b5a450c55707ee230445088ac8603018c030834906020c7c44f48a180c21b0426f8fd51d9622840c380cf1d8e06e2450c06324960ae4aaa42258946000405b80230032089445088ad022a137c7c048a1816e0004460422589b2230445688ed1141000633080b7084201940308023003208942518115050253f4466856d000224644db81091e923dec2678f828003018400c80230946045414094fd0ada018c47888e9021200047b548e980c2006401184a3022a53f40d6806311d123c603080190046128c08a828129fa06b426c913510d21e8499988ff023e3d248dc894c844b108403180610046006411288f111f6045414094fd09b206b44cc913910e61f3c1b78349063e249ca26811f1c9e08c47dd48f1844a1984210806111e20a04081891f1246229c47f49238d86198403282dd222e180421a491f80c20a040818fa900c6018448f88e991d223fc18f9139069225ea48fc0630046248c3d882f3123e0b6c3ee492380c601843d487a110e61f2489c836f12520d2418f42258cc202dc4d1822511e3141405d42258d76018411292690501198686d8661016e2654a9a88f1020603ac030822509b2262447689468cc302dc4ca80eb084206b4a9a8923124a436c330913510e61f3ca26837103e20ae42b5492380c2018c18f834901d648a44c448f7897a5b92478c06129fa54d205bd155124654d4075894311ee02dc03194eb01d6250c0328019004a18743118993041e263c2b581fd0cee23c2447c88f20d1250e8aa8f610a16233205bc0bb0dc654d43659155016e141ca7c94ff0ada10fa491c50b01751b8e314900a8ad7018c881442192de10844bc861f0ad6019400c8025221e083a2b5ceff00c6433a210ceff00ca018c37184210ad623c68349047111f1734839456b92de15ac312897488430064012896f084215ae2de856b0dae5b6477f86e300ca018c44746e38ad61afc77f806300c22604491831f1eb223c432e8707128625fc4b282df0afe25cc05d86e312de15ac3578eeb12e2123cabd46e38ad61364272856f0dc53d662de96d70ad526064b7856b1dfe018c804821d0c4a19dca6594dc8ad725bc4c08eff0c5215ac3744eff9eb23bfc3714f598aae02ea7aac23b1d413bfe19b896f0c52142c77f4f2b838a5b4a792d7530bd533567928d390c263352792c60d0c0e3342203c4071de2558c8904e938c82191c1588f509cb30abc7494e47887244b2203c4071c8e3b9a719c2e505be2cea6d6d05b0dca418a6a6ce59251642da6a0c6272cb1075e2bd861303ad2586303912a90a71a849b847bda4f20c2a394c58d03ba16da2e3c34b0b8e1ca44144657a832170e9cf94708b2f35046a6407d80fa4422298c79b1c5d12ee7e294da893f09847954481a462121a23bc07300f23c9200ac56100291086312820e87d3117c91942fba266130a13ac2fb04e9055e0c78fdb06721ef43b3815687cb1ab401ac49f093a00d2150c48121ee19fa14cc4650911094e2bb819f0add093e25d915a83af20ec3f388470b52108411885d480bb075c14c824e801f165c12986428003003c7c18f7f00ba000207bc07525010176719805d085608e47c2405d81ee3dcc71980d308c60fdc7c0855d09061fe43fa873107ca037c71980d300ca017411c8f85085236b47bc8f872a460a849ab8281105e3df40cd807708e64a5c7b843e5830606540c88f49276e3d5207bc2351c6500067bf83f71ef638cc00080f7046a3dca07bc0d308c60fdc242805d0ff21fdc3fa87df0fda0f942678f4924b200a407b8f5500ea0644417828f05425dcc7c3847712c23df21f2c3f726060fa47bc85c5085a3e12000ce3301a6118c7c084c70aba000424187f9046a1f7c3988f731f3a156c0378f871efa0a04155808108ee5dca007c00f05263dcc14c8f711c664f9c88f400f9efe43547c1846307ee3d6406b84830fea1fec42987f90e621f7c0c5805d002a20bc7be8003001e0f947c390e51ef614c47c285c30cad14c61fb842b1c6621dc7c043e580ea3d5403b8f71001e3e0c7bf846307ee36242988f7b07ca133c7ba8f488a630ac431e91770a6238042f79570802b117c06b8015253136b633b8f731c6636b411a8f6a9b5b0ad4120823b1f0a36b47b24f178af607f478b501d8c52526280cd4490db1403630186bf2b753f1e92e83289f8b13d42788aee97b708048b3488fa20a223c8534a1f943e2f6c51584df14412f6e27084f917dd287e50f8bdb09da2f927dbc70b21d21c327d8c077052247e27d6d5dd1996) (q (ReplayFast.packedGroup 6 0x3ac60e8421995232b43f18ae916d60b7c10082ef0bda1804b3c8caa81d71f8c0758421197a330c5b78aed19761934100964d09e235aa210c75f0fc603ac3ed81230a7a108482484bb0fd619345ed47eba1b23312210c82b0842193457b8aef0fd62baa210c53d024610845bc8bdb15ed108629e8491024655cc43c885b076a205c435943b106235a4210483196ea582c50b482b99a2331465987eb8a7a12447c5854310d2200440c974c8fcb048caba90750ace33323f1d14b0d3204a4a71948703be1f8c12ec25d1fd20abc38547e3a2961d86094941a89530d1c049948d02fe10e4ae240eb8ebe1f6c09187610b2a1f8c3b380eb19862dbc576830319820804254916681d71f043b381230a7a12449ca83b508a210e407585412aa51f8e0918cbd19a22bc4667853d0c9635e465947678c9a192457a45958cba165433c867d0ece15341f6862b07c21f0e2c797468ecf19742b992ad0e121b4c87c4761a296024cb748129235a506c901475f9856308429e8b472ace28ba3a8c2012c9a459a37bccbd16e6295429e893d19651b8609191668cc30d2cb8045318a6253b2310ce7503f60b04298c531107d15ae0009757260915a60f885688acf1804b3c44d581b21c62269c60b2c49116632e95468897163c3359546887b16bc35644359412080452a4421ad222bba1eec58902310d5e283830686a3000495b43078a9615ba163c54b0e110afe22587ea84333eb47b441238de61bc461082191846048c0d6974e84331bcc10c8c0b0dde30a43788c2112960afc61582c70da2309c30586f312961bc461086ef1852086460582bf1856307c27282c70da2309c2648bb502461bdc34786830d161b64437886710e2211c3d5882d043a531c18382a31bee06241ab42c780021974126c7e304990afe379821918161bbc61484c9176a307c32e94992416468c15f8c2706be08741158dd30dca372a15fc4e7145d048e00086f10de6308410c8c0b0dde30a40918c2b0d961f8c4a5865d049b4da4ba9822585ae19f2091c6f30dde30a43788c210cba048c35095468247000437986ef1852086460586f11842307c32e894b26d215943848361231e08943008122844b1bc43798c210dee1a0c2a0854b1846139441542198de62d1c3798219049a3074611822518561b2c37b868f145e04242798f0f05e509363798a2f049a1bcc611822518561b2c37b84cd09ce307a126c6f10de6308434787a1145e0bcc081939109b21bcc611822518560da43778c29087a09342a08f0c849b1bcc1128c2b0d961bbc61486f70ace20c43e7936b2375089637886f318421a3c34186d7044a30745178219184613fca2e81030a2a4e42112c6f30dde30a43788c210dee1a3434186f50946089471f8d6b0dba07c44348801095e0ed404c8c252d222b140499488844b1bcc3778c290de230842a582250d463c42112c6f30dde30a4378937f18410866379821918561bc4610854b0dde30a437b8a2f2ace307424b937e84331bc43798c210a961bdc347856f0a0e28bc60f952d1839074e1a38ac482ab1b4422c87090692193c19d86930c6504b6b97818081d71bc48a240bb878612fa020c04104ca074c042922d049902e61bd84d08153000404994e3059a0b549d9817f00fa5ba422184412e5600bcb97406584465aaa00cd6f10265000600c950b000101861c883bc804b123c3af4019804a265403280250032472c00040238212391200cc98709f200042898019039202ea00cc0610046006408a87c280cb0094a9a4063a00a41bc2b0906a80bb08bc6a940258002018c030802505a601948b9856b0d3e1a640138332804b02e405480630032009402e83330412433c2b58625118e36e4051405d8002018c030805d0d3e1a64013406580020d0c00c8025268e1bfa02ed1470001015e08f82dd2b79009e1ae83288003000421a92350cc2009c00080b900ae25a4748822500ba3ae202bc057000202e411a823109a6373402ecdaf09a9015e01383510172018c6e89015209a13441129094804f0d4405c84d50cc21b847c984d1004e134c11a823b1f5d009e05c84d50cc21b847c984d100c601840138e4d0432392a013c0b909aa19843708f9309a205c40b28351084201940318057004e3a6474e8e5f1c363ebc16382bf00ea06349548737105e118482540278172135433086e11f2613440b8816507ba10d400080650ea208bc7598e630996009c17c821d066a18844d9402781d206340328eb301d604b44e387590ec23a348ff87670fca05547ce85191d7e009c95c862d1c32017475347518172135433086e11f261344000816507ba10d421080651d163a1c72e84cb058e0afc03a818d01d218a419a82f92412118474746e186a202e403095110ea225a426886e1045e54623a8c14b028a08c47a246e180c2545a330c02507ba006410784350002189c19b44d58aee02ea1eec3dd00024e6c19b43dd86a2108405c80a900c20b6446882c11f4a0f747388fa1028a407a269c35100c6134c0a2906304624252269c06300c23ecc1188fb887bb02a446880b905b20d4403080250ea2134c0ba82551c323cbc0a283dc89a700048d48336886b009400c843500c602a405c82d9041208f221ac347086a04a437f443580c60064012823d268e452a1a8c0bb2a6a10d4a7b80012a6a10d428586e106a1) (ReplayFast.packedGroup 6 0x265e8a582f91ad62f6c0918ecd1971108607586bb229635a4210898b8b2a1d9a210c42117b22f3c2768d78884335a407586bb22961b4c4c5870b0cd210824c5c3630843360426c84211316265a6c0cd6b17b6230465c4bdb824636045ed81231cfe2de26c0c1231cfe2bda6b4c0eb0d76452c4db8af11ad2192c2ca8cce9af3048c7668bd89ad7048c6158e7f183d35a60918cd11cfe32ca6adc835108250e26a9cbd9143a44e45e74caf99a24fd46624cab835657541b34ca9985631ac1a58bd8994f1c3c0ce888a994707e40fd8b7297370b7c5d64ae986f62532528ca5514122874ae48a5893c30d74b14892693bb153c386412d825a05fa0dac1b50719275e8eb8f56938f07c44c749bd96f228242768b6c936f334452a84ed196526cea68945103e2040c4c749a98d62048c8b389a3040227c24d1c84f0999266e358812317aa194c5e749998a0e536202bc6c900ad26561a581b3236e328a4c9cbb5158a54cc5a3498fa766549ca71498996e214ec5b74987998e14ec65f497992f22de24c0c347247925fe0fe8b5892f71a9c3558f1892f3080457b4975834657924b9c54f12e25d44491497185ae1f9449196a28e4f3f3c393872092df514c78b42fb8aaa02bcb8789428003000417d407d800201f24b2c0011e490f9600083e4806b000401a47c780021f1a4a6c0011f6d24560008914871700041c545eb800217aa3dfc0010f7d252e0008d988e07000438142ff80020bfa4a3c00126e51c460008710863b000418e400d80020032052c001014906f600081bc928700046c0493b80025bf2470c00111c124a60008fcc85970004165492780025d4a492c0012ebd248e000935c923f0004874491980025baa47fc001137923ee00090fa91e30004b3448e980025a6a468c00126dd23360009296918f00049f648af80023e62456c00113c1226e00093549113000449d47f380024de23f2c001231d1f6e000915e818700040614751800244ca37bc843298d1b868698eba88430004b59439f8b4e22bc41f41d38c0e5722075c39f03a61d441cf950b073e03ac9cd81d30fb6108437087e50fe61d9c29f8889024614fc5ed86f691131d9c0918af515d62a6c905857d091e0b7c9d78af28fe703ac1cf939b07b51f969058cb116e2123c43646e1a736048c6328cc515e214fc3708ccf0c961bec3cd82c1113638ba370c6cb0d6e1bfc9b48b73068e0d2416f8d8515e110862a59445113e1b821cfc1d3073e108215fc0010cba509422482bf07b61fcc982439f81d6074c3ed81230fc616741ed87e50ece0e7c6658af711122de21cfc123215a0e7c29f8cb119922dc43f5848f0d8215f44eb439f8ece048c42d887910d650ec3f588ad0afa0e7c460caeb2d222db21cfc123091e1b0438f839f05be180470148ad824640c465b47eb9f1632c23f2ccd1198a1fac5788b73199e14fc32587e487b7197422483db2a8e07b435082af26d122ae8b285fe849b00041a2865d284a1bfc34c824c857f000406080af017e0afa450c65d255a1c241a486d322222f4a44fc0010da626f244dc1f916e5222629f8bda87eb092c1fa430786da092415c948683a70c1c612920b184e181c61283070fb603ac9058c270af646a460e8889184614fc5a3889b0c9a074a44dc12310c220ec0fe85a69113000436585651296152cbb29372860f30940758c2b183a22241838c231c7e14fc5a387e32cf62b12183c0010da615942a58307058e15cc38683b50cd20d949aa845a911330ac60e8123176a16746118e3f0a7e44d44348bf50fc62b122cec54b2aa50c1e2a582c7060e524c32e84d9184e403461440eb81d6542c2ce483183fa15ec16e954b23d91676075859d183a1d46654920b19561adc8a58b6b10562ba239ec0012536153c4f0867d0cba26a49ae46e18d9642dc78185728b3b03ac35b87db0246452c2ce873d10621b845768cbb16de19343a8486d85be048c663886d19611b8629e86f70dc20b7c248812324162bcc575886da5ea1ea432946f782462a6c905864d0dee2dd2418c6cb024632f46328af116e614f40fc970122ce0d243259369199d1cf60918c2518422b14905853d0c9a309c37bc85b107239d22cec6b72296048c905859d0dee1d8426c873d15da32bc5b78cbf0402123c36282df0af64b123b0c0010d965d5c94d86b70dd615dc2b7832712765a9c1b193688e7b482c35b914b0e7a0b7c3b0820105ea295c415d2f5103b514c73a42f58a7a124408482f52b051d8678489f08e7b14f4248920b0d6e452c5ac8a9b16ea19342bd81fb058239d43038373107a020c403881c8b3b30945628b47184e08045178e75021254fa075c0eb0fc6167460e8ca915d21d7c653964d0c9a048c5ed8b6a8b3b1f0407587e302461d7c2ce8cbb197a2bb45b7864d04021cf4528459d81d61f8c3ed87610b3a334457b8b790dc30804326853d0dc116762488123105620c432687671536132455889410b3a5132418c53d0922048c43d885b2ae6207c43583b5287620c4a3f8a170a82524ca458bd48ebf4a6c3af482b80020d1437f8699230a26445788b730ebe20ac3258ccf0cba04649b487090c822e6c1b0847501863cf48c4482b8a7a124409189dd021229523b0cc2518562b1432691bd168d1d7e00083450dfe1a64bab81c91dba153c8c794d70e2112ee3b0917281d7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x463407a49dd8da60d944ee47678ece53cc66e4a6595de337c2768a6495df13e426f8a7095af14ec29f8ce694ab193ca59497f8c025262322c4f119bd0df654084f114c5008e2b3859506fa184454d860b18aa25fc2828d1319ea1b040118ba686fb159c56b8611153619141be85670c16325c0d986010d020ae492586c114a92b5e3088a9b09fe19121c5d41328060a1a1bec37d15ae474c3838edc86fb2b5c94d860123a6522c1c5897306fa1a0256bd1cb0e4d12d637984b49537182c54447278ace1844305872694ab182c68947279a2634b45d38a890e4e33d2322c60b1a59165630886150b2907b60f6864494a30d140c04a4f8d76125c3564a4d879210ba4dec6bb0ea224ea4d4c65b0cf1266e1b180c2932f13b42808c1e8bf31a9c48a84c08b2317e42fb84790b21264e29e853f18852646094877e931755240864989949a1a024bfd29b0c0225fa4c3d19b0aed25fe2b787bf0aed25e63e384c292c3258450584ed16f5258626f84f9141923064448576915710e4b4b4761892e1d8243ed48b08fa3a92436c6f317e91d9e27684df14c5049e36a82a90556049a3b0c6bb10f91726898836c896b1bbc62b443585720d2417d4421827642ea1b8c53d092212d43d84357868e363a011c4f900450c6671b95a085f70724009425b91564d12075c43501d5045ea03825a81d703ac21086cb022e0bec24b89910d7615941ab837107b60c642e4886c86331b2c331861d23a20c64805831112c117263b388c1132e17243038b7515e6334c100965705821e5c71745c98b9207ec160853119a61d8452c48c198462b145178c270ec306cc6a142fb8842045c1ab837113221b2c17d88c10ec221b66058b5918ce25fc63482df1e251d863b386b110da1d82460c663292618748e8835920160c44b31855490db1d9c4cb86b10246230437d886d0f524bd4af548c18a76261c303897890db1ac409189a91536587c50447618246308c5628c212c8a28ba17dc6cb0cba50949b4950d06ca0bea38fc64d2c3d045e1b8899108421c7c1ed832d022e402c5ac8bc318d21804ae4411781d60dc435d84210d961c7c2b2811713220d5c1ed898b065a402c3008a51132e17240d981fb0582350c2988cd28e3f26441b883570e3e1ac4091899313121d846308c6316b22304633476193220dc421083570ec21d9c4c9871f0d62048c196900b0c0225e42e4886d2c8a29424cbcaef198e188466441178d96198c30e81171ec625862d685f88ec31b2c32e93691956543238fc6b10246302c6118bb5158a308432681fb058214ec37d91510f120d244b091d1184d0d5e075842106ae141c3b045c995363abc57a4371932231946128af1058217246628a5503660dc43e487a12dea2dca2e4cc6513222bc41608c2508421b2c07581230a0e0d5c7e58a4f233a32cc65e8601199a4bdc24986c504162dcc65186b505be5bd43d2879f0f0e1e6438f96f91c5e17242e58ccf0cba41fa1fac34b07e9264ea498cab23a126469ad80ea93172d1c5da8c2703a630a2436c6b119622dc4249886c93132ccc5e88bcf05be4bd424987a9133525e65b78eaf198123b632e859f2a192306249883090c7219c36c47eb85ba17b2210c421086b472c0754421886a108452d473da9260d6479045ab8af61afc35788628b3f153439e4435884203ac21a935b13e110d65048a550c9a10d417792150c0259e452b45958c163332210c595084203ac2cf935b0b5631ac57b897916f2332c615921705be06cc29d87a50f46330c424834919520f6ca598cd70c9e1d7612594388b574d6c10c85150b561d7446087c910d244e4a1d87eb196a47441a491bb18c123063d0884b28d24d6c4c4849707b64e448e4810d02da092c9a784390a711d765a38c23183e080429d86c1283e566461045ab95362bbc5758ac50a7623b4acc8aec8b3f03ac2ca8421198a2dcc29d8cbd184a32bc668851519664e4408188ec8b2b10843ae82f90b3e03ac35d914b0b2a2bdc5bc8ca91972537c16e90448b2b1d742cf80eb0d76452c091859509da26f45ed8aeb196e15f42d545958eba0be42cf80eb0d76452c89a899310d2219c3d987ab0b2a230456b953316b123065bb912f15d6092c65b475d8b3e03ac35d914b0eba165494d88c08b3f31946688b73136e32cc2cf82dd023e50841a58c2491831b4cbab889f0a9e152cb53808b05fb248c17e80c28ebb2ccc5588bb51aa60804a24459f81d61aec8a586f9132233445788cb317a644e4369889f0b2a21a4bab854f0a9652746128ccf0f2a020c045824b04de248c9084421884203ac9ad859f0eba2304657864d15ee13fc57748c19182193456b8af715de228456248c198ca33446628c25114306cc9f0475d8b3e0864075935b27e2048c3ae86fb109e1ea4434913515ee537c5bc475d82464f6c668459f81d64d6c46082190eba19343b38ad715622bdc54d8aef158a197436984cd29661e841a492170b3e408a3aecc6519a22f4c6628b7315e2309436981b3099a192c3d08ccf242e2284134875c9183086407593f113164d6c091884f10d235ac6bc86d3118231ac5bc89a91995230689c88c09317048c6328bd3198a1b4c4d14421884203ac35d914b1ad236044c589969b031aec8a589bd1b0213b46358af729be1e7c3d58b7718553606091939715d52f6e35d914b0b29) (ReplayFast.packedGroup 6 0xa040988b749d4f1c9c36186d910d21ecc36b8335154e2754718c5151d4d2a9eb8587270c4a5a948638e3120122a9a115cec71ca21b5c19a94a91d7e333c28b906d289639b48518e6b045602b405e82b329ea585a088c11302222382763ce8f1ca21c9c36186d910d21e8436b83351d8e07c4b8594d1168a2a6412590c7218a189428a4ec79d1e394436b833529523afc667851720da39b48518229133e39ac01796ef026a27bc4538ada999f1c9c6674ebf9ca23a666a2938502260444b2088e0999f1b5c6674e8f8ec63942667c625199d39b61188eca9cc718948384e519cda398c39386c30db2219c3d58e8f1ca22e32747ce6d1cc61c9c36186d910ce1eac43487a105ba39fcae78b0b13f658d48d3830b069208748e88b229cff1b0c36c89b390d21e8443987cf136539b673187270d861b6443387ab10d21ecc74c8e6d1cfe3a3a736c6491cd93a9e36b83351cbd3a6636186d910d220dc0fe94ec9d1f374c5bb9675152d398e39386c30db221a441b87a11cc63a3c57095c316c53a3ea768e8d83fa07ec54c4e638d863a34524935b1cc53a363938e7f8db221a44258e7e9cc7398c63f4e87821240b273fc649227615f4add8e7183e20ed46e54e6d90961ecc393913b0afa56ec0f883b51b962752210c0d70841398e63981e516c5397e4538e5d826e487c0cd8b7487c715fc32883e30ba139465098b7716a1393e1d584be824f0a9c09349598d6a2562054c3470151167e2a5859e99ab0d0c79545958b2a335214cc0d90531171e35f85c6862f1a0c18b4c2788ea5dfa0ddc0d70375196606786588b7718942dd40658b260192429c62710a5093e1d2824e8b17162c613447780ea11da726c31b1cd9392e24c9694942f14ec50b492f8d6a24ba410c53f1041268637789a091e30d1447843738c9a0dca3c0c2970f013916afb87c486ff03341bf44958c321252329c6b10ca50c5e37a83168baf0ae42eb40d581aa5612008c18b0021001e0c8800694cb29948084e1b8d6a552a0ddc18b0375386637991669c071934b2d494bac82252a6fbc3c929a9374e4f4932f1409372e4c096b9291936661a58ad29b035a34a0c4687a0721a1c7df4a458a022912616cc2d09be13e45194c2d946213b46164d7f8d4625ea6bcc50109d229ca6b5c275220129162748a4480ab024402a4d6997c214fc5fc4d53963614fc57f4cd1aafe334266fc4d90aee09d2617cc2f0a7630c25f8d58f0a7e2fc2669d64f19d93346ae08cf0999f14448804ccd83925cd40788f5689530ed42544ccbad3a5a825c1cba10a7e2e0a664c135243e126c2604cc78f52570a662c4f1295d32f636086c317d516ee1e785ba99630f2422d4caf8d561a94a588f628e4f1f8c3934bff8d861afc5ff4bd5a42e53445de4bd3988a150c61f4b4b89e256524eac10d16ba2d2c54f932f166d1c9e3938bd30c0227541e48681249a5a2a4ead1cb0e4f2f4c3938bd51ada03744ea4bd58c021c9c35c8681249a028a393cbd50e4d25e64bc8be097ab32bc3008bd4995f4a6c30083451dba25cc2a7854d0fca19fa5fdcc8f0a7e31ca4b9c70712e50df66bf837c97c72fec29f8be2832f11c40cb4cab99562aec3248abe9957192c3268c009047208caae8c98995330f42768a369947511c57f864b19ed31ae377864b10b510be1e49697275210ba5eac6790cd21a048cd82d90ae65d3c4c44bd397a64a6c300894b18d52f4e5e9876318d52f4e2b38bd30ace18545ea81231df6581c2ca8601289a07c42db85791282123c0fc8aea97ab008c3058bd498d7185407549139da6244c76b840f1dc1215e300885698d31ca41044c678d1a12ba612c6012ed125e629e8bf283331e84ae14027817a5752011c02726b6309401180270dae18047af962b0da61ae494d95d3066e25e40cc87dc984b009c01183d31849319637986ef15a5310e7ba90bd06512e3e36086bf171d2d9e5b3958d0a7a2c42614d6f325f21c22613c3c50b692dce0468456968f1b4c7e3948a8b93012c02781808b6302f400c40678b0e533c1d095cc804f008c03383cb004e008c8ca8efb168e16c2033c02300ce009a2d8d29b004646545e981f10da61ae436b860100ce16c402991db078a23ec3568b7306920d9434086790572248c38380df0ae614340ed85c92e452dce4bf86d30c0252cc3868f1d16e6128401782a12dc52dce94d86010aa6248c34080dd08ad019e1b18066968f0d8c8ca86d306ba522c94d860100ce014c1e294bf11f62d1c7af8fc680cf1ae40334027804618042f8802695eb06a419440278046465477d929b0c020d8c4bf86d3004e2774bab80c30d02037c06e974f2939009e36b850d0046309c8ca860117a6581c2db8af5004e03bc5b983372bf1009e36b8023232a18042c682a10d521a9c35c8026984f180494d91950b6e163415086a90da621f41ae948b06523f1c09783258fca1a02013c6d3004e0c92033c6010d02019c22d436386c619a4a594c258c0216ea217d177085d302e2c487c497b74cc42b949798c025cec35c929b0b6a1a9c350897897a7581c30a84df2bc52f4647085b481ff03fc63e84df18e12f0eb798678976b443c0258e0108a92bce3548af296eb3b2c7c08147204d2dce305861514ad2d1e39490f72eba082257ad29b0c0223462dd83c511a12bceb1585b695e3337429e8d0295df)) (q (ReplayFast.packedGroup 6 0x81e3a78206955f1ac4a2d441f8de21bcc62544198de21bcc62241dba582076a20ad03f080a40ea209ceef028e05047a9440f882a103c20f841308323b62556caaf1cb510562078aad082a10347784aad9dbe106c88c441780620f62207caad082e103c2088ef4882f3bb420b9128931b263472d43198cb6409418c90288f87196c3e1458d8b1a16e2557cfe708223f722face370bea0762514caaf1d35086610c95dd14512ac685181451f752abe84e840521412ab688d9115083a3b6a553caa72a363a4411a9062954f42547aa904c953b3a44840840520f52a5602883d8950b41a4202906a842316cc1084a1f943e3a7c2008e9c943f102420d90ae92273a848588405216917962f285ac8b87170ca7644079226101a50dca1b143e10742078ec2943f3b3c20890ea8e471c8c50f95511d9128a651484fd09c629d2514ca8709d63442512d2f727d25432510c1fb0a61287ea8983f91d8518ee358863a943743f4764841721cd285e3c182468d231acc430883b07721694348939493df3a049118e7c93d7167c2b949d58a0213a453749b3906e212ca0c961d28e1265e9a79439072611aca5e49898d7e1b0464048e78d82567a45ccab30a7e2ae23a1d2171771081eab28be0840b35141e98205040e0002254c103095101fe03f88ad0e86030a42ec57702e2116a3f4ccd32c9e14f468d45f18d4a3fa472c870a89f313e427a84e916f513e65b684df16d50ff62bf85f0872b2a7429f8aa2869b124c70d4331998a2dec2728b7e86132d2429f8b4e8503211c2ea41f79c0210c20d8c9890fb504c62a18a1681cf04c407381b1145213b45f641b181ce06c40988a7314ce35e42728a5908a62a120d8c13109f213b407386c309b21c9c36b8ce119921b6c43487a109b20cc4086945102060a02073c1310dae039c50f81b101ce04c451084e5144a13a42298a1c836304c407386d7143e04c407384ed0a0213fc5f48453179d0666377874c81cf039c098872703621b5c45c896102871b0c36d819910d1039e098814301ce1c9c10f84d903ee494c0f88f1481cf0d340a181b102621c9c184845301ce510453740e78d861c9c36d88690f66039c6e9434d828606c44f7956f1491050e09883950e4e050c4cb8131069a087e26c83cf043e12fa1cac34d026213fc28084ed0e4e31f43618c612716040c36d88690f4251445ae40e78d861b6c43487a128a2494c43387ab05ba301407341f7941213a450641b182624d6c4b0872707fa06c2073c0450db621a442586ef0d5e15f49b093df03ee21740738395259e4b521fec6c313661b6a184d5e90d861b6c43487a1106e1364a288103098a57746c083cf1995050e36186db10ce1eac172834b0612050ca90434d82621404393834d08a603aa1a6c4ff09da1b0c36d88690f4220dc26c95e91a1651440818d8083631b5c098935b2d8d04c6393813103622f3451483fd157e0d3408643fd8262043409881b1177e1c9c36f88690f424bd43b18c0083630ff40d887270d861b6443387ab10d21e84098810d0e4e2754ae18d9887fb04c408681b10e4e39fa0d8c7270d861b6443487a1026206c457295c302190f8e1e29588836304c40d88763193106c609887270d861b6443487a1021a06be0fe94d0826304c40d78727036227ac36f88690f42280cb7a8a1a836304c40d78727068e06c4a258a2683632a9c50141af958a04c43938ac9155e1b7c43487a1035e192c54a8aad0362252c1e982df0c2e4d6497e8abc869b1b7c43987cf10de1e1c1a641af955e1bbc39390750dbe21cc3e781af03622a5459a91af0a7e14f40d68b3b2e9e2ce20d8c6df10e61f3c437878703620d3616091af03f2091c0a383fc83632acc7438aac835f1c9c5648aaf0dbe21cc3e7886f108e1f9c43487950fd2239c4758a95165e0b048d795fd1c5e06c40d781b3069a07c48ca85bb166e57bc59f8b3307c60f7c0368fd908451fa636f88730f9e21bc3c388690f421fa41fe9217155a0b0456d91ae8fd31b7c433886903e207e42dd94a9157a2ab455886bf0afe01b44978ab5076a0f7c3f44aaf96622abc39386df10d21e84b7a8bb295932b2436f886910de21cc41b87a10f0e1f3c7da94ed15762cf416091af05ee2b6e0a3824695932cc45538bca958b1d8c098872726b62b1459e8be11d0e2ef2562c6df10d2212c41b86490afa4df47389418954f15f432481fd26f9275636194d10e4a08bcb0145f187be1752269c5151e2908ae31285f08263394436186d7066a1c9c36c886910de219c3d087b30f0e211c3d581310ec608ac0f88f5f29a2134c9e98aa71ba62b1439386c30db221a43d986d7066a144c72f89d4958b1894340924d2e3a5c3c444813529f92a9e728919515b5134e0f886c30dae0cd43938ac9154e4654562932f09a62d4a564d70b0dae0cd45038b4515322a9c1258b5900da3aa2115ce510dae1c9c19a87630d861b6443387ab10de211ca54822b1d7e2b242898ac520da39b416090a31cd64332564ce510ec652a456d4ac5958a27f45688b7716192b162bf821d1fae175456283df15912b6e39386c30db2219c3d588690f661e8456d8a07168a27545b282e50f212b6e16e95c315b627bc3c88ae2845752a431293dd1cc504c639386c30db221a43d98e510dae0cd47478ec7045607c47af92531ba63a9c9e98ccf0a2e) (q (ReplayFast.packedGroup 6 0x427423690a49e0b10e42e14f038d6a577a780c4d9232e09d22dac3cf022216d277fd70521ee468a77dc8190a413bc6b1d87088a671124b1343aba5ee38041f883ab0a653bbe70091db08a12ed694a83cb04561f147af8bb511c1191e2c480990892191a776d2c90c6514ae295855491bb185c45a40678daa568c30b94a900ce014c46e4ee9892e3ba2686c6c10d7e3432774c6bb2b2e571a770c5892a8d0fae1f591db0b693b7e5b181b314253b6e113961506a90f161e283d711f53b6635986b5170139e69a4824b106a338c902864f1cf24ba25aaccff0a7e34da45ac6d520523d2c45a40bb892e2d5405d4ed783fa51aa648cc750a7e3242769c1fd02193b3e0fd81fd07293b360fe81fb15413b2e0fd81fd13d10c8e01782e906453b261008ad49d8f00648c681329d87154ca45491984020f522d2c3b90b491d3e35386ab25f50f56302874e817702ec48c83d502261312760cba50a7e2e1a4e5cc790a7e3252402c53d091e13747df428991360a222d2c3df0d8a549481988050a82211c4e58708825b04b42d24e59891e3962096c68d025a20f26d1cba5205e2e1a02ac3d500a9321622181ec96fb32145be49cb8c9e272a649cc770a7e324a3e9c7d300c104b64038e56811f023c09648939b46353c6d488931b19195e21c83b50cad3acea35810c92e325c42cd8df901260d1ca718c0124b537e6094914a92e31b5c16b80e71bf2166c94d941b0cba5264687877f2e1e25c431593cf085a4da48e386a1119a2c326fcc2d701ce506c3bf970f07b64f3ca334c01812244fa5cdc091224d2df6637853b18e10d4635d8497089226d49c3937f02be0d44aa387011d252d2eab58b7d16fd2ba61e48f768bff2d2c60045f78bfe10ac2fb42d785ae0e1e4bf8726859f472c167838692cb125c4f042cf837e07141a29185238a0b3c4b24387a8de0e1a4f0c5512eb10e1e1a28387230a3aca16bd1cb05ad1d7e5cd95e885af1f8c16b4755868a46148a6809327663d5c0788ec12dee551c383937e871b521c3aa94e285af0d1416b81bf038a51b48e28ae912850b5e1a286d705ae0ccc1c646738aa219cca4842d78b36082c753875f068a1b5c1bb86ff1bf236ac6dc859705ae0d148e286ff06ee278499684751be211442b18e1b1be53ace1b08eb301160b3c4f04eb3868a3acc0c04ec1a38a1c340d28ee89d7f022c22b4eb39eae03c4b72948923ad3aa6077963091d30ccc4744ea7868a1b5c90e4b73806647723aac1df04b91c0e2d58b28859f0c74aab41cf8cb640a433e81290ea9058694d8449059e45f422b804d011a0a1413f867d039e1c0c0b0831c930f19741414971ae1e15dc4c388af0d421c2a1bdc64f13650b3e22486ff0d3a1a6c29985392a8e06945b9831c83870b3ca0d81c306f625c2167c5730cba506caa2854d044a0b3c061422d86920ccc116456b8da6277432e94250ad538de2c7893a9a3b40a471b8d1c9a833c04086497b817a0abc58646e182121b822f8c1eb0be1164e2c9897a984f1a9c61340bb893202ea429c8531a813a8635891e6832f0a8c0cb4e9f81ae4f0a74ec66711e12d1e1ae8b4681730aa405c48318d6a20c2103c20720e93a3e0fe92528cd719acb104d0f9a3a3d2c8144a739aca379c11d8dc289ff343c27284ff14e51a16327969e862f0c5c342874c998f331c41f43ff9d120ffc8344385868a0ccc1c247eb83fa1faa6a2d5db2955319e15c8eac87d303341f446838d5e319c43486d90d064ee2633c80118cd336e2478958999b1974a5949119222351474541118d4e0444261412d803a044c096497b85d2336a08bc6d5133e096428f8117018225ea18fd6e124ba0c7a4ebc1c9199a275a743c625215917ae1ae86d30bd539fe21685769ce30b941a04e6d885a15ba731c3491151397eae191c31051396e2bf92bc839719f42bb825303960c7272cc541237d390e72184fb2be9120606684809ca3437486f84051d81390e5c584e916e1261eb8b89869c3710b42864c6798ce213a6e9c60126ee1c9a6ccd7131e450e9e203843301d5078e1d381e29b032c7c3248b1a9ad723841f24d5b8d5a07bc3a84be997d254024cdc365133535164888e9d045e3aca68ec65d0da259cc12dc58f04b5344e13696832bf9338e6ad94ec8e0b1c14383856a99c3462406141e383c64ce2669cc531872136c6204ccf84965024a3089a09993501c12e4cc586be5d82654c6c305ca50aa63ecc7d19511bde303857d2ed61bda656d34d19f1320610e8fc298fb13fc2728a3298034abc6784bed9a3234dc26d8cfe845308a42fa872897d35a4c4fc84ed16112f3626d8be483d308a471b81e902312efe30093150e4d2ece1eb85b88e9f0f7c3a74b3399c633f41ef8cac8ce3197459993688c8f191c320867127c90c8e369832324ba1c325bad05329f52dae37986ef18b92d7628f82130e152d660ce870c967f28fc1a58a2a966f154cb7f4b33a60e1c22598c9dd12452cbe2888d6a961b0c7432149b78dae27544db4ae58d821afc68946858d0a2aba56dc57b0ba507de0fb84508edf3be43b7912e95af09240e74ac985ca0d2ca104ac58a7e313255fcc130a7e303255ecad71a3a14f4677476f849205440e7405180a21dba4c6d3a325821902209c413131a390a55cd3e90cf12ad68ea83f2956714dc01a85348e9f15ec2e893ad0b4d) (ReplayFast.packedGroup 6 0x143c9cc4533868e2d9c29989e30c9e22ec1ca86f9242e1e944248a6522fe1a9c2bc97410c62234421c96ec94cb22ec1a383951ebe4a6c883868117a20ae41e592e52a7622e24f1cb1f0a7e2c0a4ebc34713ae53146a949d7868e22ec5b383db241619e41ca82df0df218047678f311b622ca245dc34711272b1c29f8acc8f4f573c17b82e307370b043e787892bfa46bc1238147031222ec29f839a8be32d6c29f8b608b6b137cb9b43af89ba54ba01ad4c100690c1e0738ca118120d2c62e42fb81262e12028c05118b508fe19b874e841b0d2c08d40d18d6a1bcc37d87bb1c3207c411f92e905720924068411b8236040c3d8879f0f4248143e4830725d1046e0498347276605fc0d6811a80a31f8c5d7820d1a725adc90b87a50f3220ec595864d00a2327c71b8e031a7a092408c857912fe169a106cb2b175e0b7c0288c9f1c6e573c69e879f0cba0f74902824925d244bc1a494b3180d014662d95d300a105f631285b480a3014425d8baf1a7234f4106843903fa01440be8c0705ca5a3c1da948c841b34e469e8051041a2134a38864f26d908368c88baf02fa06bc60340f185223a7a028cbaf041a0d1459589e32ba634e417d87a50f3e1e6490280f100a25cd48c2808301162ea41d7824912ea2c32078c20d165634f40788c5a85f7574c69c817d29be301a106c20d13c60d148e282cf26d20ddca0d420d841a2cac69e8baf0d6a05f4603864b0dde216c8c895d329be34e2106cd350a7e08320becbaf06ba21f436985f11a6a3c6c4ee82fb02fa275c6ff8c428be317c462d87b10f4e201c8e58cfd15223f3c68b47978a8614ec43d93c9103e06b4b2e45f1a9ca08368e58cfc82f743441b185f110fa522c12e8b5d065206a40ef88a911362e12078c2df0496533419d8151069205ea028c1c9068a512c5d78d3900a2024c7ab8c5b02a207f4731885880a30d14a258d3923921bfc08181c90aae5adc02887971dba497c08a802f01e208344494797868a472467e8baf1dba2a4468b8a650a82123c02b43af975e0bec15c81c9068a06049d9808316564724a258cfd1a721934b5b82730f2e4644a7282f682fb2ebc0bdc2fb03920d140bd810302fa020c15c82d3165607e4a2582f71a721e9432683ae881f1ad4a1341db83b6103a15ac5e3056a500a556c0391fc912a6248853d1f1621a440088192c9612a4a92442587261094b3b808689c30fdc27091db07e200c409a8aac89c31384958921f20763e540a38ee689c33f8c3728fe089b7138426d8a10996b1ac476c4cb396ca28540d98ba0881712dc1ec425b8816096a50fca1f196639ec2008e7c99671014204903c943f40d473b841b206d102e50f840b080639ea50fd035083a39da489ca1f1225318623e8572983f1c440e280c296db07f45b64bcf96da3f040fe8aaa96db3f0459347bd85ba08743de95c295d7476454ec5870c321b34ae68ed501820ad41f692609277570c16093a085e714fc08484f3099a1e8440082f283b32db40ec8c61153a32cc65c8bcf127632d42648cb70afe3a943278c1f1cbe52fc5754e5f8c96526a65cce8519723a04575893b1cbe32d2742ca9d19663a045758c1f05f224ec65a94c50c46193c32e866913924b2c65b821d0afe092c48a939304823a5a0ecc1d915d63a0654e876319650bce17986952b0507660ec8cb7183e38de160891487eb192c1fa41d98cba2a7465981d9049224ec65a94c51972307c16f88290b8e21a45e787b325c652ca54ec59b01d524ee331893a937b163c8129165241d24ee87f80ea922b07e445ace2f256a5bd23a8ca9d25b2106c2008e8a8bf3141435d857724d24eaa2c9c0e31f11105619686cf066d096e20a8e8084471b9434041178b2e06cc05dce8d16c607e4570406595fe07e45c0400f9eaa003c04786d500c9023e16b80e680cb003c35d8065092e472ca1a89b501ce023c49d83c32b11023e03294350d76003c8e580e70176125c2bc808e80cb01943538579253617e4047c91509860ed400784d91e9a506476985a880cb4a6c03289b512e21aec49d83c31c96490422d4065801e1aec2cd86ab2b564a6c4b887510446023cb4b8064811f58ec94e4065ab564a6c3a886bb2dd2045c1058592801f25c42c78e850cb640948149547088e01940078f4b011e187c12d408f8d7626d471b400f8b1e003c0474065a04a111c2c7865b2a8e3a1445a8065011f0d1c04789bc84b71a8c12d4f55804625c25e1cbc30865300660092508f27092c71787932871372e32486b11e1651ac43083b503e221246e5464788925234323496f92de4bd21bdc6810cfa18041bd4f5384020b7cb474f4984020b7c2be81512e625334acd87b49e8b14149d54f419402092c51f4f3f8e4e1b6a79ec0ad01560d9a797c5e127d1351e22f88828fe30fe4a70446d8eae1fc4267846d2d76351a795c03d00de548c06790129e4b06740cf90b69e474cd46144d138582344a20bc01d082d3c8615491a29d6f100475b41d183a227248d14f199eba39ec09e8fa684a3030c3c5819d04a139967328ffd080a3fea710cf3f1c4210147a0446f88e211bc879477b818e1dea1ffd2f727d21c22089c3ff20cd0156089805485d70bac8c94f1795c246c458d4f138da60d7418f948a9e1f505c17b4f0daa0e28023a7c6a30e9d093e25c824f086122c645884c09e13)))) (q (q (ReplayFast.packedGroup 6 0xe5406287f50023004407b83e30ed9004602c87f90fea1cc4008800300dd10461ca901721410e6e85090a508c60e54062807307363eec02d819522a50e6e85090a508c6031474d805907360fa607b83e39eea3fba1cfce9b006e423c8508395015a0fa412f826322064f94846439b872a42840629298872b428405783f7072a428c206840121364b7484e4395945202bc1ca935121350e56850834188223a6a184c70721310b9e3a5908c85c71db40a3925f1ed50b2e6f7876d028e0932162c037057b031404342738eda093693b8f6a84273fbc7ba8fba82bb1b2ca8693070e1505563fa8e2680130024139815502ba093412582c10e5505560aa8212849b0554165810c82ab09cc004815d0cc20934004827305ca0554165815d057a2fec125820129be2eb43d286010f32212471794f128710936162827300120be40aa82cb01ce0574311824d13950b1613982cb02ba0b8c15e9679122a0b1415c857f0cf6193c72f42e384e60574330800884e70574165800905f205540738abf117614cc18482e31172188c2c586cb0aca39141f6849508820874139893a85c700240ae82cb06120b741f18bad0c020574004830929be1e9441d96791cea1102165c15d04be0f6c004815502ba2df445d834b2e022d2a004c2cb0012057412f8bf1072a0f6c5f18e3711a10b2e004815513ad0b160aa8c90857b0554649427388821834611853f183903fe100839e80cb55dc73a400982aa0574004897f00ca2df45a58cd11c6e22ea032d1d30c9e05744bf86012cf2008c03282bd01fe181c2208b830bd615f472f40ff84e6224a032c15502ba272c760824d0a65002607f800900ca3b0415e8b4a82731b4c7e390b680cb00240328139057a22ea09cc15502ba188ca4c8139057b1b4c2b28e452a7504e65be8e3719a101960aa815d139604e4299806500a2112c126ce3716a901960ae81f90a66485c3cf92050f4a212409c853302ba097c37c83db16aa15fc125826c80130024126815502ba1be403282730af64ec441f87a9242e0bc417b8abf05c60e6c7d1427382aa057412f8bfb0fd222e41ed8272849b0024449830904262d2c0ae825f0c420932004c2bd1706224c0ae825f16963b3c225810d29da20d441f884100110af60ae86f9057a08041628abd00a21adc22082df242e18fc3d283b50f320b2c5d685ea85971bfca44808302de2b5c5d442c582ba1d143e482c502aa057455f947b2bf90b1637c815d0402485c3d2883b0b4e15e43cc82df175a0554162844b20522df41248e02858b1e345aa42bd82aa05745fd87e911e2112c45c82739c6e1dba136ceed25d109361ed810c80131eec3e7815d16960c24125851904261be4126834906da0dbc19d833f057a061434982e70c6618d423582c5001109360ae830904961be413640ff82ba097c37c80ff16960c2410982c1049a21a4439884b0f9e0db41a483db021a092c136d1d129661a145c1424d86621b7a109c1550be103fe0aa815d03f2084c55f92170f5221cc07f86de842707e437c82c102be1b6c41486892b9e1e943c387992df2091c13682731c5600dc3bd415f858207e437c886910e61e543d087a704e501960ae825f1d9e165c29f806482ab1d54165815d04261be4ae9824d198a19cc393815f28de0b5c45c8d690ede1b0c172824b251a19cc66287b3109605541a0855302a233820afc3451d86522ca3680c3038a4624045815f0a5e2944b72845491e334b429f8cf48eab574c1658213068a47148a4974111e2278c1ae875493c70b2cba0821302ba0b5c45c8d6917fe0b9436d824d0eaa21a43b783490f665c42478c24d0e4d084e109950b1d81234659d853f1669186ea408e748427574c109950b0c351dbe697853f19ed084e0ae820105960d148d486ff02ba097c29988d1049a2d54109824b0edd2346165834522925d048e287548edf082c6da47558aca1c2c59b88f08c8f092c97345eb9a6614fc67d4441986a14fc62743e3986e14fc6284395976e14fc5dd438d80460bba165c345059646a409c42cb8c8e574c3f4415d8ede057409c83950ec6191c3f4415d85960e541f1838d1d4a17ac3a98093068a0b441c18d8f2e5a0574b74844123150e361f1831d07290b2e1ca83e3071a0b2c18ec75522e649140e281bf0d360c74aa3438d87c60e543b1876f02720b5c3f442cb872a0f8c8b992450d3a1a644f08b3705960e3245ccac51865224e5cf853f17010e563b78a6507c60e54ad495d31aa517ae1a2946d0bd51dbea8583e282ff05fc12493668c8f1be48de8b4a87c71f8c1f1461b99f214fc6984533987214fc62943e38a662d9c53288b91aa60f8c6e9872708925aba1f1c5331172354c532839516ce224c16f83e30796186c8e386472e8a23444f180e725fa123459b89e105f90f8e2998a6515be2d9c44990e10dbe21a43d9876f0da614cc5b38a651172354c1ca889305be438494881f12952234435c83db0aca0d8c4f192fd091a5d0459b80c307c6441c8e388fb0d5a16bc19b8b2e91732994ad483948edf22e43b780e694cb2c1429f8b2093af2f1429f8bc893273c940e64753a9c61d4ca4345338d6e14cc37f48bb932630ba299c6f9068e0e5445d85330c3a188c4688f311aa514ce1a385331aa622ec1ca86f91e62482c468cb1d0a7e2c02299c9d7068e2b7c29981f10456) (q (ReplayFast.packedGroup 6 0x3e6a00cc76d01f204ca008d0a1001a42942318003018a037406d8e9b211e403c02c80111c9a42641b5829503760fa43b840158ef206e2008d0a1001a429406d900f0ac203748478e9b072a03140578fbb0eda19543ba87710ef21cc423687fd1e56005484e829921364c9c2f090a8801b471c74d8011201e4284057801902aa3eec0c3800d2146158c016909d07420fb421480150e661ddc7ef402d89961962006c011201e05547dd81870032016400190a1018a3bdc84e846101e20374026908f049a1cc47d8908d03d600b403c8075213e3fbc07e800c805b00448078ef7213a03c406e908f00b205547dd81872142118400c804d049a1cc406a802c849b000c881801503c24ef206ac011201e3bdc84e80f101ba423c8508461003201641ca80d50e5a440c00a842d0b6603aa0aac00301f2497200cc01100061aa435280ab1b9200643b6401180061aa435280ab1b923a6c008909b02aa00647dd8ab1027a15b47b584bd0a22143c216900a82ab02bc05680ab11363ccc74d83951bde1cbc39c82c4802302bc05680ab11363ccc74d90a11f2200447f780ab015a02bc44d8f33214201cc74d8059014e231c84780030d521a941ca8dc900323eec0c6878121521c1c84c829502aa084612f826704c6411c84681e104a90556850839500e601643c090a900061a9405586a91b9200647dd803706fe151484e909f1c02178470f4011815602b4057889b1e66428405388c7211e3a6c1ca815510be21d439b80110fa215b48ba82ad0a320842008c0112145055600186a50d5602b46e4825f04c60552108c9d3213d05567a8908c802b3a6c1ca8def04e500460a581651ed5000e00a90a31d36084479980db201e0534850856301ba423c02c8395018a093484e8461002242a414b82991fca1fd40018039105e3dac0c2816b1fdd0046850824d213a11841088f33002a428c74d80db201e03748478011072a0af443b80030612016406a8154857b4284126909d08c20844799801521463a6c06d900f0e6a1ff4713424d849a426c1088f3301ba02bc1d083ed08523a0a126c01521463a6c1088f3301b6403c0a690a10ac603748478011072a0ed41718f2b0e6a1ff414c8d472152427c1d4916525f2178421b42119d36005485180ab049a0af484d80a7015e00440568211201e231c8478e9b002a428c1ca90a11bde21d4396873504be099c13187d10ffa411c84692bf26c642a4316863d2ee2427a15ec0a7015e00440568211201e231c8478e9b072a0af443a825f04ce098c823908d00a6385c2d98e1e849b2ac40a5824c857b3a6c00a90a31562052c7b580ab24ed084674d8037002a428c1ca88770e5e1ce415e401584223ccc00a909d1d3642842308395018a48bc16240f19e663a6c01b80f10e760af2108c01500220e5406280dd01b63a6c847809f05c6426c02682e7220601bc1208039214e3dac21684bd011a0842173d0a1002a42742308395018a4f2a171ce9b213a0e54062803d00de1cb439a87310ffa428406d900f01ba423c230805f072a03144818489213e155c1568fef00ea061406a802d805a426438390a8813f403c1718e9a802b00440578dc9002a027c139cf3301ba3a0a04fc0111dee020c22d40158856179497b4011a14202bc6e490a5002215842ae900f2146037c74d908f002a427470f842b1e5e0fcc6bf85dc802b429400a909f015602b405790a10ac2403c44d8f331d36037c8478463013e097c1338263208e42343a59363215218b414b888725a21fea04fc0ab015a02bc8508561201e226c7998e9b08c60e54062922f10bd00568508561201e037c84780ab015a02bc44d8f331d36118c1ca8399002a217c39d87370fbe1f442ad8543087500568508395018a02b412f826704c6411c84693630c5a35ba008d0a5013e42740088f3304e6403c06f8015073e427a00ace9b01be423c00a90a108c60e5406284830fee440c39c885f04be098c17342cba4ae3eea139ce9b2142118c1ca80c501e21fe424140f1835a0e5405580f0842723dc84d4015a15200548478e9b01be403c1ca90a1015622043fc80f18e620b2a00ac07300be42842318395018a0a5c14c87f5105e03dc0ca82128023027c84e805f214a0e5485080dd01b6423c8078011213e01e400a90a9052e3a7a00ad09f0732036c80780dd211e3a6c02f90a1214a0e54327801501e2426a00ac03d1a8e1fe43fb80152da208ec3eb87ed05220efc671977081e3427c03c80db201e0374847805f21420e5413980f1211909ce02680dd015a440c13e93631c2e16ccb134011a142118c1ca80c50912036c8078e9b00be42842318395018a1fd42088010813f42941cd8273213e027c799841181ba423c14b829121524234046874b2205027e85290a108c60e5404f873b0e821cc43fe8411211e037c8078e9b1bde11040a38f6a813f42941cd8e9b013e0e540628533211e037c80784551ed6051c9788dee8a670aec42f4455a142118c1ca80c5263611061ca80ab0a6637ba139d0a108c60e5405584410ff21fdc39887d70fda1ce422a908f01ba037c799900f1d36399c1398dee8a6749dc3b64455852e0a4415c8e9b1d0642a41ca90a10c02025c84d803d07265dc41df823b19c511061ca90a1018a120a1cdd0a1214a118c1cd8f3301ba036c84784111d36016480790a108c6) (ReplayFast.packedGroup 6 0x42742008086809b00f47b5803f000e3a6c02190a1000e3a6c7c8909b019a0fdc514841d00d20e848538bb126321d043fe84870aae476c30e8514801b00341d08557214200f47b580071d3600e4069805307da117402690a7083a4c72026d0a1001a0e840299165213e0fb423c90a500f2572c854845d23b616f474d80d3007a3dac01c80590aae3bf40cb915721321fdc39c9103018e3ccc02685fc818f00f47b584811cce097c995900e80a7428474d80d3007a3dac01c8557000e000c1fb842700de1cb4399873525361d5c3bb87fd00a6122422e8465259a030c33290a880a7428c2ab803d1ed6014c8528575027e066c7dd4053800e06a40cf8fbb0caa403a006c5572142001c84d800d00a6060c74d952301a61ccc3bb80c708c642942b681b9201d031e00390a11d36548c39a87fd0aae220a029c00d2136155c85080c70ada429423180531d35031e006909b0aae42840038003201e035c74d9523018e1ccc84f8777010211cc8b28e01018610ac06481370caa3eea064c1271d05031ea9192711a8d01868b28e011bb210ac6fa400da13642842ab80071d36548c0068735086e1ff46a3909f0c3e3802029c00700c100f601e8f3302ee014a01ec03d1fde05b4029403d81de403c74d8037018e00f42ab80070ee60322077c0ef213600f40b281c103923fbc1658e9b018e016403990a101e2429c07c80f308c2117c84e909f0852459207cce9b018e4c22079c18d000e1d5c3b2882f23de4f44147835305f20d9c84c40f1806e001c20e804281df001c74d8f912141029e1988da2808737bc063926e807b010c851803d22aa09d2030d5230e6a1ff44414043a1423a6c0038043213600f47c88f3302ee46a42884043808610b401e900b0a21010e021803d0bce428a021c50f007b001c850803d2146010c06a8a53014e427403083a1214200f485180430aba4bb485240619d36428401e90a30086029c84e909b274e0184006c0072a461cd43fe8d470019035620d8e9a814f00f485190a10802010c05381d8808700f485190a109460fdc06a83c921364e9c078909d014e010c0778f3281e3001c74d95230e6a1ff40308d47213e38042f090a908ca220a077c03d07924e9c84d83f721464284251800701de427474d95230e662054030850281df0f2484d83f7007a428c85084a3000e38543f088150a06158c0b8900e8087385402187d281ab00f4526803d07924e9c06a87af0d460d6c22840d59c025a5a053c4c70996429492f8fba80c3158c2ae900f22f2429201ed0a1094612f425c909b014e3a6c1a080071b92034c01e95230e5e1cd43ea87fd00c20ef41e0909d071e0e4c215909f214e0204700927d0b4242a48238fd30bde1f1a053d0a1097a426c1a084a3000e3a6c01e95230e5e1f5403083bd213a0e4c006d165213d001e8508007001a027e807817500a7372437f4041915e19fa003c00d201e001c7dd8e9b027a3dac6e49268800f014c0038a29001a403c92b8f6b1e66066c0998029002200fc0424007801a403c92b8f6b1e663dd47f7819b02660384020909b000e109c04f90a2800f4bbc8b290a5000e427a04fc14b1d35014e881804121363a6c8478e1f00a616cc39f820a810f1184042c0cd245e021a020c3411e660ed40209743001a403c00880cd245e3e6a020ce9b1e66423c04287d71d36423c7998041010b1cec3f787f910be4aa4711825f04c6411c854908d03be1d2c1588257213e18b4bb84041a11e3a6c02c804300e6003480787df1c3e0904881823b00823dac042909d24ae01647dd8ab10856027c3c08f2f2151027e08e81d8810b3dac006900f072211841f380611c2a0efc362857b24ae21940b28fbb10863fbc0c6878115b50106006900f1b92052c09e90a31f76010484e842b01aa496401880fb0bba0fc2020c391077e166c7249258803349647dd401188ca118c854891f2149003674d800d035a051c7b5876d01de1f7409a400d835a0534851809f214a051c7b5876d01de033c6e486ab0d4a1aa40068f33006e029c17c831b05d2426447b909b01e2010484e8f090b620f8c01b90a50316033c212909f02a2426401b90a500b20064042908d053e0042042c07304aa040412f90a9010a0a8c8fd404181de37240998f7501623fbc212909f075238048b287c70bee411c0808041211903c607788f7213600dc1fb948322ca3dd484f84251fdd029e0d681471ed6487c3b6401984263fbc84c803700e6429402c84252606427c3ef942f23f2423414a82a3211e2234854400d835a0534851809f028e3dac3b680cf00b2006490f81a11fde01d40d39099017a012403d90a5031603bc17c82e911f604541c78ab3097a0034846829f0672004461d851d213e0ea484e8f0929065052008c33900ea151c0ab400d84aa09e413e91028007000c0088f32800700348528003201e42842b08463072a031424187f70e72021c01b8e9a8007000c05780ab015a226c06f8f33211e0844053873b015602b4057889b1e663a6c01b80c50109029e0538f6b015602b4057889b1e663a6c00183950e6237bc09e80d51f75029e05580ad015e226c7998e9b006e037c00186a50d560e5485080a71b9203cc07880f903c21f1c1c78e83041e08242cd85b304be426c99f87d9077d03e606f910281e3037c027910281ab03e492c402dacfe))) (q (ReplayFast.packedGroup 6 0x192c0798632804b281ca4c810d01ee0ae41b683492966193c4d98a130ec6252c4f4864b0049038635b80e1299203e48a5877e81f303dc07094c9140e5264086889d0cf2199c32788d92016482c50a86b706c6248c6d788ad01ba27a432580f90f9257f41a4948f238e115c012949d097a54a207cc64b0afe212cb5f863081c303dc50882b90da619dc3118ea5234603845098a07069228141b686f30f922fd46fc89e881ef0ae41b186d3113a2774bab80c30fca22b406e80df140e115c22d85770ae65d3c90183b509b215045068a0f0cba52649b4897f092639fc1a48d0f1d5a282450a8a19237e1b141ef94c51022075c50940f18d021adc17c86cb20164c8cb544025940e009450240e18aae00249ad853b141e155c0048497113a0d44078810d143220248e58a0701c2282450289e91d960b04309853081e314ec5078557001222741a880f7142603c43608a0c81ef14ec507889d0aae00241e981111dd24e12078c7270db621a4425810d0afa19244f480f10c6a03ce1258a0481e30434393961d27bd03be9c68433075a2f0a070d4c5142500960778a091422002481586f31416213c43480e10c52009429240ef8012282c50886f32056213c43480e110b6200c1fb8a0b0012143c50691711426039631188d8804b00940728a0e804b00245058a110de640ac427886901c2216c401802506d206b48ce8cb301e2283450886f3109e21a407086fb0f36216c40188791016136c7b79525075e040c1da80ef141103c6508889d06d215042af8a0d2a4a1b2c85b950d076a1bac1b291c7124503968158a0b001228343788a1109b60392070d02f01c100960d9902b141613640d680090de621ec403850f141a03940129525141e040c1da86f309b2213c43480e10df61e6c077d3b313d2116c8be8083021a092c13782b922c1039643d881f2ae60ed4b43912c81c3286407091350046280a070d0751431005e02383970e2e005c38985850eb20f7c2c984d681af0d1c049817f130103562ff8bec81a7242476840cfa7ba4142064c58b1539031e30e8680813f0cac3679474810b1c9c0cc406980d21f8c57e407d85a60d0c1ae887d29161b4c1b184c91152067c0bd828880c31b34a54806115d501a612f899d00d21974618807d232a53146778cf30d7e182c5bf81f920322ed4856407d80fa31c403484c917be097c67682d719e6482c6778b7f198e5642034ccf100d233cc3938b7f03f230c416f89151b620ae4676919519de1afc2bf90191cbe193c743867a80d333c45bf81f900d218043118ced2b922f7c73c8c3080d301a4b30407d818e01f45ef8c3106960024379809f19da1ac40429592818f021403e8bdf18620d2c379800919e61abcac9409f8c4601f45ef8c3105ca52648ca94c519e233bc327857f07e9021e3119498810b192c678864d19da01f41608bdf18621cac12483dc80fb30c403e8cf104be02145bf82df2b9e1e9441d94992416188cac88cee810b01f46788cf316fe008c12f82ef19da237467786bf0db6020643487a12de901f66188e3716fd01a6034967319dd01be5bb9423265d01a680e80691b4a33b2034cb7f19e219247988c3080c3466431394a92b46161c1e8842718d217ea026d20b03a1010621491da807f106c830403d83f62a7a00cc9fb03f2284a006c4a51d65001e64a8d371642314c71b8ba48007000c8078dc9007e0c9c7994003801a42842b080d70006427c234818b000e3aaa008c10f0ed21562006c003213e003422f90a0801b0034851803d1ed6001c8508563155a3a6a006d0a5001a28a485290a1001a4274003803d1ed63a6c01c80cf00de1cd43fe8003213e119c242400d8006427c0038ef72136428406b800d07ee3a6c7029522801b11e41f6803d1c960034287400380d200448078003214a062c85080190007000c84e8011201e013401e8f6b22ca01841fb842b1c023fbc74d85d90a3237d48bb40198022403c06b8007214a006402040038022403c04f8fef030a01d403e80872142021484d808100065354063828f018606ac84c82a3053e42a431e851e818f0fe4230805f2a3d027e6e4960480fb4284008900f01ae001c03e4087a142004480780d7000e11d403ed0a50032062c020c56103710066042909b000e1dd439895231d350046042909b009a0204003800321423a6c02c80d32a461cb43b28019010e427423983a91c02459421590a7013e3eec00880c305fe01f40c1819d214a3fbca08909908c603dc151829f06a642a431e81590a321132008c003000e020402690a1010e42742398e0122ca10ac04f8fbb010a426c74d95230e6202f48508e9b01a6016400180412132064cb9f8011119a50bc8464041856e010204fc19b026e03243c54087800e021484d8e9b2a461cd43fe80d3010a1fc484d4019807a3dac07080e3003102162278069807e3cca026c03f1e66113c84d809f007a3dac851804d1fde03940c281492141014e0728f8d24e9013685090a3007e3ccc227909b007a3dac2558047009a3eec0b3900f0ac61082026c04d00a64292026d0a1007e3ccc85180070aba059c807818b01ae06e43bc87fd009a2202029c52f02c501362008069213900fe02690a3214200f47b5803f00a6427c22f80d50109014e02980691d3600f47b5803f000e010a029c04d2146428401e8f6b007e) (q (ReplayFast.packedGroup 6 0x7e4566414f826a055c0a781f109a5053e9ad8b4f02ae314c611818502c605c46278135159a053c16095d31825053e30a86bf0db221a43d08acd2b9e1a5434982f710ce202c43788470f0e0be44ad8243048e086c036806b187a0f7c8df85d109ae11c40ca814e82e351e409a416382ae314c6118615030a04d45dd86c30db221a43d08171189e161c0b1938482e306640abc1350c465cec05b817102ad065e75886e51d79061609a819718a602dc0cb8c53026a06140ab4197832e308a0ccc143169d065e2748c3c831b21a40fe955e826b308c6268b4f026a314c30782ef0fc62b3209ad50b169e31346118c13031a28dc30981fd00da062c566861d026a1e0c12382450572085433d8e130ea504d66268b4f1846184c0fe818d106e53b409a8c50831b308c6268b4f1826313c3028a3700da062c9cd8acc831707f41608745142d050e0a18c530c162eec10e85bd065e039c929800303fa08a4626414398a6182c5dd818b02862b320c5cc5317760874361860b285208b4b01417f9776087436385bd2dba30f408f830b0f5a26bc0348157946e313c0c58c4d02ae181c6eb8c3d189e2eec61183df02fd055e31481568317313c5dd862310a6308c1f58c3d07be4f744864187969e25c462996dd0316308c30981868317375c61e8069001254b451b418797765724628897118a6061c627901d02ad061e30e865b1c26400c33d41858c32060e8ce95a3092a109c1d0817082ff13ac08f84e121ea476c50d4171953a55b205bcc3d0c462d3c51b80b72ada07c40b288530ec6019a05bcb4f0c4628dc61e816710a602dc0b24167989e28dc61e8c23157254e20b2c06900121b820b1c1f129a22d3a0acc7a1035d055e611860d177608745a796dd03fa28dc03696cf048903360ab974e805b0334016415782ae0b1c35186991e52277a0abd4450a961fca07bc509029a141435d841f02ca059c0b880f71a222744249817d1a620f2465896970dfe058cad5817717fa000426186d302b20ba478e8ef081ef1424282814d02ca059c0b8841f26b614ec0d9887910b6205c420919102fe26e46208b0f02ae320c0be82df0da6132468a80f71a3105fe0b288ab225905c65d281b323962da20b3c1650a12141420f84d902ce2e949fe8b9282cf05942848505083e4d6c0b38d1113a2314c590849302fa34c410091cb05be325490b87a30f520d24329816ba3a201420b3c509029a136429d884f10b64f248c885410a862c3c0ab86d3291613346414165a6b61424282814d1a42270c6848b9d1632472c625817d191a0b7c69381b3132a08045fb87a305e21b4c1a487a529664da4424864f0eba34aa0abc50917de055c5c941638a121414688929b0d761bfcb398d35068e05f459096b51a61056639e8d351e62314a0abc5091372537c0be8d1482ab07f4546414d8a1204f4462817d151a05343268df7140105369ad813d0a1223140be80250a0a2a1c786814d14fe14ec70c8a3e829b142409e88c502fa2a3424b8b37029a0f248be8a92829b009451f82df0afa125c2cd8a011e823c347a4959b0a722134b3641498d6a009209ec1490e4e04f401184d9029a40a40078249144e28e48cf91cb149105360a4813d15363d540a4c0ef09b2052436f88690f424d6c01289fb2dea28e2077c6252d4a0f3c077414992e20f240a484d90dbe21a400794d5004a1d144ff89fd13da19242d54149a3960f248e394d506c60b64a0d413f8b12273209ec3cf177d04d632d89bc8267188c4a54127882a1bb208ed489092e4e3c0b5938682231d7408640fd8276394a05cca7f19d613dc66140a38172028c2b9857713d65d3c07e86230c4a0444712411581ba4f32088c3b122c503f605c974f2a8a15cc94d80a3036102e605c80fd0b66116c0ba944a821f30ac66b8af716f204062bf8e5e81fb493434087630392466a05cc0b90c464e6434080df0ada1ae45ed94c527364c3205cc0fd249e043c07e86790c4a1ae405c81012952028ca25834702e605d40b4870f0e1652ccb87856d25ee152c3518e6b240613043e08ffe821f03f408082ab0d721342080c0fd0702512a07ec1c90cfa35b405186690cce03f407389dd1136116ca4e83d30b3903f63338669014622243b1896d123a23944f38e371309028ea0d86b90dfe1624a1f80a30d724cc42c497272335028ea0d85892e4e1ae437f80fd050a037405140fd8aee116c1e985890f8a1974a62851281f75c54a3140f9979e36e200ccecb003103dea0494610eb903ce086872727bd03861fb95ec804b0094a0d810d0cfa193c3318a1501e64584504860d0d02188c5098a0d0afe1b141ef80e10ba103ce012867d0cc628543278a190d7e1a040798025283604342bf8a1900461b6c4348a0d1aa2282431289b3142503ce01280f3143225c45099195142a280c199821d0006272433e40f3804a1a04501920b142a1b1c01286010c46284c10e857b0cfa193c32e85d3021a03864d98842804b009433b80e1140603cc90591a3142a074410e800306ee0cb2079c0e1140628644b88a13232a39ac1998a1501e3087400140e1804a19dc30082b901ee038475294b31432281c1a495e91d59009607880e1004a2862078ca032cf228549ee821d000603c41994025acf2285435f8023293204342bf86db10d221cc42587cf004a0b4c75289e90c9e) (ReplayFast.packedGroup 6 0x77c51c8a33232a28ec0f080871dde0f7c19b90f083c3189448b413d9466077c51c802503d628fc78a81f100d604f439041df947e00940f081de83d7053428a41e192e2009401182ef26b627b20efca33146230b4247897100460bbc4f680930952208451a80cd00d506be2bd81af03fa181ca2a41d7881e24bc00441c18c0e0b040fd861a80cb0194afe41b98dca41a2069c59b03fa082c83e40878382075c043833714b6008c52080eb0372296432e83dd232a52cc9c0941314ae0d249d1800301a61afc11a872483af07040dc84c914b1070604380eb0372296450e83330382185c2fa80f114ad07060438333143a296c0dc8a5901d616249bb96b106323b548048a56810f06e452c808701d506ee0fe8024837303ac0dd864f298a06e20ddc0eb037606e40a481c1014604cc00441c18c96465452b857f1342092c51741b9804a06e4075862d14b61c9c091919514ae1afc3a6864b03771d8c4f841b981d6028ca25800926b60d144f88a2f1c6e2902072c4dd0b49010e02180e4827b21a43d082f702060f4c262813d0a2906c66d2953a80873694099850e806f00dc02141a7874a102a059c0b312f5067606688ec833714f49944199ac820812005c66d001506362a78704830f1ae46b5407f868e01fa0c2c4e70d6a14ec2a184cd2c361f343d08269242d060e3e591c082ff002442d414f829e2e840bf858f0cb6551c39e417f83062e94393817f021a053c5d08b7100c21d8c7218b9f001e002434380688307053c9058ba08193187406494a882ff053cb398ba0829f053c300860d0c0e2dc448b8b9e82cf1a843e24165ab160db20a7c06127362e9435f86db10d220dc030890b0ec60d1c8a58093173e04a4146857b12e207c40a74163a6d25504a0d414f8da616a4a7683b5021a4da4a0d845106ca110c456408f8c4e597a042ca851d1101860428ba500c2188c5cf808f17422a8c73a883f0f12165c3148b710c02053c5b082c102c5053e0478085174a0184314862316e22e7c5d08aa302ca053c734416582ca0ae40478085174a0184311820b1742085410e8b3b0656440a0b2c085174a01843118b9f011e2e845518e75107e1e242cb862916e218040b1c247029f01b45084061a9320182047c061010a2e9403ec61d135101860868085174a01f45d0806b029e023c3588061173d053e0a79195173d053e5518085174a187436686e906562d8416081fb14421e4c309864f236a2dc2047c07d174202145d2861d011e01a48e6806116e200945cf8597041601b43098e94811f01ac7198b3b021a01f45d08aa3010a2e9436686ef1716123c3648061173e15f442887b5109a02da03ec08f021a2e7c03e806a811f02145d28623298a199c365810d0b7a2a8c2c58e4507de2dc4306806b16ba092c0a790c880fb2a8c125859b0afe02145d285970c0e39d43108ce3106a2d8432787ab104e01f47528b3a810b023c5d086bf15460214326864b173e043432e83dd1dc216246008b95270a16e46e9816500d20ed44d34085811e2e840b180850012059c2c4938502e330041ee4167811e2e8435f8aa3021a1c9c2bf86db00d621a4439824b10961f3c319864f2ba62d8407390c1296502160478ba10d7e059c0b88085021905c62c483dd1802374c0b28099270a0ed4341806882cf023c5d08b9f0c06165c18b416382c62e7a047d195173e059c68e808e82cf008c8ca8b9f1546165c32689ab23a22d841a482c11a2601ac2988d4082cb136436b822b1e2a41220b1c5972429053e1ef8b8a828703c402840cb9c76000a023c2010afa192c16f824b242e4604b4787a50f3e011c3cc8849240a2ea471786330c6a4ba406582a308d6063c8fe40ed9b16335408181510bbd02de3ae94612e2102a60fc8fab2b9d01f6a6394e91af901ae054806b18a601f48ca8c4c80fb01f45dd8b4f0c223a3a035c0a900d601f40c18187189902a6627807d169e050c0bf8a3680d701f45a7806b0c52187c0a18c4e80fb02a4609807d00d603b431280b7189903b6035895d01da31345da80a92ed2304a076c0a918265da403580b78152304c04f8c5300462d3c1778acc81532d3c0b180a918a630f405b8a3702ca07f462640a9969e008c0a78c4d05de05c45668869106e1e8405481f105e21a4c076414fa32a008c0b18009169e01ac62786bf02ce2b341778c4d0c4a053c3a686ef293231420b3c023189e1afc36d88690f4220dc5a780a903e20bc434980ed0ec63132054cb4f02c6002403488010f4202a4a6a8103076a420a0b1cb4f00d6055c629816302ce31340c6817180d65254b398c4e82cf01ac0ab8c5300462d3cb5285bb189e07c435f8f0e82c701ac4ae816302fa31320b1c06b02ae314c5a7802305de2b34081816309b21b7c4348873106e1f3c0078c4f0af6271c0764163a75601aa0abc6cf26c9053e035864b18163142076c1e70b5101ae0b18c53029e38fc6118167189e182435f86d910ce202c43788470fce1e1c434880102ae0024034895712b630f4b2583df075e45ec42a83b70776038c0ca806b01da091421182470526085c23184d481db038c4ab895b00da164c3ac8717169e0b84948406b87be087407682450486175414b847100d6160c38c4167a32a04d20b1c14f026a188c0b18c4f2a76060a0b1c5bd026a188c0b34157969e055c3b1813482af))))) (q (q (q (ReplayFast.packedGroup 6 0x1adc7a382af034614b432e888a81db4e6c05980ed0a1601c42bb914f04a6071c31487da81db0a3c07688f311f2232403980a3121e467413d857b0c0a3e8a076c28f235209840b78109052e252427b80ec82df09840fd8299052605bc4a984eb12910a6603a807911aa232c75a82970f72040c40f93a511ae14a42a0856e82df0a4c8ce894912a601d4039827b156a0f7c7a1816f20010a4e03a80772df50a3e26c850701da07ec47e40ed80ea01e407688f90146243c1dc91a1019a2412076c26102120a5c46580a301d9098603980771132228c75a87b70f322ea405188b683f701d403b88d32df6253a076c07300ee04245d1829712bd02cea8581fb04c20a3c4f291730d36246c149834903920d1403882d30cbe25ac14b80ed020602cc4ba80c2851f0a3c48d41fb91c6574c4ec81fb00ea01dc48d918112d50a4e48d896b1d6a1ed48c882932dea238a149c261039222a2130d50b11860a4c130950b1382246c14c91cb13490a6608484f31ed90a5e9c18eb48527542c4e74261aa16246c13089e5051f25ac75a87b710924d84ae989d884c3574c4ec891b00e601dc4b58eb50f6e1e645d4831d11c5080e276811f159103860708f5505dd03867aa82930dbe21a4439883710961f3c14b80e112e21b4c0b18971021a0324a0c83b508a210e49a7947104c2193ca5640e1851214ec29f8009051e097c36b88f516be125c1a88b45021a032412594190406265c1da80e0852f0a4c36f886910da193483a86f1169a193414990750dde043412f83da8527579c144428f85ae008c17784c9021a1bbc14686df10d22fd48e58008851b1324019428992e20e340a7427d85ee386451f81091871099e1338c1e84f300943d8803084e72dd478c422f8ea2244c1178231154e3adc488426f844e500c2c6410f821e0142134c4f119cd099e0df801284af362437f42558d920b743c84239a24a42c411c8ee2849b1adc3658f2284571bc41a6403d80c200f45c6406183fa018210fce4927a5086608490d283ef22bc4a641078146082a030c1f9161500ce019810700c2332c10f95dc80c300cc030822a806700cc6bc81f709fe018622981068067041c9ad80330dae1c9c5f4875f18f900ce32486ef020e018401984d90e4e3c2c3a683b50d7a12fc24c9757089a1142083c06100661c9c66c8a670de2041c3b386490e922582083c6d7014609d2030c4d90dae01849d480cd0431018636b80cd04e900ce03080cd0066041c030872708a607dc280824d076a535401282ef13e9093603081070066114c0fb850109d21be4182800f14e107de04384ed03b100ce08384d900c2114c01989b6820f041c26c86d70ece1f041e5929503ed041e53380610e4e041c253853d06064f7a083c727020e093436086db10d220dc9a489f2849b2dec1778af8820f1c9c8a594d5076a4f7c3608b7b020e444a115c0a3136d018636b8219001208ac26c8727049a13b41e493ab29aa040c0308b0900d60bbc16f8ccb222e4a54686424d80121c9c53686c10db621a49d587a1020600943d8806a8457136436b853b09f613940ec93a9172104de24b938f089e14e206dc0db045615cc3808679045615cc2a680db0e021b4caa281370aee1b2c19986a11cfe10ac94d8e3b13d619f422d94fd124a000c10592492e2e0064073888f00a108ae06d8699045609347368ee4849b4a6c34c86ff0d420334380854f0a9a15b433e87e509a25c5c120c1752e5108ae06d8699019a1bfcb088681293249341c0949d050a466a10bc0ad2eae0334460822d17ad036ebab929b042e086c0668213045a08ac2b980db293908b6a4c941b085a4a12115c21b2536084c0668bd68437153c5ac9544842f15dc2b782530a9a4a6c0e382139246030c943870a84231784976950c841f181c640420985563c820c3d52508fe29aa0a4c67723460aa40ae40e5a42e01aa064c10d0e4e53b203ec2c100da06cc1238785235d0196326891880670f4c262845b02ee512a018c03100d604f436580a329ee28e4043803314623f2c283861d07fe00940fe875100874d6c1054033806201ac09e86cb29ee021c0518a39019a28d4064853d0c7628f403e8a3b01ca28ca018c13d0d9600c451e8033147652649b48623069228e4a85939b145a01944f64033806228f403e813c806305240198031147500ce905813c806300c451a853b0412083c51c4031946615fc2de86ef027a1b2c45286c50422010c0198031093a084c51c876311c2061c4f682db0c96085c42983c707560ec41d942178aae28c4004875a8427127401880330aae04f4452820f088a002429c81bd02da46a2108c557041228e41078009092e26d2107c13d273627b40649561004908262ab82088087155c09e8043027a083c9cd89ec841f28e4324813d0d9616f461486c50c5a155c064825f16ba083c01282012ac2002424b87611012021c1ea83df20ee18bc82b420f887228e42ab813d01920094100956129da170c00488350c9e125c404880b2346543404383490a82542c27183df145a55346c24209808604f2064c13d0192082451c8853010e083c3068a3a841f082451c88570193082451c813d0192369404340c9841228e4051813d07ee1834a9d80c91475082630385671475081634481df80461b6a09ec1df1472028c51f8c7d03be28e409e85112ba6) (q (ReplayFast.packedGroup 6 0x2bb45b78e9902e238dc6604107a9a21d0a076cbb904aa311a06bc6cb05e624f468040b38d961c341918eff063d02960cb8eb8813b3d3c2eb826520b5026e3808640812b15442a987e4812701446018b431e622f02046c0cd1a6101e60398a4b2396011e0128079008e02345498a010c9601cc52580090dde1ad437d87a92ba63c3413e408d811a10e4b74408d812609240468079152600943b18a8d269e07f4426883903ce3e3a049c073149602342b4808d0ec601e45498a8d0c92011c00480251c3204f2046ca01004a07e4012803100f22a4c500864b008e002470c4047800a02340398a4b00f22a4c01288bf05f6280404a8a8d008e024a04ac0732ba6292a049c02500e6292c03c808d05f628045498f0d05ee00c47a087a50f3e0b7c3cc92051c5e10d419d408d80e6292c083808d0206024cb9a408d827a041c03c8a9301462a342be864903e201cc5258025184a1e3a023c047006101e6012808d02aa02340f8807900e6292c012858903c20264a549385010e263428b81f92e4e28041a182d3071608ba046c13d011a28040398a4b004a485c3d2883b012a112481280511cea574c546409580f201cc52584c90e7a07a451583330285023603984bb149501e60398a4b004a23140518a8d00f200c490b87a510761e640468a0105a6073cbb481cb0e3a18aa046c64d1cea0144814865b04925a1433e4079814606ec5464075811a5272039c07515260254546807314fe1bc404d8a870a7601e42be8dcb0c025354b74830f0cf1026e03c834700ea01cc8e280932dd25d5c90140958ec601e603a8a931402009471b803080ef181ca5240758062009432e80750fc65c045004075869252cc59f4073827a01cc54680250ec6280403a8e37152501d63b183da80e703340128073006223140f593a7076a4d6c50083511ea62a4a039c0cd004a29a400480731526112c53a827500a2123c2bd86c5027a1ad437982df12b220cc8a1879f0b46485a039c0cd0012166c01286b50dde192437d87a90f7600c413e827903e23c3408180d680e305349d5400580f20014039886900e2077c360807500ee254c4d88261120101e6002807310d207ea038c07310d21f243d6800500e201e449088ef05ba20a490d947b04f501e603988690f5a0014038807700f21b0c4e2872b046e1b6a03cc07310d2001403c828f0db501e6475807700ea46040f880051ba60292039c09d01361ecc3ca809500e601dc75a807911962ea4076858903324e1203cc09b0f66025403c81f1016603b41e980988167026c0fe80798f663ad400284a310321e8441b809500ea01e417b82f129a2040c34986950d122484059802301da16a489e83b50df204742938954814b00144b889368137026c0528161012902763d9809500e201d403b88ef1df20cfc47583491999026e04a83db014902560b280050e4e026c04a936081370274434809a813b1ecc04e4095909a21ac04a416580e2026c43488730f66212c3e7816904f6094c1a4809d02ca05ba129c16904f6026c434884b0f660014038836901ce027452a816f80f201dc0b74169813621a43d9919501d901c614b8293000a01c412982d7126e1b0c0b48f3e852f0a4c002807104a60b5c49b86c302d225fc36d4253800a05a4011825300e10a4e0b481fb00090a3e360892a84c307f48c04253899226ac019939d04f507ee8ca882904f505a6038886902d21ecc076800505ae1ecc425936109920272076c90f1d6a257a052c8190f6601d403c80a503f63ad407641fb90321ecc4a78eb50149066646588190f421e5403a807900e601dc0f8827105e21be4325869512ce149cb57844912a905a643487b302d2212c03c80771d4a13244d5864f013a09ec0b7c57f0c6d05a63d987a100ea01dca5f81691d6a39c44754169919623bcae1892081db258c4aa40a580ea01e405240b38332253a052c8fd12c6241204ec10d1d6a259a038c071013a25dc0fe88f2813b23cc3b181f9119d026e0028727012b00cc36f407191e601d403b9181128900562a1912d09261b141ef84e3101d0016002896b016600144c1891b002a238c03a80771d6a0a5c8c087b3020607c43e4898e802b001403a807712365bec4b54005816603b49cd86b7012a027404d807100ea01dc365816f2be600140b490b72a1a5d941298ff903f63cf46a280a51fd6197449a844d1fee146424b85610a920024034814f126226b4412839d002907ee1b281fa84a718f45ae41fb80e2030c03a80771bd63fcc06e83111d4505a6002816f27361b2c03a807702d207ec9b48f1d1fe639848d18deb0cd2492403b80751fe21adc9058f9f046a3fb20fdc005273605bc0b48deb035657cc365807102db022c1094169abe61b2c35b8b5d0c7a468c0d5852b1e8d00160b786cb27361adc0028b5d0c7a54348d1852d1e8d00160b781fb27360ab436586b700e601dc85b950d2eca068c327836712723cd42e7830d1e3e1ab42bc86390dfe05b40b480051e4e04ec44c8031117a397c012416fa7361adc0b7960504a64e6c365807500f201dc7fa8b5d055e07b403c807500ee3fd49cd86cb0cba2d72129d39b0d9601d403c807704a63fd49b48b5c84a74e6c0b781fb8d6e58120b7c6cb0d6e01e403980771e6e11dc5ae816f216e468c2968f5b1d2505be365807300f201dc79b8b5d08ee) (ReplayFast.packedGroup 6 0x2a9a0b7c6d3021e05bc2d986b90d5621fcae3416f814604cc44290ad0d561aa435c80670da60d8c1aa816f28662a9ca37971c81630d8c061894310fa5c3a027c6d3110a019c09983630d7202c41b2948f0aa6067c0d281a91db60ca444881712b8e013c025817882e31aa40b7c3c50b71043e369816915e6043c096c36515ea523a087c8850cf2193c0b480a300ce04cc8568099025a3d7c0ed810f0e4e421a096c12d014605a409983370fba2cbc7379096825b58441928169005250cc09685b682d31ca48ca82a0827f028c09988850a1904b63548b47025903f6139841304b6107420180fd1c7104ce09983d308a259045da83d3027e026405195ed092e3c74996970c827f028c35186a10d9627341e995ec809f013cae340998cba3b84bb3858902e202649bb8bb3270a574c227941b2e4e466c6cc877f005e475cb2140bd817a03041af866928c9005e00b802302d21b7a00bc01700460a3436f401783be1afc36080230dbe1b5c00b90ad2ce61914686401780461b7caee81df0d7a008c36f803326d20d2409f967315ca26245c7941b03fa005c0c141698da65d5c26c80330cba50949b4867d115e15da043c4ef010e1a4200bd19110d608141784005800a005a090c0050241059e002871482cb001438d4161800a20ba0a1c0a30c5504b6b8e823c81a707e49a940c7ab662e6201fc59b009a0fdc9cd950b0416031c766803e818f474430e966b01da0c44b2f403fa7360134309803f018e021406986e50ea1034e0a180d2818f01341fb8a24807f00fc15c939b009a2e6455086050c9a4ec441f8789048e01b4012403faa164e6c026859b018e0584302812d16be2a841058ecd064220fc160878920ca00fc123412da7363b340b0804d02ca166c10580c72a160fdc512812d0c0a059c275806d031631ea0b3ca4714d60b041ef905c825b01341fb80c7273604b4766816102ca28942cd820b2a1636b40b4816720f505a69cd859b025a082c7668dad009a0fdc063816102ca2894a8586e520d2059e1ef82c118f50596096939b02ca27dc372939b1d9a166c105804d00da3a220b2d39b02ca3b342cd820b009a27dc0368e9082cb01341fb96cc825b526402681610c0a031ca85939b1d9a04b441f87a9242e30449cd8ecd009a058430280c70b36082c83283f7144a41f41ef82c1160d05860638b9902c2542c9cd804d0b36322458a82010416062c1609065007f00fc6d641618c260132032c6c500c905361ac9492828742142028e94825b53b46948e75162d047672086e5143d041e0d181a5216d03ce372872280eb1b2cbab89eb0b3e067403a929b1e4a5d9406140ed8d96524c331861d0b21035ea8586ea81673b8c3728ee6813f0cac1ae80b2810f0ee434586f5025901cea8594d8809b0204026807301d64074693901d2ce62e740fe8087191a027c3698c4b242e1e843e48162813f07a408e4087a03a2e740fe967300a212ec2648b19103a041a026c08100e603ac02686290c3e2e746958d2700a219240fe8077107e1ea490b8c4a809b020403980eb009a2aa46958d270c92021c07b842e810f270cb088087249a22244a38bd72a8a1f6a043d67300a234ac32495d9173a2aa40048861107601da026c6cb26ca225c0048087013e35341459673009a035c0768b971712009459c820f173103b607980ed19ca339c0e98bdc81db123c0768a7b14f220c451140f397ce340c0e98d0481db24f475d87ff01d9035e0868d0719d229f449e8c48810f1b2c44b936501e6021c3248c87172e346c53c82f319c9021e3659365112e03cc8cc84d92c2219e433180d7010d03ce0a1810c810f0024377808716be31ec5238c6f127a304206bce01089a0e8c2194087996a0024043814f00d229dc06b806a810f14940d9885b14be200c22883b5030d01ce05180f300e6330c6318623129632ec5b786cb194a0bcc043407382ce58cc6d28c8d029a01ca0aac64b05be333a0a6c0a31a422e74179817d19d5050e68f8c8b19d20bcc53e411d80a20cbc0788bf681e703cca5f888481e7330c5b79195298a32fc327865d0ec6330457681011841020604095d301920e1c07989bb284a241c4df95a91dad03ce1a286d701e621f41ae8ea500460d8c8e582670a22336433b8e110dfd03ce16b8bf3172e29e468d82dd1ece340c43481e50f423394ae7935b1625032636b83450392510c76e89732a8a153475288e8810302040758387023a241c5af8b97169a59cc0a18b990da61afca4a886910e620dc3e78163021a03cc06483b51366114432794b30e123b340d5818d2c7904761c3811d2d2e59cc2fc814d190e31146818ae51a360b7c3908155222e21cc15c81030f9e5834038414d92e20d8c2fc91c92d2e32c41c3814d1c7a0556a0d91ad0066113481681031c950536070814c823b0e1c08e8c4505de05363f18aca823b0b7c08e8c872ce632240fe85ec8287039c4b88bf30626050a08ec6f30fc659cc08e897117e6050e2e38d22823b59cc1c386d3027a002408e8143029a13c483a81551626192c692415581c212b20a6cafb01c233920a1d36928360d2415c87251d5a1afc134413d86c61b4c94d89dd113e5d5c10b80c2823b346c1448b108103020431287c50ae25844a4c930a81031d8c0518b6f15da318c6108cbb232a32fc35f811d194a13c404086dc823b))) (q (ReplayFast.packedGroup 6 0x1e8440c87ab101620b408780d517c233d466e945129a201140698ce50a86461c4a885230456124c40980530b962712087c09300260204369897101ce006c5c040f78cba046432082490872467c29385210322054a040c6d3012625c400980e70066002436886bd0d42020424880d50dba21a4433880110321eac258865d0c8210e429385210a824ab41a480f7029e34b48d28bf881ef44b45c68beb18fe0cf4b1682dd1f2e508206ac0930da6004c00d80e681031b4c00980e700361b4c00980e701a6020436886a128e6346c6918d03190e2fcc1ef8119102609248cf8bd2813715ec2bf8d3a802b0f7c3508543002a10e404d912281a71a8435195470e024dfa049c0090d96442c027809301a61d8c5d540d38d961b4c368805103062d0c71d8003065e0d0c25d82d326da043432786f681271b2c55586d30da201440c18b930d7a1a840498839108a39d45d5809900561f14086860107fa2de2049c6cb1556053c40d809318d60432049c6cb17261a8432e95470c82391c5ce404f809e024c00d86cb0da201443698be5043a1af43b18cff160a00ac2bf95c30c0218943d28b330501024e02786cb0da2014488586d30d7a006c3b1802b0c021894049821d01aa31040ec8b0f1a3207e43de891501a604040b482bb05861944036889481ab0b745b5848f01aa2b5462e8e5b2b850356247821d01aa2bdc59683df0afe1d1c42185d481ab123c10e81f92dea24ec3d2879f0f0e1eac4ac8243234a15fc15c8349070a3282049cbef178230243b1857f158206343cf96f4809f013c3658c590da6300c34c87e30dfe2c9c1a286611935013e04986cb0da2014405395870d1a181c0fe857b22161a8406a848f2b92013c67f864f2a8d035636586d100a2181c35095c908b23462053c8310dea06ba049c6cb0da21b4c34c914b1582193404940338d9642b436980a7006625c4605837c814f1b2c36980f7021e1b4402880a70d421a8c0bd80d50232092400d8cad19a607f43799181106205449c3958682f71b2c85681e10dde1b2c3688051014e002465681fd0c0e192425240f78d9642b407b81e11a6103de03486cb1a22123c36586d317fa1b4402880a710621bcc03540f381e6101a064d4c90bc63a9205ec0f70a2102767a7809d093e3cea00dc7630131004e009801b06c206fc753401b868a47141a291c9003603240bd818128de0d1436b80bd0dfe248c33c894301861c2c384803306ee11d46f98e1b08a106061a281c52312022ca4f417b80261b5ca378333059d03a60d283568027472ca458ea506ba21f4369802305f20d141b4946d0302004c32e817b0e221bfc33b81a9034a377c6fe8da11b4e0a6c074833924a906060df8e9c81cb165c07240a183021c2a04ad217289a2ef200dc3450dae025400d81c5036a38d200dc095068a006c05085530aa21b5c49380c306c60e1204ac345003602540504181844a249a050c0a11e220284351937e814302848b985370d3a1a644f0870d0e12249c16887528143522cae9914913c20d14a3787270332262c65591c5014224a408181c5011606020ccd48b05ae574c25a8727019a472c0048206832f042c71641238ec6048a0c6c6c519b5061e27191be81cb03940a7412d8da604b20c1c21d168505fe2a9948e82fb4d6c0994075819a01d20b4ce1d048904fe9da91ae824f1bc4987408f824e31cc0be8169011e04fa0b4c17d178a049c639816918ea31e419780e7045203c20bec12718e605be3f1802882b3193c473412782fa05a463a860702de2f144b88c79024e31dc0b48c75203a2d6c0ac8c5e824f53b441c86490dde1ac4093817e82df05a463a818315b239d441f87a902de2d6a0c1c183273631e20c1c01710d21e84606921716b5049e0518c73024e05f60fe8b5a824f049c63c8183178a005c4348837014631cc0b48c750c0605f4a76856b18ed060e0938c79014631cc0b48c750fd62d6a093ca43024e18a462f806d014631cc0b48c750c0e31b4b6583df1dde02ce0598ec4824f060c09394f6830731b452180a318e605a463a860718be2ae4036953682fb028c6398ad916b605a463a8e75107e1ea40b7d6f5181905a65ad919518e605a4606920b18f2005c43487a125e905a68ca8c7312e2482c63c41598af6183436381590f5a210c8d294e9298d04fe31180a32cc1015e16e945100ae1e7c2a087ab1b2e1c32092c6b51345048e311802b8266028c01588852cc100ae442802a821f2f345f7402b8266442c0878169232a00a404c80a307d60764856850d047200ac19991008057048c393805116f22bdc5ec85c50b7e17040fc802a821f465401481330132028c1fb9661215a143419991010e4e18340284067ac22030c491867b05521c2a027c21d00571b1416e94d10f4a1e7c42387ab024900a601480a3026606c2014c13f0266028c0b7810f0056221403383630b66013c856802902e3471c058402b81321b4c5ae810f009e05bc0518363026622148568067005200ac0b8826f154d05c602780a306c604cc44290ad00ce05bc01480b10116013c051836302662214856806702de00a405880af0da6043c1eb85af01322d74015971901321b4c5ae86b90d5a115c1f28f1d03de1c3418895fa805702c405783630da61ae433b87e524921c2422b845b184e10f2014c02b005250cc1138b472e3a) (q (ReplayFast.packedGroup 6 0x1adc35d803d006e178ca09815b050e03e46e284cf1b7d00f6016867d0d0200f42f18036807b00b434086b70d7218ac02d803b0cfa1bf401b941302b60a1c06c842d007a353c6e08dc51b6e36d46df8dbd1bca06542318fb10fbe385201ec6b9007903660168a7280bb00b46f280d91aad00ee26c856f0d6e1aec13a4037806e00ec6a782351b6500ee11d805c806f00b46ab8db70462371a016c03b006e00b435c86b70d7604a41058d4f179e5b0c06fc5131ac900ee016803b0073459401c8b40807700dc01680eb0d721adc35d810f1c0e107420d8e0b1c12143409486770aae082c7068dbf01be119401d8480821f00b407586b70d76101408740378d72097c105825f006e037c35c86b70d76353c07cc07f179d037e01680eb01be35ec2028b411aed037e01680f901be00b407586b70d76381c087c4090a26383a07cc02d01d61adc35d8405083603e42898e0881f300b406fd16500734a24228403781be097c01b8039054a00b435c86b70d7603e49ff8577001242b469f8dc304d641d45e740f981f200b407586bb1b7237cc27a82c909f1037e016951c807300b435c869b0d321adc30085951352575c4cf8696806f00b40418b41006e03ac01c84051bba09946e040399aaa09946a740379b7e09946ed402da53600e409e810f01be1adc4c8833712d2073433b8dfb005a35cc52e8dcd0462000c1538129233500b635b833707ee00b46f98119006d00b62ab83f7085610b42b6846f1be200b46f641198dfa05140a58d9324ae095a087c6b70d760e0c0a94039827a055430083f705721a6434f86b7021e0cdc199836906ee050c6d48d4f1b7606240978119036e085401c832902d2361a097cda9025e04fa0a1c6b70d7205040a1410f8d72043c6dc81290031055637e86bb14ba5cb2087c10f02a905a637e86bb1eea3aa2087cd591b561bf435d810f028e0684754825682ab36ac37e8d59021e051c93b825682a707247808d70827b04f40a0c6bb00fd04f60a08991037e050435b80790d7204a410580f9179e353c097cda90d6e0ccc37e86bb027a0684097963082831adc35c8141028704a45e7414182521adc35c86bb041603e46e683830fca337c33c8c610a22370a09fc13d028e49dc6c3413d8d721aec0a381411b06087c6c6410f821e364a08cc0792476005a07cc6b90d6e082c07c410f9ab205046d540eb81d6043a03bc6f900ee07f4a8740eb824603aa087c11901d600a409e810f012504f65bc80eb02322bdc35a80a3232a006c099805119ae00140048c2b0afe055208cc76301d5043e00d80ea81ef01fc67c80f72a16023a07bcc3314c601a40d98b8101ee2bfc09f96f481ef01fc9cd8cf8810307f4b04874880ff004c03f8093000a19749b4870903564f3ca0d407f8fc601fc040800526d20d9432e870906c619740f6847501b70f6c2aa40d38cde321204dc4b5109d02063f186af002601fc004801710d202043d080290112213c4118ca30136360427880d30c922b4c06aced3242d034e0118acf164a034c8e886630692319c33e40d3802e219c591857f031a2c2a04dc01710d21e8403f80e1012b192cb7a8c568113319407084b48103417c4278029131501fe002809501020d8c4ee80052eae028c1a3807f2296515c094888901861724044925a812b5d5c36b8093284a013a040d29b06c6277400297570dae23fc0618053819a04f45eb94991a1e050a027c65d0cf219f410d821303ee15dc68e822d02850016002809b00661b2c36986d10d421a6494d86ff009e01440518bab0cba04640e1867d04ee2aac5b481830381013e34c80330dfe014c35e808110d2025402786dc812b0204434809b000a014c36986bd0cba19e430089712a2a1b62040c0130136001436986a10f66020408c897104922d8c59e912f16a1001601980a30009013e26c85b50aee0f2c0ba845a800b1a648a58033009e014c06686d312e20014578956714dd00163698033019a013c4b88419009e014c26f86d30066026c35e80cd12e23e2c433880b10d2206440087a128e618b4069893312f22aec5f99567212212bc08283b5012a2ef422881f512b210e4002819a81a7013c02984df0d421b4c019809b0d7a1b44066897101a63e2c43987cf10ce1eac43488190f6651cc16e8c05289a25040cb8e2d03aa041406a83010696469459140d589be315462285810a7a05943b580f681a7004c5e581e51491029e40587ab05ba08ac08f830b0b96135a04dce290d32452c36586d10da600cc02980cd0126561c04080a700a2026caec86bd1e72034c07580d50772181475082dd0cea2fbc4028bf681ab300c68a8d2705ba14f4a96807881a700cc36586d30126033404086d100a6029c1fb804d0a7a034c6018d15073a01e2069c6cb0da21b4c01980cd0126561c04080a700a2026caec80d30cea3464b328b2c81a7014c01980cd07ee013436586d301261b4405380d3076a01e4084959d06e23b22069c0330d321bfc04086d10197116c0bb80da814f024c028832f0306032a049c01301cd0206051803280a700cc0518033019a1b2c36986d100a60144ac38b8717ca029c67c40538da625c43b386d3002625c45c08be1011e1af436e944d10d221cc3d987cf18660d2c180811b15fd00ce36986d10d7a00cc049801301ce25c40408069011e1b74434886710e2) (ReplayFast.packedGroup 6 0x3322053c02d195d025e0168bda80f700b42d64071805a395202fc02d24d50176016832680b700b407a4057805a1342026c02d2645012e01686ac806f1ac438f40019bae0f24000850510ba3d12000c0ef07920174261848d098a1364038804b0022000401b801312e232f436e886910ce20643d5804d026231fc61f88a117d501360358c8f1a162ddc5fc4037a7e20f2402e84c5009602f48e58049068e00dc79c404b99620f2402d938e80030f24a6a8000809300b437f40018792000402e938e8003000465896970092113405780bf00f602c2024c05d1c95000602e805f00922ba4000404987921144223960f10121424353824f009a190a000ccb1000200b41e492410985000602f83c908a2111c3538643000212e402b4001805a32c41e497450092012c00081dd047d012665886a700be190c1e4974508a2111c0248443005a1a9c8a080711e8a126c35183c92e8a471c5cd81bd261a356c19b822104a2025c08b8f65028e3a2204bd0051ce608ec80d405f80ba00b41e484c32c1e114431e8f4b0e9e55a433e405d9962016e016924080af093c026c0d9086d012635588fb0092130a01fc0110a76053c58d8b0900d615f436081d68077007c0108598805f004c0178c7f002600bc5e580eb0076323c27d8a490dae38c201dc013005e2f2c5b182dd01ce03ac066801118fe2924522811f0076325cb4c866a8077124c3618609014e218a017c02d01d600bc8a58beb167a13a47c588690f423ed45ea402f802601fc017803b007e4fec9f0935b1e2d00fe01d807f007b4d6c567403b805e1b0c9fd86dd10d221cc3d987cf00760094a268301006100ee36180130dae00bc9fd86dd10e61f3c43487b3066a145472e88a7171a51341808c3e805f00bc5c6802504062d42017c02d0d86004c07580e72296275436e88670f56033400882dd005e27ec5858493234e029c1a4866b164500be07589d503f25132008c0112a1600ba01ccee31dea0fc40208e4e805f00bc008803f012d00be01d802f0072004201dc03f002100be008803f005e00ec02d804d007a004401f802f06d2340c02b8d1b132a311202bc99900210136008803f007a1b2c0268ce5021213dc681947300ad00f6008803f007900be017801100b64e6c589405b82460042017c0110d9e00bc9b4805b06925c02017c0110246349471b805a802300bc008807f02fa01745f9801710e61f3c434884b0f661b4c05c8c8726b62c4c5cb80c702c63114692824b0c9615fc136405d809a00bc0638609002201fc9ad80b900ba2b745af8bc70e8a21a400b405d805e004403f935b02fa017c02e8b39120e03264ee889f0a9a014c17e405f818e013401786bf0c121b6c43987cf002201fc9ad817d05de2adc02f86d302c5031e017807f26b60134063860f001e2c541778b98818f0044017807f26b605f405c8b97190e2fcc5898d23002e4744434887306921e843d987cf06da430c6224011805e01fc0be80c9018e00442b38d22818f0324017807f26b60134307800f018e494c5cc40c9805e0be4026860912e20046017807f01721b0c9ad84a302fa2e5c6438b13188a0b7c929834b1952445c0ff90212eb604ec071801080bf2c5c01780b901ce005c43488370e4e2c4ca0c83b50afa1e84433807f26b22b2c4ac86c10606017a05cc013005d011e0169146805f011c5ce804d18960b7c0be935b0192349c58c91cb0df2080464692170f4a1e7c3d0883b109248143e4963900a21b4401780b71a55011e0168b9d009a0fdc6758047017203e48a58b19014612cc69340f9801203260168b9d0dfe1f8c20f8c4b068a2c6416f8c8d019200a469380df8c9a51f2064cb9d18960b7c58c8bf70696361204fc06d0315025e0918c8680bf340c0708b0680bb2a840708b9680b7048c622405986563c4c064809e807b048c53c403b82462fca01cc123172d00de01686ff293232c4458941b0d4e5c5c71e402f8da2058a016c02f005a19f43838037005a1adc37e8389007225a419b803a806f00dc017802d0cfa11f40cf86691136115a01bc02d00721adc35d8037019a09d42888d651ba208d46f34037805e00b433e847d00721ae4a0d8037089900ee6f08235000500e601d803907ee00b437e86810cfa187c15a8e3b28260a1c01e8d4f1b8236dc6df93f31b6a36e402c846105220c541888d8d1b76064c0b3403d8d721adc35d80f8807700b4340867d0d7203640ad803796e600da01cc03900b603ac01d84090836381a01dc05b01d600b4340867d1ac610042068d61012e357a017c02d00ba00f401d86b7005e379c6f98d9d06660c5411a8dd0805f00b402e8de500b2037c1fb803d0d6e1aec28885570ae600bc6c98d911b36367c19b846306f212246ca87f5052a0482017c02d0d02187c33e86b924b200bc72490f7006d0176016868101be0fdc01e803b0d6e1aec6ab8d631ace35246b2805d08c610ac6b0805f0a223dd46ac85571a96483424481911aba1fd414a816081bf00ec02dc02d0cfa1a0435b86bb1e5e037c07586b70d76144c245403d805a19f432786810c021ae401e81f10416016c0a0865d0d6e1ae468a802d0dfa346467182492909016e01686810cfa1ae401e8b7301b20ad402d8d671bd208d46ea405b899e016a06cc47b25bd016e0168de31ac208d46e7403d805a19f434086b90dfa)))) (q (q (ReplayFast.packedGroup 6 0x248c1ef854f043603ac775800480f31f8c01080530046013c00980a3001603b415c80cb01d603bc1da9419107e1e2403c80af2ccd03be065929b0146116c06e83e12eae086c10940cb8092033402780e1014659cc21680ca81db033402780e10fc60084051800b002615f41bd867d1086193c33180510d8a17441ef80eb085a11440578f0480a70084051800b0402013c009805305be22d45d686012985014e94d804f019a014c037c0052eae086c0b6949c80a7014c02780210026028c005800101d601bc16e8bad0c021814b3c805080df008401e405380421f8c037404f8cba013c023867d13d6167c1668ca6809f014c32e80a3000219e407683e1284a0084bab804e81db00840374053a84a0084002805281c301241208576802b002400a40d98936036206fc3670cd219f200ac6070949002e005801480e7002c03940d58016060a03cc00b00f1001e005800681a3002c5b640c98016550a028c00b00a102be0058bce815b002cb6440a780162daa04dc00b1e7102560058fc08127002c48e408d80162e4a044c00b183501fe0058b6880f7002c5ab407580162d0a02fc00b170d012e0058b048083002c573403f80162b5201ec00b178100be0058ac08047002c587401b80162aaa009c00b021a2dac62e82df0026008c0b7801a8047002c0238ca1021a317416f8307005e1d8c011402f8016004c0868c5d05be2dac00dc01501be1f8c59640138016011c650810d18ba0b7c009801b060e008e6c28b2c8037002c0238ca118ba0434009820d1811004e00980a302fa0022009c00b18ba006c00980090692002c00080eb002a04349ad94b31a322cb4327806502d5006e00589e7019a004429e8cff26b60322009c00b1a6e043436989e705be004c37c80090a760044000811b092e2cb4af689b5076a0f4c1e1801511f6080452782f10af258da009c10d0026046c00bc00b00523ce2009c00b021a034470c8b2d0052080400a400b8016004c36b807f00360102007c0010c55002e0058017001e004c189802e8017002c1748013039e40a432d97130cf9002e00983130026002c36a807b0f86073c009401781f6004e03f8093002e21a43d0801300464d6c072807f26b6024c36b806e802701fc9ad80128077266c0bf80c28027024c00b88690f42003c01f805f13160254009803f00be208c4c5807f000203ac049801710ce202c0078b2511be00f478381031c9601d40258089015e022c226803b08b5022600788df00fe0004075801306c602c416c814d161619f40ac8b228097237c00080eb0da604ac75f88fb0162293c025814d161600442468b230a86061a03ac09306c61b4c35386a900ea3afc058814d017e04b203ac07f0d4e130c04986d300764c2c2f4932c807701fc000801710e61f3c43487b30dae00ec1a491d1291e18ac3df952880773ef41b78151035a00ea02fc07f000203ac04983630026005c434884b10d61b4c00786af024e026c008929b092e2cdc4b280ad136a030c1e188fb0116115c52784390af2017c5928aa5007a18c4783864f020619f4a59888b03ee54a202fc093002e21a442580130e4e003c02f8b512a12043202fc8690f42003c0af96f5182900fe099807e804705f403f400f8fc64a6c4b8807f00ea005c435802300be20dc2cd86d70d5e000406480e1001e04d456986492832049c1da80ad0021003e03a859b0dae25c4064808900be1e84007864901aa262a007c6d70192038403f800f002e219c01188370b361abc427808d076a029c01f80ad80921df49c740a78e060432046d4192b7d01d62cd86d700fe1974000800f050501be94d80c880bf21a400b897080af017c85b830d241a0c441b180590dca52641fb86cb07fe048c010822300ae0e9c1da84bd096e03f40778025006208cc540896f1165017e37295312cbd016e365861d2cd603b48e894930cc60acc188805f014e24b423c807a802b31643f180151a2a2c9c03c80471936276c02d8d3b00de0324601405b802a016c68780418002261a00acbab05be01d400886f100f2011c64d8d311f9233e40468b27000203ac27e80411e721cf468a851500a23bbc00a8184808334c45d58075002256b4020408d80f22eac16f8075002234c47e4935b19f101d63f18c59008e326c5d58b2707b638dc69d407380920d1c1ed8f3880b7016c0238c9a80b733e42ab808d002214f400289db00b60d241a5870d0e16300c9b48bd71661016e3f18bab13b62c9c7818d3b00a75d5c9b48f11009e0d94029821280832a3416f86f30d6a46ac0818d150a86139cb0d8797068a326a01dc13702f10086365803b004202b494d854d0a9e084a010c0210a0e142c94d803b0ada15342a780cd0d96030c04591c708ae5a9c1d1804102f203d49e0852d0b12012a020ca9511ee162402d403baa1a4a6c3f9402180e6008446c803b00820e842148210807701d48d188d913ba00ec2bb8677038e043c11780f8821f468cb1f85e3021d01d646c862922aa0c4401d807501d615dc995822e821f3bfc110949680432364314919d144a008201dc0750246082a010c3fb086203aa00ec01f003a008401d82ed0942012a07cc62901d503d60bc829d0a5a298420b402d805a2bba077c02d03c5039e016879c81c700b4ab440d9805a0baa063c02d1d8d02fe0168354817b00b476d40b9805a) (q (ReplayFast.packedGroup 6 0x19740b18f11002207b43e48541092210e477d400f800600043f180290016008c00a864d001e012a00ac7e30006000401480af00061804011805100021f8c01480130042002c2bd8aaf001e0022009c00b0de61a3c03d803f012a556a003c7e3000600040038047011201fc01180510c020104014800b0af6193407f40078fc600840118003024618a4002836300b2004c00a801b0d963c441b283db000d006e1a480bb0416180412c882300364ec441a883f10821e6c3d480e5003a2d1454c810d04961d74298905504e20ae418880830a3628942e6804e803b180405d8823276220fc3d4883d100e082c075921705e21a5472b8a25011e00c460784fd00da0f7c0dc8038803730545b18ae119320b7c3234015800a016400986cb024652cc9b4864f002a30545b18ae10202326200ac00500b2048c3659369104652cc3278013000602ec30093b1106a210400a8b4502222a6200ac003000a048c30080590176004c365936910464ec441f87a92966193c31480eb242e2b0c0328c0e8027001400186cb0246180401180bb16ca25f464b8ae3182e004c326863f26d20ed41b2817080272d9464b8c171d5e3272006c83f0f520202003c0210aaa45d405a80b080071a04002816f29320054008800506c61b4c0118021000e003400994c90dce1ba410584d927fe0b6400d800301ee00740168109004e3bcc035402d806227ec71b8a48804f3f2417982df1829007662b8a8b25fe34ba001c0031da600243788027003a2b4c60c80371479007616f92170f4a20ec00e8b031f9227fa00ec64d1cea0074547402780d634cc4158b1e800700240fe802700d601a416f800305ea27e2013c6490de200748b38030803b1bc4092808f0432584a00dc0050da6008400a83630046053c05e91750465004e0068021000e0024a4c802300a2004c00580af0c0e51aa006c0050da60b54b08929b115a266c0fb80e9291d001ea4c935b2396001400d80170016008c028801500221bc401080af000e14ec303800c8037005400286d300460084a6486e70dd2055c3bf970f01d6155402b4015800a0d8c36982f90046159400a8497286a526400d80ab003a1a040fb87e505aa03743b080bf005e0cdc3738157018e03ac1ff83a7097a03f400c834f0c261834544401d82de001200dc6d30aca0d8c01d40158cf21a0400280272932008401482b90c9e008c00e8051014e004c00b800b015e005403d87930035007601080050da61a0494d85650066154c33c801d00ce03740fb850f005a00840bc82ad08ad00d60a7806b0b2e3862019c0050da61594340929b03ee009c01494990042008ca45948f007a0c441868033049a00d201ec20b0dd2001c0578062806b1a0400286d30aca4a6ca47802700520e9c105834903ee52645ae8679004200f401a853502a208cc0a7806b0b2e216201ec021003a0f342874033800a00a41058021291608cc003402f8416433a013c681000a4a6c16a86d30aca266c0bf88ac803b008c3338d7503b603aa002c0330003000436580270046048c01e8005003a18a40758a25005e00aa019c0010d9600cc374403d8066000436586e9007a008c0e881230086440a01ec04702920002002c047004e00043658021000900ce023832c805f01c41ec402da03a18a43658123004600b447b93371785009e02387e30002048c105802303a24a6c013802f1e4a041c59b80352e92024422d402f8fc6000409180330416008c365803d0cfa00bc334929b01d6009c2b285190186037c21f80c5238e022c22b852f01ae0cb42ed8e5121ae3994710809d010a063c02292ab296900ce94d80010d96159410480330cee02840ae403380021b2c01986e8807b00048b086e300670134196402f81ce52ea015c0f307f5009e15f80010d9602e424b8b5d04ba007c24e8123009209dc13f916107b2116a002c671004e3c42001c201242e1e943cf8849240a0b7c05b4001804638ec3f1802300a2008400180990cba082c05780050d4200cc320800127461654315907d20a217348454005a84a197478893690356506c15493cf01a60282001c02300a2004c053857f0056024c06a807500f6006c05686c705ca192c001832f005e0014885805f007a193c319884d10a2123c046402f8036008c02880d5000204cc2ca8095041618ac067402b80460144009857f0056000409985950016034404d945500b500ae002802300a200ac01780f1008e0cba01ec7090e1608940d58377128500ae01180510afe07e4325802b007a0404ac588b48057008c02886c72b8606bc3d2879f0016211c3d5802b234a18041a49459298d016eae492170079013e82b8f2d04c64172011c7e32ce6016c331804f0cf2185c057820b004603ac5a080e30109014e0578aae809f198c33e40238cc619f48e8804905520a141ba92488043033402787e3253600842f9866323a21b44a4e867d01420452010c05301d603340108023009e028c064806f00f25274b5380c10cce15cc04b8ca680f3028c010802300a603ac064806f0572013c00580130fc6006c2be8083015e0dca037c02100460234076868080a74a6c066804f01c2141403740238042028c00580230c0259e4303805080471f8c010805300464a6c051800b009e004c2be80cd00f21a0433c96790c9e199c02889b3293a1b1442180dd0ba2) (ReplayFast.packedGroup 4 0x4c0fe87490c7e002429d83b500224e9c51286e50225004e00383630006000431480eb06d218040108025036613f403689ef2336264ca0d867d238e3afc086864f0cad003e3a886e5010900360018601000e0004091862901d61f8c0118031002606cc0068015152d003600180010c5203ac00580070fc60084011860102460034018806d0d960d8c27e8013001e14ec0088497017e07f4b2b818b0f962b448dd807702c60d2416d80d90271004e5678b5103f201f2007c1b3001e004c00acd4316a5004e3a284cc801f410449f84cc801b00245a48c33186a2b1c0068e7480171f8c00380210946002400180010c5203ac36581230c02008c01a808709de002c00782f3002607e456740138d660be4379840f25e6216c406810b020a200c0fc8b2311b62c2c0f986c5091e0f7c8df84d722f6164c1db916d02c9003e00180010c5203ac01080070246128c004803509de180404386b300462d445528ba70de621e4ac9880b069242dc72c8b8c8017000c000862901d6008400381230946002401a84ef0c02021c10586b300162d4455286f30582564c6d683492a55002e36582f31c3200c2000c0030c02008c010805100021f8c014800b0af6003c2518009002a004c02940158042003c25180090006001c00087e300520d8c369801700e6))) (q (ReplayFast.packedGroup 3 0x48c010820b001e165c004929b000e008c4c5820b0d9600641798ca301b201541e188fb0fb900260028003000218a40758123000e18040118021001600240a7806926b601ac2cb80e505be1e9441d800d16362a04160806d015100369d88b1d013e2a0a004c7e30002048c004800706c6000c31480eb06d21804011800d154a009476f82c109fa01b4512811d23360292006c00102460024001862901d61804011800d23b600440008123000618a4006802323b6082c00780ea802300640fc806109fa01b459183df0165003600080030c5203ac0118a250055002600180010246082c00686f30c5203ac30080230042) (q (ReplayFast.packedGroup 2 0x4da478881ed06ca57cc06d40038002000c31480231dde00043f18123001246a44c58003041618a407586cb000e0da4010800f0b2e002c00c81b305e6047465194b700ba05cc9c8949c80170004001862901d6001401583630d96048c011800b017e3bfc00f81a68017000400186e50c5203ac3f180050056) (ReplayFast.packedGroup 0 0x1f8c002836300021b2c01080030cba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38047 : (runProg 6 (evenMask 217) (s38047,get4 s38047 0) p38047).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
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
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h20 h28 h30 h64 h68 h76 h78 h84 h90 h93 h102 h104 h107 h120 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u38 := (R u102 Z1924 102)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u110 := (R u126 (R u102 (R u78 Z2394 78) 102) 126)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s38047 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3708,Z7379,(R u1 Z3 1)⟩,⟨Z882,(R Z4782 u76 76),Z882,Z882⟩,⟨Z1823,Z5495,Z1823,Z1823⟩,⟨Z2666,(R Z6610 u104 104),Z2666,Z2666⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3877,(R Z7557 u104 104),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1113,(R Z4883 u76 76),Z1113,Z1113⟩,⟨Z2048,(R Z5620 u107 107),Z2048,Z2048⟩,⟨(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R Z6791 u68 68),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨Z436,(R (R Z4279 u90 90) u107 107),(R Z7764 u28 28),Z436⟩,⟨Z1358,Z5272,Z1358,Z1358⟩,⟨Z2262,(R Z5789 u107 107),Z2262,Z2262⟩,⟨(R u127 Z3254 127),Z6887,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4462,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1646,(R Z5376 u90 90),Z1646,Z1646⟩,⟨(R u57 Z2521 57),Z6098,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3505,(R Z7133 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3741,(R Z7444 u28 28),(R u65 Z23 65)⟩,⟨Z954,(R (R Z4804 u76 76) u107 107),Z954,Z954⟩,⟨Z1842,(R Z5524 u93 93),Z1842,Z1842⟩,⟨Z2700,(R (R Z6721 u28 28) u68 68),Z2700,Z2700⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z3994 u76 76) u93 93),(R (R Z7592 u28 28) u104 104),(R u7 Z315 7)⟩,⟨(R u7 Z1148 7),(R Z5200 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2131 u107 107),Z5648,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 Z2955 121),(R Z6814 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z506,(R Z4315 u93 93),(R Z7825 u104 104),Z506⟩,⟨Z1389,Z5296,Z1389,Z1389⟩,⟨Z2316,Z5821,Z2316,Z2316⟩,⟨Z3326,Z6906,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z742 71),Z4571,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1689 65),(R Z5398 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2576,Z6226,Z2576,Z2576⟩,⟨Z3564,Z7191,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3784,Z7483,(R u1 Z41 1)⟩,⟨(R u20 Z989 20),(R Z4826 u76 76),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u102 Z1899 102),(R (R Z5557 u93 93) u107 107),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z6745 u68 68),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4042 u76 76),(R Z7633 u28 28),(R u71 Z332 71)⟩,⟨(R u20 Z1193 20),Z5220,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z2185 u110 110),Z5683,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u57 Z3021 57),(R (R Z6839 u28 28) u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z551,Z4362,Z551,Z551⟩,⟨(R Z1472 u30 30),(R Z5323 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2401,(R Z5954 u68 68),Z2401,Z2401⟩,⟨Z3380,(R (R Z6996 u28 28) u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u78 Z788 78),Z4643,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R Z1738 u38 38),(R Z5429 u93 93),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2619,(R Z6382 u104 104),Z2619,Z2619⟩,⟨Z3611,Z7223,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3840,(R Z7517 u104 104),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1077,(R Z4861 u76 76),Z1077,Z1077⟩,⟨(R u7 Z1984 7),(R Z5589 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 Z2855 120),(R Z6767 u68 68),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨Z387,Z4235,(R Z7737 u28 28),Z387⟩,⟨(R u57 Z1244 57),Z5241,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2246,(R Z5757 u107 107),Z2246,Z2246⟩,⟨Z3106,(R (R Z6864 u68 68) u104 104),Z3106,Z3106⟩⟩,⟨⟨Z638,(R Z4402 u93 93),Z638,Z638⟩,⟨(R u127 Z1589 127),(R Z5345 u90 90),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2463,(R Z6002 u68 68),Z2463,Z2463⟩,⟨Z3430,Z7079,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z845 65),Z4703,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1779,Z5467,Z1779,Z1779⟩,⟨Z2645,(R Z6494 u28 28),Z2645,Z2645⟩,⟨Z3647,Z7274,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3715,(R Z7406 u104 104),(R u1 Z11 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4787 u76 76) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1827,Z5504,Z1827,Z1827⟩,⟨Z2674,Z6638,Z2674,Z2674⟩⟩,⟨⟨(R u78 Z287 78),(R Z3895 u76 76),Z7564,(R u78 Z287 78)⟩,⟨(R Z1126 u118 118),(R Z4889 u76 76),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z2055 u56 56),Z5627,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2941 57),(R (R Z6796 u28 28) u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z456,(R Z4286 u90 90),(R Z7777 u104 104),Z456⟩,⟨(R Z1364 u28 28),(R Z5278 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2282,(R Z5794 u107 107),Z2282,Z2282⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z6891 u28 28),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4478 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1656 u128 128),(R (R Z5382 u90 90) u107 107),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u121 Z2538 121),(R Z6130 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3515,Z7145,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3759,(R Z7450 u28 28),(R u65 Z28 65)⟩,⟨(R Z967 u84 84),(R Z4809 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1847,(R Z5528 u93 93),Z1847,Z1847⟩,⟨(R u120 Z2709 120),(R Z6731 u68 68),(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4002 u76 76),(R Z7596 u28 28),(R u71 Z319 71)⟩,⟨(R u71 Z1163 71),(R Z5204 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2149,Z5666,Z2149,Z2149⟩,⟨(R u121 Z2962 121),(R (R Z6819 u28 28) u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z515,(R Z4334 u107 107),(R Z7844 u104 104),Z515⟩,⟨Z1393,Z5303,Z1393,Z1393⟩,⟨Z2321,Z5828,Z2321,Z2321⟩,⟨Z3339,Z6939,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z749 71),(R Z4592 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1698 65),(R Z5404 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2584,Z6294,Z2584,Z2584⟩,⟨Z3570,Z7198,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3801,Z7494,(R u65 Z66 65)⟩,⟨Z1023,(R Z4832 u76 76),Z1023,Z1023⟩,⟨(R u102 Z1905 102),(R Z5562 u93 93),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u62 Z2777 62),(R Z6750 u68 68),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4191 u90 90),Z7671,(R u7 Z336 7)⟩,⟨(R Z1206 u56 56),(R (R Z5226 u93 93) u107 107),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2196,Z5689,Z2196,Z2196⟩,⟨(R u57 Z3034 57),(R (R (R Z6843 u28 28) u68 68) u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z559,(R Z4375 u93 93),Z559,Z559⟩,⟨Z1553,(R (R Z5330 u90 90) u93 93),Z1553,Z1553⟩,⟨(R Z2425 u63 63),(R Z5962 u68 68),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3386,(R Z7043 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u78 Z800 78),Z4655,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u102 Z1749 102),Z5436,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2626,(R Z6410 u28 28),Z2626,Z2626⟩,⟨Z3615,(R Z7243 u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3859,(R Z7524 u28 28),(R u20 Z158 20)⟩,⟨Z1089,(R Z4866 u76 76),Z1089,Z1089⟩,⟨(R u7 Z1992 7),Z5594,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 (R u120 Z2860 120) 127),(R Z6775 u68 68),(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4254 u90 90),(R Z7745 u28 28),(R u1 Z398 1)⟩,⟨(R u121 Z1276 121),Z5248,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2250,Z5764,Z2250,Z2250⟩,⟨(R Z3119 u128 128),(R Z6868 u68 68),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4414 u93 93),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1606,(R Z5350 u90 90),Z1606,Z1606⟩,⟨(R Z2479 u64 64),Z6029,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3445,Z7093,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4768 u76 76) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1790,(R Z5474 u107 107),Z1790,Z1790⟩,⟨Z2649,Z6522,Z2649,Z2649⟩,⟨Z3658,Z7287,Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3721,Z7416,(R u1 Z15 1)⟩,⟨(R Z915 u90 90),(R (R Z4792 u76 76) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1831,(R Z5513 u93 93),Z1831,Z1831⟩,⟨(R u20 Z2681 20),Z6694,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),Z3927,Z7581,(R u102 (R u78 Z291 78) 102)⟩,⟨(R u7 Z1132 7),(R Z4896 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2089 57),Z5633,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2945 57),(R Z6802 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u78 Z473 78),(R Z4294 u90 90),Z7800,(R u78 Z473 78)⟩,⟨Z1372,Z5285,Z1372,Z1372⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z5800 u107 107),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z6895,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u7 Z720 7),Z4492,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1663 1),(R (R Z5386 u90 90) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2547 121),Z6190,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3525,Z7154,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3764,(R Z7463 u104 104),(R u65 Z32 65)⟩,⟨(R u20 Z973 20),(R (R Z4816 u76 76) u93 93),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z5544 u93 93),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨Z2740,(R Z6737 u68 68),Z2740,Z2740⟩⟩,⟨⟨(R u71 Z324 71),(R Z4022 u76 76),Z7614,(R u71 Z324 71)⟩,⟨(R u71 Z1171 71),Z5210,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2159,(R Z5673 u107 107),Z2159,Z2159⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6829 u28 28) u68 68),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z540 u76 76),Z4343,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5314 u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2339,Z5841,Z2339,Z2339⟩,⟨Z3353,Z6957,Z3353,Z3353⟩⟩,⟨⟨Z775,(R Z4599 u107 107),Z775,Z775⟩,⟨(R u65 Z1704 65),(R Z5413 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2596,(R Z6330 u104 104),Z2596,Z2596⟩,⟨Z3589,Z7203,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3818,Z7499,(R u65 Z70 65)⟩,⟨Z1049,(R Z4841 u76 76),Z1049,Z1049⟩,⟨(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R Z5568 u93 93),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118)⟩,⟨Z2837,(R Z6756 u68 68),Z2837,Z2837⟩⟩,⟨⟨(R u7 Z340 7),Z4206,Z7705,(R u7 Z340 7)⟩,⟨Z1222,(R Z5230 u93 93),Z1222,Z1222⟩,⟨Z2209,Z5696,Z2209,Z2209⟩,⟨(R u127 (R u121 Z3055 121) 127),(R (R Z6847 u28 28) u68 68),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z599,(R (R Z4386 u93 93) u107 107),Z599,Z599⟩,⟨Z1558,(R (R Z5334 u90 90) u93 93),Z1558,Z1558⟩,⟨(R u127 Z2441 127),(R Z5975 u68 68),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3413,Z7050,Z3413,Z3413⟩⟩,⟨⟨(R u1 Z814 1),Z4668,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1754,Z5446,Z1754,Z1754⟩,⟨Z2634,Z6434,Z2634,Z2634⟩,⟨Z3620,(R Z7250 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z194,Z3863,(R Z7529 u28 28),Z194⟩,⟨(R Z1101 u30 30),(R (R Z4871 u76 76) u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1997 7),Z5610,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u127 Z2866 127),(R Z6782 u68 68),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4262 u90 90),(R Z7750 u28 28),(R u65 Z418 65)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5252,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2254,Z5770,Z2254,Z2254⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z6876 u68 68) u104 104),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u78 Z689 78),Z4430,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5356 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6054,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3469,(R Z7108 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z864,(R Z4772 u76 76),Z864,Z864⟩,⟨(R Z1815 u107 107),Z5481,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2658,(R (R Z6550 u28 28) u104 104),Z2658,Z2658⟩,⟨Z3666,Z7332,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3735,Z7421,(R u65 Z19 65)⟩,⟨(R u20 Z922 20),(R (R Z4797 u76 76) u90 90),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1835,(R Z5517 u93 93),Z1835,Z1835⟩,⟨Z2694,(R Z6717 u68 68),Z2694,Z2694⟩⟩,⟨⟨(R u7 Z306 7),(R Z3983 u76 76),(R Z7588 u28 28),(R u7 Z306 7)⟩,⟨(R u7 Z1141 7),(R Z5195 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2117 121),Z5639,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2949 121),(R Z6807 u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z497,(R Z4306 u90 90),(R Z7810 u104 104),Z497⟩,⟨Z1378,Z5290,Z1378,Z1378⟩,⟨Z2295,(R Z5812 u107 107),Z2295,Z2295⟩,⟨Z3320,Z6899,Z3320,Z3320⟩⟩,⟨⟨(R u71 Z733 71),(R Z4554 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1672 1),(R Z5392 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2556,Z6206,Z2556,Z2556⟩,⟨Z3531,(R Z7163 u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3778,Z7471,(R u1 Z37 1)⟩,⟨(R u20 Z980 20),(R (R Z4820 u76 76) u93 93),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1871,(R Z5549 u93 93),Z1871,Z1871⟩,⟨Z2757,(R Z6741 u68 68),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z328 71),(R Z4030 u76 76),(R Z7625 u104 104),(R u71 Z328 71)⟩,⟨Z1182,Z5215,Z1182,Z1182⟩,⟨Z2166,(R Z5678 u107 107),Z2166,Z2166⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6835 u68 68),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z545 u107 107),Z4350,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1461,(R Z5319 u90 90),Z1461,Z1461⟩,⟨(R (R Z2346 u110 110) u125 125),Z5855,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3373,Z6978,Z3373,Z3373⟩⟩,⟨⟨(R Z780 u14 14),(R Z4616 u107 107),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1726,(R Z5423 u93 93),Z1726,Z1726⟩,⟨(R Z2611 u118 118),(R Z6362 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3595,Z7216,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3830,Z7508,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1073 u93 93),(R Z4845 u76 76),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),(R Z5575 u93 93),(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨(R Z2851 u63 63),(R Z6761 u68 68),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z344 7),Z4226,Z7716,(R u7 Z344 7)⟩,⟨(R Z1229 u84 84),Z5237,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2242,(R Z5753 u107 107),Z2242,Z2242⟩,⟨(R Z3092 u64 64),(R (R Z6858 u68 68) u104 104),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z625,(R Z4394 u93 93),Z625,Z625⟩,⟨(R Z1578 u63 63),(R Z5340 u90 90),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2456,(R (R Z5990 u28 28) u68 68),Z2456,Z2456⟩,⟨Z3424,(R Z7072 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u1 Z825 1),Z4687,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1762,Z5452,Z1762,Z1762⟩,⟨Z2639,(R Z6454 u28 28),Z2639,Z2639⟩,⟨Z3641,Z7265,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3873,(R Z7547 u104 104),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,(R Z4877 u76 76),Z1105,Z1105⟩,⟨(R u71 Z2021 71),Z5615,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R Z6787 u68 68),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4267 u90 90),(R Z7758 u28 28),(R u65 Z427 65)⟩,⟨Z1341,(R Z5268 u107 107),Z1341,Z1341⟩,⟨Z2258,Z5777,Z2258,Z2258⟩,⟨(R u62 Z3191 62),(R Z6881 u68 68),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4450,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1638,(R Z5361 u90 90),Z1638,Z1638⟩,⟨Z2507,Z6078,Z2507,Z2507⟩,⟨Z3475,(R Z7129 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u20 Z875 20),(R Z4777 u76 76),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1819,Z5488,Z1819,Z1819⟩,⟨Z2662,(R Z6562 u28 28),Z2662,Z2662⟩,⟨Z3691,Z7340,Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3710,Z7398,(R u1 Z4 1)⟩,⟨Z883,(R (R Z4784 u76 76) u90 90),Z883,Z883⟩,⟨Z1824,Z5497,Z1824,Z1824⟩,⟨Z2668,Z6614,Z2668,Z2668⟩⟩,⟨⟨Z247,Z3878,(R Z7558 u104 104),Z247⟩,⟨Z1114,(R Z4884 u76 76),Z1114,Z1114⟩,⟨(R Z2052 u38 38),(R Z5623 u107 107),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u57 Z2938 57),(R Z6793 u68 68),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z440,(R Z4282 u90 90),(R Z7765 u28 28),Z440⟩,⟨Z1359,Z5273,Z1359,Z1359⟩,⟨Z2264,(R Z5790 u107 107),Z2264,Z2264⟩,⟨(R u127 Z3255 127),Z6888,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z705,Z4463,Z705,Z705⟩,⟨Z1649,(R Z5377 u90 90),Z1649,Z1649⟩,⟨(R u57 Z2522 57),Z6102,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3509,(R Z7134 u28 28),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3754,(R Z7446 u28 28),(R u65 Z25 65)⟩,⟨Z958,(R Z4805 u76 76),Z958,Z958⟩,⟨Z1843,(R Z5525 u93 93),Z1843,Z1843⟩,⟨(R u120 Z2703 120),(R Z6724 u68 68),(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z3995 u76 76) u93 93),(R Z7593 u28 28),(R u7 Z316 7)⟩,⟨(R u7 Z1149 7),(R Z5201 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2136,(R Z5663 u107 107),Z2136,Z2136⟩,⟨(R u121 Z2956 121),(R Z6815 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z509,Z4318,Z7827,Z509⟩,⟨Z1390,Z5298,Z1390,Z1390⟩,⟨Z2318,Z5823,Z2318,Z2318⟩,⟨Z3328,Z6920,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z745 71),Z4582,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1692 65),(R Z5399 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2579,Z6238,Z2579,Z2579⟩,⟨Z3566,(R Z7192 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3786,Z7489,(R u1 Z42 1)⟩,⟨(R (R u20 Z992 20) u28 28),(R Z4828 u76 76),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u102 Z1900 102),(R Z5559 u93 93),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z6746 u68 68),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4043 u76 76),Z7639,(R u71 Z333 71)⟩,⟨(R u20 Z1194 20),(R Z5222 u93 93),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R Z2187 u110 110),Z5685,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u57 Z3022 57),(R (R Z6840 u28 28) u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z553,(R Z4370 u93 93),Z553,Z553⟩,⟨(R u126 Z1541 126),(R Z5325 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2402,(R Z5957 u68 68),Z2402,Z2402⟩,⟨Z3382,Z7018,Z3382,Z3382⟩⟩,⟨⟨Z794,Z4644,Z794,Z794⟩,⟨(R u102 Z1743 102),Z5431,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2620,Z6386,Z2620,Z2620⟩,⟨Z3612,Z7225,Z3612,Z3612⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3841,Z7518,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1079,(R Z4862 u76 76),Z1079,Z1079⟩,⟨(R u7 Z1986 7),Z5590,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u127 (R u120 Z2856 120) 127),(R Z6768 u68 68),(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩⟩,⟨⟨(R u1 Z389 1),Z4247,(R Z7740 u28 28),(R u1 Z389 1)⟩,⟨(R u57 Z1245 57),Z5242,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2247,(R Z5759 u107 107),Z2247,Z2247⟩,⟨Z3107,(R Z6865 u68 68),Z3107,Z3107⟩⟩,⟨⟨(R Z651 u93 93),(R Z4403 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u127 Z1597 127),(R Z5346 u90 90),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2472,(R (R Z6010 u68 68) u104 104),Z2472,Z2472⟩,⟨Z3439,Z7080,Z3439,Z3439⟩⟩,⟨⟨(R u65 Z847 65),Z4704,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1782,Z5469,Z1782,Z1782⟩,⟨Z2646,Z6506,Z2646,Z2646⟩,⟨Z3649,Z7276,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3716,Z7407,(R u1 Z12 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4789 u76 76) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1828,(R Z5509 u93 93),Z1828,Z1828⟩,⟨(R u20 Z2675 20),Z6646,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),Z3907,Z7566,(R u102 (R u78 Z288 78) 102)⟩,⟨(R Z1127 u118 118),(R Z4890 u76 76),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R Z2056 u38 38) u56 56),Z5628,(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨(R u57 Z2942 57),(R Z6799 u68 68),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z460,(R Z4288 u90 90),Z7780,Z460⟩,⟨(R Z1365 u28 28),(R Z5279 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2285,(R Z5796 u107 107),Z2285,Z2285⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z6892,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4480 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1657 u128 128),(R (R Z5383 u90 90) u107 107),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u121 Z2541 121),(R Z6150 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3519,(R Z7147 u104 104),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3760,(R Z7451 u28 28),(R u65 Z29 65)⟩,⟨(R Z968 u84 84),(R Z4811 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1852,(R Z5530 u93 93),Z1852,Z1852⟩,⟨(R Z2716 u84 84),(R Z6733 u68 68),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4010 u76 76),Z7605,(R u71 Z320 71)⟩,⟨(R u71 Z1165 71),(R Z5206 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2151,Z5667,Z2151,Z2151⟩,⟨(R u121 Z2963 121),(R Z6822 u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z518,(R Z4335 u107 107),Z518,Z518⟩,⟨Z1427,Z5305,Z1427,Z1427⟩,⟨Z2332,Z5833,Z2332,Z2332⟩,⟨Z3341,(R Z6949 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z751 71),(R Z4594 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1700 65),(R Z5406 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2585,(R Z6310 u28 28),Z2585,Z2585⟩,⟨Z3572,Z7199,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3803,(R Z7496 u104 104),(R u65 Z67 65)⟩,⟨Z1032,(R Z4836 u76 76),Z1032,Z1032⟩,⟨Z1911,(R Z5564 u93 93),Z1911,Z1911⟩,⟨(R u62 Z2781 62),(R Z6751 u68 68),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4199 u93 93),(R (R Z7692 u28 28) u104 104),(R u7 Z337 7)⟩,⟨Z1210,(R Z5227 u93 93),Z1210,Z1210⟩,⟨Z2198,Z5691,Z2198,Z2198⟩,⟨(R u127 (R u121 Z3045 121) 127),(R (R Z6844 u28 28) u68 68),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z561,(R Z4376 u93 93),Z561,Z561⟩,⟨Z1554,(R (R (R Z5331 u90 90) u93 93) u107 107),Z1554,Z1554⟩,⟨(R u127 Z2430 127),(R Z5966 u68 68),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3388,Z7046,Z3388,Z3388⟩⟩,⟨⟨Z804,Z4658,Z804,Z804⟩,⟨(R u102 Z1750 102),Z5437,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2629,(R Z6411 u28 28),Z2629,Z2629⟩,⟨Z3616,Z7244,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3860,(R (R Z7526 u28 28) u104 104),(R u20 Z160 20)⟩,⟨Z1095,(R (R Z4868 u76 76) u107 107),Z1095,Z1095⟩,⟨(R u7 Z1993 7),Z5596,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u127 Z2862 127),(R Z6776 u68 68),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4255 u90 90),(R Z7746 u28 28),(R u1 Z401 1)⟩,⟨(R u121 Z1277 121),(R Z5249 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2251,Z5766,Z2251,Z2251⟩,⟨(R Z3120 u128 128),(R Z6872 u68 68),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4415 u93 93),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1614,(R Z5353 u90 90),Z1614,Z1614⟩,⟨(R Z2480 u64 64),Z6030,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3446,(R Z7097 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z854 65),(R Z4769 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1791,(R Z5475 u107 107),Z1791,Z1791⟩,⟨Z2651,(R Z6534 u28 28),Z2651,Z2651⟩,⟨Z3661,Z7295,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3722,(R Z7418 u104 104),(R u1 Z16 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4793 u76 76) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1832,(R Z5514 u93 93),Z1832,Z1832⟩,⟨(R u20 Z2682 20),(R Z6713 u68 68),(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),(R Z3939 u107 107),(R Z7583 u104 104),(R u102 (R u78 Z293 78) 102)⟩,⟨(R u7 Z1135 7),(R Z4899 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2095 57),Z5634,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2946 57),(R Z6803 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u78 Z484 78),(R Z4295 u90 90),Z7801,(R u78 Z484 78)⟩,⟨Z1373,Z5286,Z1373,Z1373⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z5802 u107 107),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3317,(R Z6896 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z722 7),Z4494,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1666 1),(R (R Z5388 u90 90) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2548 121),(R Z6194 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3527,Z7155,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3773,Z7465,(R u65 Z33 65)⟩,⟨(R u20 Z974 20),(R (R (R Z4817 u76 76) u93 93) u107 107),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R (R Z1867 u68 68) u104 104),(R Z5545 u93 93),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2741,(R (R Z6738 u28 28) u68 68),Z2741,Z2741⟩⟩,⟨⟨(R u71 Z325 71),(R Z4024 u76 76),Z7616,(R u71 Z325 71)⟩,⟨(R u71 Z1172 71),Z5212,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2160,(R Z5674 u107 107),Z2160,Z2160⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6832 u68 68),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4345,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5315 u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2342 u110 110) u125 125),Z5843,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3355,(R Z6961 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z777,(R Z4602 u107 107),Z777,Z777⟩,⟨Z1706,(R Z5418 u93 93),Z1706,Z1706⟩,⟨Z2602,Z6350,Z2602,Z2602⟩,⟨Z3591,Z7204,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3823,Z7501,(R u65 Z71 65)⟩,⟨Z1056,(R Z4842 u76 76),Z1056,Z1056⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),(R Z5570 u93 93),(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨(R Z2848 u56 56),(R Z6757 u68 68),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z341 7),Z4215,(R Z7707 u104 104),(R u7 Z341 7)⟩,⟨(R u120 Z1223 120),(R Z5231 u93 93),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2210,Z5698,Z2210,Z2210⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z6849 u68 68),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R Z620 u14 14),(R (R Z4387 u93 93) u107 107),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1564,(R (R Z5335 u90 90) u93 93),Z1564,Z1564⟩,⟨(R u127 Z2443 127),(R Z5978 u68 68),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3415,Z7051,Z3415,Z3415⟩⟩,⟨⟨(R u1 Z817 1),Z4674,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u102 Z1755 102),Z5448,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2635,Z6435,Z2635,Z2635⟩,⟨Z3632,(R (R Z7252 u28 28) u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3864,(R Z7530 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1102 u30 30),(R (R Z4872 u76 76) u107 107),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2016 71),Z5611,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u127 Z2868 127),(R (R Z6783 u28 28) u68 68),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4263 u90 90),(R Z7751 u28 28),(R u65 Z421 65)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5253,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2255,Z5772,Z2255,Z2255⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6878 u68 68),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4434 u107 107),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1633,(R Z5357 u90 90),Z1633,Z1633⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),(R Z6062 u28 28),(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨Z3470,(R Z7118 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u20 Z866 20),(R Z4774 u76 76),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R Z1816 u107 107),Z5482,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2659,(R Z6554 u28 28),Z2659,Z2659⟩,⟨Z3670,(R Z7333 u28 28),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3737,(R Z7434 u28 28),(R u65 Z20 65)⟩,⟨(R u20 Z924 20),(R (R Z4799 u76 76) u93 93),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1836,(R Z5519 u93 93),Z1836,Z1836⟩,⟨Z2695,(R Z6718 u68 68),Z2695,Z2695⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z3986 u76 76) u90 90),(R Z7589 u28 28),(R u7 Z308 7)⟩,⟨(R u7 Z1143 7),(R Z5196 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2119 121),Z5641,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2951 121),(R (R Z6808 u28 28) u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z499,(R Z4307 u90 90),Z7813,Z499⟩,⟨Z1379,Z5292,Z1379,Z1379⟩,⟨Z2304,Z5817,Z2304,Z2304⟩,⟨Z3323,Z6900,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z736 71),Z4562,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1674 1),(R Z5393 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2560,(R Z6214 u104 104),Z2560,Z2560⟩,⟨Z3534,(R Z7165 u104 104),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3780,Z7472,(R u1 Z38 1)⟩,⟨(R u20 Z982 20),(R (R Z4821 u76 76) u93 93),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z1893 u38 38),(R (R Z5551 u93 93) u107 107),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2758,(R Z6742 u68 68),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z329 71),(R Z4034 u76 76),Z7627,(R u71 Z329 71)⟩,⟨(R u20 Z1183 20),Z5216,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2171,Z5680,Z2171,Z2171⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6836 u68 68),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z547,Z4351,Z547,Z547⟩,⟨(R Z1469 u30 30),(R Z5320 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u62 Z2351 62),Z5858,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3375,(R Z6982 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R Z782 u14 14),Z4628,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1727,(R Z5424 u93 93),Z1727,Z1727⟩,⟨(R Z2612 u118 118),Z6366,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3596,(R Z7217 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3833,(R Z7512 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1074 u93 93),(R Z4847 u76 76),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R Z5579 u93 93),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118)⟩,⟨(R u120 Z2852 120),(R Z6762 u68 68),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u71 Z362 71),Z4229,(R Z7723 u104 104),(R u71 Z362 71)⟩,⟨Z1235,(R Z5238 u107 107),Z1235,Z1235⟩,⟨Z2243,(R Z5754 u107 107),Z2243,Z2243⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6859 u68 68),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u78 Z626 78),(R Z4395 u93 93),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R Z1579 u63 63),(R Z5342 u90 90),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2458,(R (R Z5991 u28 28) u68 68),Z2458,Z2458⟩,⟨Z3425,Z7075,Z3425,Z3425⟩⟩,⟨⟨(R u1 Z827 1),Z4688,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1767,(R Z5464 u107 107),Z1767,Z1767⟩,⟨Z2640,Z6466,Z2640,Z2640⟩,⟨Z3642,(R Z7267 u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3874,Z7548,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1107,(R Z4878 u76 76),Z1107,Z1107⟩,⟨(R u71 Z2022 71),(R Z5617 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R Z6788 u68 68) u104 104),(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4274 u90 90),(R (R Z7759 u28 28) u104 104),(R u65 Z428 65)⟩,⟨Z1352,Z5269,Z1352,Z1352⟩,⟨Z2259,Z5779,Z2259,Z2259⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6884,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4451,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1640,(R (R Z5373 u90 90) u107 107),Z1640,Z1640⟩,⟨(R u57 Z2509 57),(R Z6082 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3500,(R Z7130 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u20 Z877 20),(R Z4778 u76 76),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1820,Z5490,Z1820,Z1820⟩,⟨Z2663,(R Z6566 u28 28),Z2663,Z2663⟩,⟨Z3694,(R Z7355 u28 28),Z3694,Z3694⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3712,(R Z7401 u28 28),(R u1 Z5 1)⟩,⟨Z897,(R (R (R Z4785 u76 76) u90 90) u93 93),Z897,Z897⟩,⟨Z1825,Z5499,Z1825,Z1825⟩,⟨Z2669,Z6626,Z2669,Z2669⟩⟩,⟨⟨(R Z268 u14 14),Z3879,(R Z7559 u104 104),(R Z268 u14 14)⟩,⟨Z1116,(R Z4885 u76 76),Z1116,Z1116⟩,⟨(R (R Z2053 u38 38) u56 56),Z5625,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u57 Z2939 57),(R Z6794 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z450,(R Z4283 u90 90),(R Z7768 u28 28),Z450⟩,⟨Z1361,Z5275,Z1361,Z1361⟩,⟨Z2279,(R Z5791 u107 107),Z2279,Z2279⟩,⟨(R u127 Z3256 127),Z6889,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u7 Z707 7),Z4464,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1654 u128 128),(R Z5378 u90 90),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2530,Z6110,Z2530,Z2530⟩,⟨Z3510,(R Z7135 u28 28),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3756,(R (R Z7448 u28 28) u104 104),(R u65 Z26 65)⟩,⟨(R Z964 u84 84),(R Z4806 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1844,(R Z5526 u93 93),Z1844,Z1844⟩,⟨(R u120 Z2704 120),(R Z6727 u68 68),(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z3996 u76 76) u93 93),(R Z7594 u28 28),(R u7 Z317 7)⟩,⟨(R u71 Z1158 71),(R Z5202 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2140,Z5664,Z2140,Z2140⟩,⟨(R u121 Z2957 121),(R Z6816 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z512,Z4322,Z7828,Z512⟩,⟨Z1391,Z5299,Z1391,Z1391⟩,⟨Z2319,Z5824,Z2319,Z2319⟩,⟨Z3333,Z6926,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z746 71),Z4583,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1694 65),(R Z5401 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2581,(R Z6254 u28 28),Z2581,Z2581⟩,⟨Z3568,Z7195,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3787,Z7490,(R u1 Z43 1)⟩,⟨(R (R u20 Z994 20) u28 28),(R (R Z4829 u76 76) u107 107),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R u102 Z1902 102),(R Z5560 u93 93),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z6747 u68 68),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z334,(R Z4044 u76 76),(R Z7648 u28 28),Z334⟩,⟨Z1196,(R Z5223 u93 93),Z1196,Z1196⟩,⟨(R Z2188 u110 110),Z5687,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u57 Z3032 57),(R (R Z6841 u28 28) u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z555,(R Z4371 u93 93),Z555,Z555⟩,⟨(R u126 (R u78 Z1542 78) 126),(R (R Z5327 u90 90) u93 93),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2403,(R Z5958 u68 68),Z2403,Z2403⟩,⟨Z3384,Z7039,Z3384,Z3384⟩⟩,⟨⟨(R u78 Z798 78),Z4650,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u102 Z1744 102),Z5433,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2623,Z6390,Z2623,Z2623⟩,⟨Z3613,Z7227,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3854,Z7520,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1082,(R Z4863 u76 76),Z1082,Z1082⟩,⟨(R u7 Z1987 7),Z5592,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 Z2858 120),(R (R Z6769 u28 28) u68 68),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u1 Z392 1),Z4248,(R Z7741 u28 28),(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),Z5243,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2248,Z5762,Z2248,Z2248⟩,⟨Z3117,(R Z6866 u68 68),Z3117,Z3117⟩⟩,⟨⟨(R u78 Z679 78),(R Z4406 u93 93),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u127 Z1598 127),(R Z5347 u90 90),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R Z2475 u64 64),(R Z6014 u68 68),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3441,(R Z7085 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z849 65),Z4715,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1787,Z5471,Z1787,Z1787⟩,⟨Z2647,(R Z6514 u104 104),Z2647,Z2647⟩,⟨Z3651,(R Z7283 u104 104),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3718,Z7409,(R u1 Z13 1)⟩,⟨(R Z913 u84 84),(R (R (R Z4790 u76 76) u90 90) u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1829,(R Z5511 u93 93),Z1829,Z1829⟩,⟨(R u20 Z2676 20),Z6650,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u102 Z289 102),(R Z3911 u90 90),(R Z7568 u28 28),(R u102 Z289 102)⟩,⟨(R Z1128 u118 118),(R Z4892 u76 76),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2083,Z5630,Z2083,Z2083⟩,⟨(R u57 Z2943 57),(R Z6800 u68 68),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4290 u90 90),(R Z7798 u104 104),(R Z461 u14 14)⟩,⟨Z1368,(R Z5280 u107 107),Z1368,Z1368⟩,⟨(R Z2289 u107 107),(R Z5797 u107 107),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z6893,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z716 7),Z4486,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1658 u128 128),(R (R Z5384 u90 90) u107 107),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u121 Z2542 121),Z6178,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3522,Z7152,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3762,(R Z7452 u28 28),(R u65 Z30 65)⟩,⟨Z969,(R (R Z4813 u76 76) u93 93),Z969,Z969⟩,⟨Z1858,(R (R Z5542 u93 93) u107 107),Z1858,Z1858⟩,⟨Z2719,(R Z6734 u68 68),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4014 u76 76) u107 107),(R Z7607 u104 104),(R u71 Z321 71)⟩,⟨(R u71 Z1167 71),(R Z5208 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2154,Z5670,Z2154,Z2154⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6825 u68 68),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z519,Z4338,Z519,Z519⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5308,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2334,Z5838,Z2334,Z2334⟩,⟨Z3351,Z6952,Z3351,Z3351⟩⟩,⟨⟨Z758,(R Z4595 u107 107),Z758,Z758⟩,⟨(R u65 Z1701 65),(R Z5408 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2586,Z6318,Z2586,Z2586⟩,⟨Z3574,Z7200,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3805,Z7497,(R u65 Z68 65)⟩,⟨Z1044,(R Z4839 u76 76),Z1044,Z1044⟩,⟨Z1923,(R Z5566 u93 93),Z1923,Z1923⟩,⟨(R u62 Z2790 62),(R Z6753 u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z338 7),Z4202,(R Z7693 u28 28),(R u7 Z338 7)⟩,⟨(R u120 Z1212 120),(R Z5228 u93 93),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2204,Z5693,Z2204,Z2204⟩,⟨(R u121 Z3046 121),(R (R Z6845 u28 28) u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z564,(R Z4382 u93 93),Z564,Z564⟩,⟨Z1555,(R (R Z5332 u90 90) u93 93),Z1555,Z1555⟩,⟨(R u127 Z2435 127),(R Z5970 u68 68),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3390,(R Z7048 u104 104),Z3390,Z3390⟩⟩,⟨⟨(R Z809 u76 76),Z4666,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u102 Z1751 102),Z5439,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2632,Z6418,Z2632,Z2632⟩,⟨Z3618,(R Z7248 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3861,(R Z7527 u28 28),(R u20 Z161 20)⟩,⟨(R Z1098 u30 30),(R (R Z4869 u76 76) u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1995 7),(R Z5608 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2863,(R Z6779 u68 68),Z2863,Z2863⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4258 u90 90) u93 93),(R Z7748 u28 28),(R u1 Z402 1)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5250,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2252,Z5768,Z2252,Z2252⟩,⟨(R Z3123 u128 128),(R (R Z6874 u68 68) u104 104),(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4416 u93 93),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5354 u90 90) u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2487,Z6042,Z2487,Z2487⟩,⟨Z3447,Z7100,Z3447,Z3447⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4770 u76 76) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1813 u107 107),(R Z5477 u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2655,(R Z6538 u28 28),Z2655,Z2655⟩,⟨Z3663,Z7320,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3729,Z7419,(R u1 Z17 1)⟩,⟨Z917,(R (R Z4794 u76 76) u90 90),Z917,Z917⟩,⟨Z1833,(R Z5515 u93 93),Z1833,Z1833⟩,⟨(R u20 Z2686 20),(R Z6715 u68 68),(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u7 Z302 7),Z3955,Z7584,(R u7 Z302 7)⟩,⟨(R u7 Z1137 7),(R Z5193 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2099 57),Z5636,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2947 57),(R Z6804 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4298 u90 90),(R Z7808 u104 104),(R (R Z490 u76 76) u90 90)⟩,⟨Z1375,Z5287,Z1375,Z1375⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z5805 u107 107),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3318,Z6897,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z723 7),Z4506,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1668 1),(R Z5390 u90 90),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2550 121),Z6198,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3528,Z7156,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3775,(R Z7469 u104 104),(R u65 Z34 65)⟩,⟨(R u20 Z976 20),(R (R Z4818 u76 76) u93 93),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R (R Z1869 u68 68) u104 104),(R Z5546 u93 93),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨Z2744,(R Z6739 u68 68),Z2744,Z2744⟩⟩,⟨⟨(R u71 Z326 71),(R Z4026 u76 76),(R Z7623 u104 104),(R u71 Z326 71)⟩,⟨(R u71 Z1174 71),(R Z5213 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2161,(R Z5675 u107 107),Z2161,Z2161⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6833 u68 68),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4346,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5317 u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2344 u110 110) u125 125),Z5845,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3359,(R Z6972 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z778,(R Z4603 u107 107),Z778,Z778⟩,⟨Z1712,(R Z5419 u93 93),Z1712,Z1712⟩,⟨(R Z2607 u118 118),Z6354,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3593,Z7211,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3824,(R Z7502 u28 28),(R Z87 u68 68)⟩,⟨(R Z1070 u93 93),(R Z4843 u76 76),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),(R Z5572 u93 93),(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R (R Z2849 u56 56) u63 63),(R (R Z6759 u68 68) u104 104),(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4219 u107 107),(R Z7713 u104 104),(R u7 Z342 7)⟩,⟨(R u120 Z1224 120),(R Z5233 u93 93),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2212,Z5700,Z2212,Z2212⟩,⟨(R u121 Z3059 121),(R Z6852 u68 68),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z621 u14 14),(R Z4391 u93 93),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1574,(R (R Z5336 u90 90) u93 93),Z1574,Z1574⟩,⟨(R Z2449 u107 107),(R Z5982 u68 68),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3417,(R Z7058 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u1 Z821 1),Z4675,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u102 Z1756 102),Z5449,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2637,Z6438,Z2637,Z2637⟩,⟨Z3633,(R Z7253 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3866,Z7532,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1103,(R (R Z4874 u76 76) u107 107),Z1103,Z1103⟩,⟨(R u71 Z2018 71),Z5612,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u127 Z2869 127),(R Z6785 u68 68),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4264 u90 90),(R Z7752 u28 28),(R u65 Z422 65)⟩,⟨(R Z1312 u28 28),Z5254,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2256,Z5774,Z2256,Z2256⟩,⟨(R u62 Z3181 62),(R Z6879 u68 68),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u78 Z692 78),Z4446,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1634,(R Z5358 u90 90),Z1634,Z1634⟩,⟨(R (R Z2505 u104 104) u128 128),Z6070,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3471,Z7121,Z3471,Z3471⟩⟩,⟨⟨Z869,(R (R Z4775 u76 76) u107 107),Z869,Z869⟩,⟨(R Z1817 u107 107),Z5484,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2660,(R Z6558 u28 28),Z2660,Z2660⟩,⟨Z3689,Z7337,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3738,Z7437,(R u65 Z21 65)⟩,⟨(R u20 Z926 20),(R Z4801 u76 76),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1837,(R Z5522 u93 93),Z1837,Z1837⟩,⟨(R u120 Z2697 120),(R Z6719 u68 68),(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z3988 u76 76) u90 90),(R Z7590 u28 28),(R u7 Z310 7)⟩,⟨(R u7 Z1145 7),(R Z5198 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2126 121),Z5643,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2952 121),(R Z6811 u68 68),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z500,(R Z4308 u90 90),(R Z7823 u104 104),Z500⟩,⟨Z1385,Z5293,Z1385,Z1385⟩,⟨Z2310,Z5818,Z2310,Z2310⟩,⟨Z3324,Z6903,Z3324,Z3324⟩⟩,⟨⟨(R u71 Z739 71),Z4564,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1675 1),(R Z5395 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2567,Z6218,Z2567,Z2567⟩,⟨Z3550,(R Z7166 u104 104),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3782,(R Z7479 u104 104),(R u1 Z39 1)⟩,⟨(R u20 Z983 20),(R (R Z4822 u76 76) u93 93),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R Z1894 u38 38),(R (R Z5552 u93 93) u107 107),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2761,(R (R Z6743 u68 68) u104 104),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z330 71),(R Z4035 u76 76),Z7628,(R u71 Z330 71)⟩,⟨Z1184,Z5217,Z1184,Z1184⟩,⟨Z2177,Z5681,Z2177,Z2177⟩,⟨Z3018,(R Z6837 u68 68),Z3018,Z3018⟩⟩,⟨⟨Z548,Z4354,Z548,Z548⟩,⟨(R Z1470 u30 30),(R Z5321 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u62 Z2354 62),Z5864,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3376,Z6988,Z3376,Z3376⟩⟩,⟨⟨Z783,Z4631,Z783,Z783⟩,⟨(R Z1734 u38 38),(R Z5425 u93 93),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2613,Z6370,Z2613,Z2613⟩,⟨Z3608,Z7220,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3835,Z7515,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1075 u93 93),(R (R Z4859 u76 76) u107 107),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z1977,(R Z5582 u93 93),Z1977,Z1977⟩,⟨(R u127 (R u120 Z2853 120) 127),(R Z6765 u68 68),(R u127 (R u120 Z2853 120) 127),(R u127 (R u120 Z2853 120) 127)⟩⟩,⟨⟨(R u71 Z363 71),Z4230,(R Z7734 u28 28),(R u71 Z363 71)⟩,⟨(R u57 Z1239 57),Z5239,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2244,(R Z5755 u107 107),Z2244,Z2244⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6860 u68 68),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u78 Z629 78),(R Z4396 u93 93),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u127 Z1586 127),(R (R Z5343 u90 90) u107 107),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2459,(R Z5994 u68 68),Z2459,Z2459⟩,⟨Z3427,(R Z7077 u104 104),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z840 65),Z4695,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1770,Z5465,Z1770,Z1770⟩,⟨Z2642,(R Z6474 u104 104),Z2642,Z2642⟩,⟨Z3644,Z7270,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3875,Z7550,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1108,(R Z4879 u76 76),Z1108,Z1108⟩,⟨(R u71 Z2023 71),(R Z5618 u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R Z6789 u68 68),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4275 u90 90),(R (R Z7761 u28 28) u104 104),(R u65 Z430 65)⟩,⟨Z1353,Z5270,Z1353,Z1353⟩,⟨Z2260,Z5781,Z2260,Z2260⟩,⟨(R u126 Z3206 126),Z6885,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4452,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1643,(R Z5374 u90 90),Z1643,Z1643⟩,⟨(R u57 Z2512 57),Z6090,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3501,(R Z7131 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u20 Z879 20),(R Z4779 u76 76),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1821,Z5492,Z1821,Z1821⟩,⟨Z2664,Z6594,Z2664,Z2664⟩,⟨Z3696,(R (R Z7357 u28 28) u104 104),Z3696,Z3696⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3713,Z7404,(R u1 Z7 1)⟩,⟨Z909,(R (R Z4786 u76 76) u90 90),Z909,Z909⟩,⟨Z1826,Z5501,Z1826,Z1826⟩,⟨(R u20 Z2670 20),(R Z6634 u104 104),(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z3881,Z7562,(R (R Z269 u14 14) u38 38)⟩,⟨(R Z1124 u118 118),(R Z4887 u76 76),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R Z2054 u38 38) u56 56),Z5626,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u57 Z2940 57),(R Z6795 u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z454,(R Z4284 u90 90),Z7769,Z454⟩,⟨(R Z1363 u28 28),(R Z5277 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2280,(R Z5792 u107 107),Z2280,Z2280⟩,⟨(R u127 Z3257 127),Z6890,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u7 Z710 7),Z4474,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1655 u128 128),(R Z5380 u90 90),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u121 Z2535 121),Z6114,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3512,(R Z7136 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3757,(R Z7449 u28 28),(R u65 Z27 65)⟩,⟨(R Z966 u84 84),(R Z4807 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1846,(R Z5527 u93 93),Z1846,Z1846⟩,⟨Z2706,(R Z6729 u68 68),Z2706,Z2706⟩⟩,⟨⟨(R u71 Z318 71),(R Z3998 u76 76),(R Z7595 u28 28),(R u71 Z318 71)⟩,⟨(R u71 Z1161 71),(R Z5203 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2147,Z5665,Z2147,Z2147⟩,⟨(R u121 Z2961 121),(R Z6818 u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z514,Z4330,(R Z7843 u104 104),Z514⟩,⟨Z1392,Z5301,Z1392,Z1392⟩,⟨Z2320,Z5826,Z2320,Z2320⟩,⟨Z3337,Z6934,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z748 71),(R Z4590 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1695 65),(R Z5403 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2582,Z6286,Z2582,Z2582⟩,⟨Z3569,(R Z7197 u104 104),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3789,(R Z7491 u28 28),(R u1 Z44 1)⟩,⟨(R (R u20 Z996 20) u28 28),(R Z4830 u76 76),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u102 Z1903 102),(R Z5561 u93 93),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z6749 u68 68),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4190 u90 90),(R Z7650 u28 28),(R u7 Z335 7)⟩,⟨(R u20 Z1199 20),(R Z5225 u93 93),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2194,Z5688,Z2194,Z2194⟩,⟨(R u57 Z3033 57),(R (R Z6842 u28 28) u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z557,(R Z4374 u93 93),Z557,Z557⟩,⟨(R u126 (R u78 Z1546 78) 126),(R (R Z5328 u90 90) u93 93),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2412,(R Z5959 u68 68),Z2412,Z2412⟩,⟨Z3385,Z7040,Z3385,Z3385⟩⟩,⟨⟨(R u78 Z799 78),Z4654,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1746,Z5435,Z1746,Z1746⟩,⟨Z2625,Z6406,Z2625,Z2625⟩,⟨Z3614,Z7241,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3858,(R Z7523 u28 28),(R u20 Z155 20)⟩,⟨Z1088,(R Z4864 u76 76),Z1088,Z1088⟩,⟨(R u7 Z1990 7),Z5593,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 (R u120 Z2859 120) 127),(R Z6772 u68 68),(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4253 u90 90),(R (R Z7743 u28 28) u104 104),(R u1 Z396 1)⟩,⟨(R u57 Z1254 57),Z5245,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2249,Z5763,Z2249,Z2249⟩,⟨(R Z3118 u128 128),(R Z6867 u68 68),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4407 u93 93),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1600 u93 93),(R Z5348 u90 90),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2477 u64 64),(R Z6018 u68 68),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3443,(R Z7090 u104 104),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z851 65),Z4716,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1788,(R Z5473 u107 107),Z1788,Z1788⟩,⟨Z2648,Z6518,Z2648,Z2648⟩,⟨Z3656,(R Z7285 u104 104),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3719,(R Z7413 u28 28),(R u1 Z14 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4791 u76 76) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1830,(R (R Z5512 u93 93) u107 107),Z1830,Z1830⟩,⟨Z2680,(R Z6674 u104 104),Z2680,Z2680⟩⟩,⟨⟨(R u78 Z290 78),(R Z3919 u93 93),(R Z7578 u28 28),(R u78 Z290 78)⟩,⟨Z1129,(R Z4894 u76 76),Z1129,Z1129⟩,⟨(R u57 Z2086 57),Z5632,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2944 57),(R (R Z6801 u68 68) u104 104),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4291 u90 90),Z7799,(R Z462 u14 14)⟩,⟨Z1369,(R Z5283 u107 107),Z1369,Z1369⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z5798 u107 107),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z6894,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z719 7),Z4490,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1659,(R (R Z5385 u90 90) u107 107),Z1659,Z1659⟩,⟨(R u121 Z2544 121),Z6182,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3524,(R Z7153 u104 104),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3763,Z7461,(R u65 Z31 65)⟩,⟨(R u20 Z971 20),(R (R Z4814 u76 76) u93 93),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z1865 u104 104),(R Z5543 u93 93),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2735,(R Z6735 u68 68),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z322 71),(R Z4018 u76 76),(R Z7613 u104 104),(R u71 Z322 71)⟩,⟨(R u71 Z1169 71),Z5209,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2157,(R Z5672 u107 107),Z2157,Z2157⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6827 u68 68),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z531,Z4342,Z531,Z531⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5313 u90 90) u93 93),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2336,Z5839,Z2336,Z2336⟩,⟨Z3352,Z6955,Z3352,Z3352⟩⟩,⟨⟨Z764,(R Z4598 u107 107),Z764,Z764⟩,⟨(R u65 Z1703 65),(R Z5410 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2589,Z6322,Z2589,Z2589⟩,⟨Z3579,Z7202,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3806,Z7498,(R u65 Z69 65)⟩,⟨Z1046,(R (R Z4840 u76 76) u107 107),Z1046,Z1046⟩,⟨(R u102 Z1957 102),(R Z5567 u93 93),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2825,(R (R Z6754 u28 28) u68 68),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z339 7),Z4203,(R Z7695 u28 28),(R u7 Z339 7)⟩,⟨(R u120 Z1217 120),(R Z5229 u93 93),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2207,Z5694,Z2207,Z2207⟩,⟨(R u121 Z3048 121),(R (R Z6846 u28 28) u68 68),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z572 u28 28),(R Z4383 u93 93),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1556,(R (R Z5333 u90 90) u93 93),Z1556,Z1556⟩,⟨(R u127 Z2437 127),(R Z5974 u68 68),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3412,Z7049,Z3412,Z3412⟩⟩,⟨⟨Z811,Z4667,Z811,Z811⟩,⟨Z1752,(R Z5445 u107 107),Z1752,Z1752⟩,⟨Z2633,Z6422,Z2633,Z2633⟩,⟨Z3619,(R Z7249 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z163,Z3862,(R Z7528 u28 28),Z163⟩,⟨(R Z1100 u30 30),(R (R Z4870 u76 76) u107 107),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u7 Z1996 7),Z5609,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 Z2865 127),(R Z6780 u68 68),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4259 u90 90) u93 93),(R (R Z7749 u28 28) u104 104),(R u65 Z415 65)⟩,⟨Z1296,Z5251,Z1296,Z1296⟩,⟨Z2253,Z5769,Z2253,Z2253⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z6875 u68 68) u104 104),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u78 Z686 78),Z4422,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5355 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z6050,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3449,(R Z7102 u104 104),Z3449,Z3449⟩⟩,⟨⟨Z859,(R Z4771 u76 76),Z859,Z859⟩,⟨Z1814,(R Z5479 u107 107),Z1814,Z1814⟩,⟨Z2656,(R Z6542 u28 28),Z2656,Z2656⟩,⟨Z3665,(R Z7322 u28 28),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3733,Z7420,(R u1 Z18 1)⟩,⟨(R u20 Z921 20),(R (R Z4795 u76 76) u90 90),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1834,(R Z5516 u93 93),Z1834,Z1834⟩,⟨(R u120 Z2693 120),(R Z6716 u68 68),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u7 Z305 7),(R Z3982 u76 76),Z7586,(R u7 Z305 7)⟩,⟨(R u7 Z1139 7),(R (R Z5194 u90 90) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2115 121),Z5638,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2948 57),(R Z6806 u68 68),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z493,(R Z4300 u90 90),(R Z7809 u104 104),Z493⟩,⟨Z1376,Z5288,Z1376,Z1376⟩,⟨(R Z2294 u76 76),(R Z5809 u107 107),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3319,Z6898,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z725 7),Z4508,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1669 1),(R Z5391 u90 90),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u121 Z2551 121),Z6202,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3530,Z7157,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3776,Z7470,(R u1 Z36 1)⟩,⟨(R u20 Z977 20),(R (R Z4819 u76 76) u93 93),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R (R Z1870 u68 68) u104 104),(R Z5547 u93 93),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨Z2745,(R Z6740 u68 68),Z2745,Z2745⟩⟩,⟨⟨(R u71 Z327 71),(R Z4027 u76 76),(R Z7624 u104 104),(R u71 Z327 71)⟩,⟨(R u71 Z1175 71),Z5214,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2164,(R Z5676 u107 107),Z2164,Z2164⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6834 u68 68) u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4347,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5318 u90 90) u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2345 u110 110) u125 125),Z5848,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3372,Z6976,Z3372,Z3372⟩⟩,⟨⟨(R Z779 u14 14),(R Z4614 u107 107),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1714,(R Z5421 u93 93),Z1714,Z1714⟩,⟨(R Z2608 u118 118),Z6358,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3594,Z7213,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z88,Z3825,Z7505,Z88⟩,⟨Z1072,(R Z4844 u76 76),Z1072,Z1072⟩,⟨(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R Z5573 u93 93),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118)⟩,⟨(R (R Z2850 u56 56) u63 63),(R Z6760 u68 68),(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u7 Z343 7),Z4223,Z7714,(R u7 Z343 7)⟩,⟨(R u120 Z1228 120),Z5235,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2213,Z5703,Z2213,Z2213⟩,⟨Z3071,(R Z6856 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R Z623 u14 14),(R Z4393 u93 93),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R Z1577 u63 63),(R (R Z5338 u90 90) u93 93),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2454,(R Z5986 u68 68),Z2454,Z2454⟩,⟨Z3422,Z7069,Z3422,Z3422⟩⟩,⟨⟨(R u1 Z823 1),Z4686,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u102 Z1757 102),Z5450,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2638,Z6446,Z2638,Z2638⟩,⟨Z3635,(R Z7254 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3868,Z7546,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1104,(R Z4876 u76 76),Z1104,Z1104⟩,⟨(R u71 Z2019 71),Z5613,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u120 Z2911 120),(R Z6786 u68 68),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4266 u90 90),(R Z7755 u28 28),(R u65 Z424 65)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5256,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2257,Z5775,Z2257,Z2257⟩,⟨(R u62 Z3182 62),(R Z6880 u68 68),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u78 Z695 78),Z4447,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1637,(R Z5359 u90 90),Z1637,Z1637⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),Z6074,(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,⟨Z3472,(R Z7123 u104 104),Z3472,Z3472⟩⟩,⟨⟨Z873,(R Z4776 u76 76),Z873,Z873⟩,⟨Z1818,Z5486,Z1818,Z1818⟩,⟨Z2661,(R Z6559 u28 28),Z2661,Z2661⟩,⟨Z3690,(R Z7338 u104 104),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3739,Z7440,(R u65 Z22 65)⟩,⟨Z943,(R Z4803 u76 76),Z943,Z943⟩,⟨Z1838,(R (R Z5523 u93 93) u107 107),Z1838,Z1838⟩,⟨(R u120 Z2698 120),(R Z6720 u68 68),(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u7 Z314 7),(R Z3990 u76 76),(R Z7591 u28 28),(R u7 Z314 7)⟩,⟨(R u7 Z1146 7),(R (R Z5199 u90 90) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2128 121),Z5645,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2953 121),(R (R Z6813 u68 68) u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z503,(R Z4314 u93 93),(R Z7824 u104 104),Z503⟩,⟨Z1388,Z5294,Z1388,Z1388⟩,⟨Z2313,Z5819,Z2313,Z2313⟩,⟨Z3325,Z6905,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z740 71),Z4570,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1678 1),(R Z5397 u90 90),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2573,Z6222,Z2573,Z2573⟩,⟨Z3563,Z7189,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3783,(R Z7481 u104 104),(R u1 Z40 1)⟩,⟨(R u20 Z986 20),(R (R Z4824 u76 76) u93 93),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1897,(R (R Z5553 u93 93) u107 107),Z1897,Z1897⟩,⟨Z2764,(R Z6744 u68 68),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z331 71),(R Z4041 u76 76),Z7630,(R u71 Z331 71)⟩,⟨(R u20 Z1187 20),Z5218,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R Z2183 u110 110),Z5682,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u57 Z3020 57),(R Z6838 u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z550,Z4356,Z550,Z550⟩,⟨(R Z1471 u30 30),(R Z5322 u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u62 Z2360 62),Z5939,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3378,(R Z6994 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u78 Z787 78),Z4636,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R Z1735 u38 38),(R Z5427 u93 93),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2616,Z6374,Z2616,Z2616⟩,⟨Z3610,(R Z7222 u104 104),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3837,Z7516,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1076,(R Z4860 u76 76),Z1076,Z1076⟩,⟨(R u7 Z1981 7),Z5588,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 Z2854 120),(R Z6766 u68 68),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u71 Z368 71),Z4232,(R (R Z7736 u28 28) u104 104),(R u71 Z368 71)⟩,⟨(R u57 Z1242 57),Z5240,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2245,(R Z5756 u107 107),Z2245,Z2245⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6861 u68 68),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4399 u93 93),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u127 Z1588 127),(R Z5344 u90 90),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2461,(R Z5998 u68 68),Z2461,Z2461⟩,⟨Z3428,Z7078,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z843 65),Z4702,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1773,Z5466,Z1773,Z1773⟩,⟨Z2644,Z6486,Z2644,Z2644⟩,⟨Z3645,(R Z7273 u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3876,Z7551,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1110,(R Z4881 u76 76),Z1110,Z1110⟩,⟨Z2035,(R Z5619 u107 107),Z2035,Z2035⟩,⟨(R (R u120 (R Z2929 u104 104) 120) u128 128),(R Z6790 u68 68),(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R u120 (R Z2929 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4278 u90 90) u107 107),(R Z7763 u28 28),(R u65 Z431 65)⟩,⟨Z1355,Z5271,Z1355,Z1355⟩,⟨Z2261,Z5784,Z2261,Z2261⟩,⟨(R (R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126) u128 128),Z6886,(R (R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4454,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1644,(R Z5375 u90 90),Z1644,Z1644⟩,⟨(R u57 Z2518 57),Z6094,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3503,(R (R Z7132 u28 28) u104 104),Z3503,Z3503⟩⟩,⟨⟨Z881,(R Z4780 u76 76),Z881,Z881⟩,⟨Z1822,Z5494,Z1822,Z1822⟩,⟨Z2665,Z6602,Z2665,Z2665⟩,⟨Z3707,(R Z7358 u28 28),Z3707,Z3707⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38047 ok38047)
