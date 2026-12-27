import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s15064 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 105559962058816) (lf 90117) (lf 90117)) (lf 16040452263) (lf 8523817079) (lf 8053751819)) (node (node (lf 9961593097067841011718) (lf 8053882964) (lf 9961593097067841011718) (lf 9961593097067841011718)) (lf 69823350956091) (lf 3277083) (lf 83570937593880)) (node (node (lf 963853893275631750) (lf 655368) (lf 963853893275631750) (lf 963853893275631750)) (lf 16040714443) (lf 3457383) (lf 864785694911365164)) (node (node (lf 3422855203) (lf 104464342564896) (lf 3422855203) (lf 3422855203)) (lf 1859683) (lf 94567060308012) (lf 100062403854390))) (node (node (node (lf 1204363) (lf 105561170165824) (lf 1204363) (lf 1204363)) (lf 3691421747) (lf 2105581) (lf 6346382606463792283672)) (node (node (lf 2214731785) (lf 123153758847072) (lf 2214731785) (lf 2214731785)) (lf 106115691421873) (lf 3211569) (lf 810733702887145500)) (node (node (lf 10537361555) (lf 7453205258689818394636) (lf 10537361555) (lf 10537361555)) (lf 5704933445) (lf 3424633) (lf 94566053871660)) (node (node (lf 12148056227) (lf 104464745218086) (lf 12148056227) (lf 12148056227)) (lf 1925227) (lf 98965107179572) (lf 100063075139638))) (node (node (node (lf 11074117765) (lf 123152013983820) (lf 11074117765) (lf 11074117765)) (lf 99517816152213) (lf 3227907) (lf 810731503327019032)) (node (node (lf 14161191059) (lf 8456700006) (lf 14161191059) (lf 14161191059)) (lf 55531042021443) (lf 3408193) (lf 85770363306012)) (node (node (lf 846763051944411276) (lf 9932767252) (lf 846763051944411276) (lf 846763051944411276)) (lf 1761433) (lf 702645113813434392) (lf 1008905279020564532)) (node (lf 11812520100) (lf 1957999) (lf 9328820282) (lf 8053686330))) (node (node (node (lf 614411) (lf 8053981260) (lf 614411) (lf 614411)) (lf 1107986125593821334) (lf 3178765) (lf 1008889885857775640)) (node (node (lf 86321931657349) (lf 2007108) (lf 86321931657349) (lf 86321931657349)) (lf 44535388921869) (lf 3244369) (lf 810742499382820908)) (node (node (lf 53330676293657) (lf 111060741341206) (lf 53330676293657) (lf 53330676293657)) (lf 53332690001951) (lf 774704907143184412) (lf 98964100481076)) (node (lf 130303739125901) (lf 974947) (lf 8053686279) (lf 8053882938)))) (node (node (node (node (lf 548875) (lf 105561572671552) (lf 548875) (lf 548875)) (lf 62126769446957) (lf 8523800679) (lf 123154631426144)) (node (node (lf 1695889) (lf 8456552532) (lf 1695889) (lf 1695889)) (lf 69823216705591) (lf 3244321) (lf 83571340345368)) (node (node (lf 18143619768341) (lf 5903633720499123699724) (lf 18143619768341) (lf 18143619768341)) (lf 12396644407632502292496) (lf 3457387) (lf 94565516804140)) (node (node (lf 11476967587) (lf 10738073632) (lf 11476967587) (lf 11476967587)) (lf 7181492323) (lf 94567060668460) (lf 100064014467126))) (node (node (node (lf 1597587) (lf 123151745450060) (lf 1597587) (lf 1597587)) (lf 3691405347) (lf 1941693) (lf 702645112269930520)) (node (node (lf 5436088337) (lf 128649974825060) (lf 5436088337) (lf 5436088337)) (lf 1153027620231151792) (lf 3424565) (lf 819740900799725596)) (node (node (lf 18143888236557) (lf 855760899578249228) (lf 18143888236557) (lf 18143888236557)) (lf 1761367) (lf 3539321) (lf 94566456541228)) (node (node (lf 1368103) (lf 11140726822) (lf 1368103) (lf 1368103)) (lf 131407546245347) (lf 100064618446902) (lf 100064014827574))) (node (node (node (lf 188423) (lf 123153356161100) (lf 188423) (lf 188423)) (lf 9002857884217955877012) (lf 3326211) (lf 819738701776470040)) (node (node (lf 1220629) (lf 2007048) (lf 1220629) (lf 1220629)) (lf 56630687948871) (lf 3227973) (lf 1053928081825890332)) (node (node (lf 4228128799) (lf 84672461881366) (lf 4228128799) (lf 4228128799)) (lf 14966939803) (lf 83571943882776) (lf 98963563315252)) (node (lf 10994736873683535806474) (lf 69826572574823) (lf 9060728890) (lf 6845792314))) (node (node (node (lf 1663115) (lf 117654589980756) (lf 1663115) (lf 1663115)) (lf 1414164371814629418) (lf 3211535) (lf 83570937397272)) (node (node (lf 702645114753925252) (lf 16443490398) (lf 702645114753925252) (lf 702645114753925252)) (lf 1695823) (lf 3490133) (lf 819749698637578284)) (node (node (lf 87046201075363972785569808) (lf 7453340372176197894166) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (lf 15101321431) (lf 85771235721244) (lf 100062269489206)) (node (lf 6936768500368374268044) (lf 2023669) (lf 117653516222471) (lf 8456699962)))) (node (node (node (node (lf 1106053) (lf 963875881829974080) (lf 1106053) (lf 1106053)) (lf 1369155863667154960) (lf 7986667575) (lf 9329049700)) (node (node (lf 1695879) (lf 8053981268) (lf 1695879) (lf 1695879)) (lf 12886466734) (lf 3162407) (lf 774704902915325980)) (node (node (lf 1261025489527685140) (lf 675616914617319436) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 5839167571) (lf 3457393) (lf 94564711563308)) (node (node (lf 8338730055520019054755) (lf 8781505950983259668512) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 15772442787) (lf 98965106819124) (lf 100062403919926))) (node (node (node (lf 1409359877) (lf 7516880972) (lf 1409359877) (lf 1409359877)) (lf 12148170915) (lf 1720444884563509310) (lf 774702702684110872)) (node (node (lf 11879587985) (lf 128650914381924) (lf 11879587985) (lf 11879587985)) (lf 1153027620096835744) (lf 3408183) (lf 864776895999770652)) (node (node (lf 2214830101) (lf 90169885884436) (lf 2214830101) (lf 2214830101)) (lf 12618104419007622332438) (lf 3359103) (lf 94566456623148)) (node (node (lf 1324114369164140550) (lf 130853293113386) (lf 1324114369164140550) (lf 1324114369164140550)) (lf 131407411765419) (lf 963870384875814966) (lf 1053947873035026490))) (node (node (node (lf 1368199) (lf 8456536140) (lf 1368199) (lf 1368199)) (lf 11437512784544503578662) (lf 3547567) (lf 83570400378904)) (node (node (lf 46731190542357) (lf 16442933274) (lf 46731190542357) (lf 46731190542357)) (lf 12175202411205714526218) (lf 3227975) (lf 1008892085149630492)) (node (node (lf 6375596059) (lf 7453205264187376533526) (lf 6375596059) (lf 6375596059)) (lf 14094516378) (lf 83572212531224) (lf 1008905279020630068)) (node (lf 8633859947400709554314) (lf 16040935630) (lf 963875882433953856) (lf 8456405050))) (node (node (node (lf 81000834017446539126980612) (lf 123152148201556) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 12953559213) (lf 3326223) (lf 83569729503256)) (node (node (lf 810733705035423876) (lf 10737680392) (lf 810733705035423876) (lf 810733705035423876)) (lf 7449747535) (lf 3318163) (lf 94564711350316)) (node (node (lf 123708011454621) (lf 720660608143589402) (lf 123708011454621) (lf 123708011454621)) (lf 123160269340878) (lf 85771235786780) (lf 864791189650931766)) (node (lf 8707709976289488437388) (lf 2023635) (lf 123154362794068) (lf 105559961993280)))) (node (node (node (node (lf 1597573) (lf 105560633278528) (lf 1597573) (lf 1597573)) (lf 106114751766673) (lf 25233924214) (lf 9060728934)) (node (node (lf 1140957193) (lf 117656200724566) (lf 1140957193) (lf 1140957193)) (lf 35738356162593) (lf 3195179) (lf 8264952078723155656732)) (node (node (lf 10805780631) (lf 6125039685380314759180) (lf 10805780631) (lf 10805780631)) (lf 1761491) (lf 3539315) (lf 1008900881242652716)) (node (node (lf 55528894275589) (lf 93469494558756) (lf 55528894275589) (lf 55528894275589)) (lf 195719848296484) (lf 98961684070411) (lf 963870382527004726))) (node (node (node (lf 4630618117) (lf 117654589980748) (lf 4630618117) (lf 4630618117)) (lf 29140480991253) (lf 3162371) (lf 810731500911099928)) (node (node (lf 5570207763) (lf 128650377511014) (lf 5570207763) (lf 5570207763)) (lf 5033746499) (lf 3440955) (lf 85768752693276)) (node (node (lf 88521223348365) (lf 104463537258516) (lf 88521223348365) (lf 88521223348365)) (lf 16577650839) (lf 3506559) (lf 864790089602433076)) (node (node (lf 11879637157) (lf 12751339582) (lf 11879637157) (lf 11879637157)) (lf 1062978719843958954) (lf 100064887242806) (lf 6711509050))) (node (node (node (lf 1188963496839159814) (lf 8456552524) (lf 1188963496839159814) (lf 1188963496839159814)) (lf 135802505322647) (lf 3227913) (lf 864774698050256920)) (node (node (lf 46732801187861) (lf 16443064362) (lf 46732801187861) (lf 46732801187861)) (lf 15772246211) (lf 3162443) (lf 810742496564248620)) (node (node (lf 1318945) (lf 93468555034646) (lf 1318945) (lf 1318945)) (lf 696397) (lf 83571944243224) (lf 98963563380788)) (node (lf 26941055131685) (lf 62129856716849) (lf 123154362794060) (lf 123152819290170))) (node (node (node (lf 702640716170477700) (lf 123153758814292) (lf 702640716170477700) (lf 702640716170477700)) (lf 12684992669) (lf 3227927) (lf 83571340115992)) (node (node (lf 84022336846697872777953286) (lf 12751192072) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 6375989319) (lf 3424613) (lf 94566456180780)) (node (node (lf 1008894837687255184) (lf 111061009776666) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 17248821471) (lf 85771236081692) (lf 100061195894838)) (node (lf 11745452199) (lf 1728691) (lf 9060532308) (lf 105561572606016))))) (node (node (node (node (node (lf 155653) (lf 1053947873035190336) (lf 155653) (lf 155653)) (lf 16040583343) (lf 8121147495) (lf 9329115220)) (node (node (lf 1187979) (lf 8456536148) (lf 1187979) (lf 1187979)) (lf 35738356211743) (lf 3293467) (lf 83571340247064)) (node (node (lf 963870386017198214) (lf 14898937864) (lf 963870386017198214) (lf 963870386017198214)) (lf 16040845519) (lf 3359083) (lf 94563637755948)) (node (node (lf 2886000675) (lf 10737975328) (lf 2886000675) (lf 2886000675)) (lf 6913040483) (lf 963864887317676076) (lf 1053942375476985910))) (node (node (node (lf 1335435) (lf 105561170247744) (lf 1335435) (lf 1335435)) (lf 3959857203) (lf 2105533) (lf 702645109854011416)) (node (node (lf 3288473609) (lf 1053965465624068192) (lf 3288473609) (lf 3288473609)) (lf 106115691323553) (lf 3244337) (lf 810733703289798684)) (node (node (lf 85772310036618) (lf 720652911562194956) (lf 85772310036618) (lf 85772310036618)) (lf 5704933397) (lf 3449251) (lf 94566456524844)) (node (node (lf 12148121765) (lf 11140628518) (lf 12148121765) (lf 12148121765)) (lf 1630363545429098570) (lf 98965375615028) (lf 100064014663734))) (node (node (node (lf 11074183301) (lf 123152148201548) (lf 11074183301) (lf 11074183301)) (lf 1098981675319574692) (lf 3260675) (lf 810731503863889944)) (node (node (lf 10403111059) (lf 128650914431082) (lf 10403111059) (lf 10403111059)) (lf 55531042086981) (lf 3440961) (lf 1008892084881096732)) (node (node (lf 846764701413179532) (lf 122055723565076) (lf 846764701413179532) (lf 846764701413179532)) (lf 1843353) (lf 774702707851493400) (lf 98962758008884)) (node (lf 1400875) (lf 62129856929895) (lf 117656804573242) (lf 8456339514))) (node (node (node (lf 1155211) (lf 8456634444) (lf 1155211) (lf 1155211)) (lf 1107989974220062870) (lf 3195149) (lf 83569595219992)) (node (node (lf 99516339658901) (lf 2007110) (lf 99516339658901) (lf 99516339658901)) (lf 5167996997) (lf 3293521) (lf 819749694074175532)) (node (node (lf 87045020344130017658339344) (lf 10066984982) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 69825498701855) (lf 810733703893778460) (lf 100060658876470)) (node (lf 130304007577741) (lf 811059) (lf 9060679756) (lf 8456536122)))) (node (node (node (node (lf 286739) (lf 963875880219361344) (lf 286739) (lf 286739)) (lf 62126769446929) (lf 8523800663) (lf 9060532324)) (node (node (lf 1433739) (lf 128650377510996) (lf 1433739) (lf 1433739)) (lf 11732417495893935570974) (lf 3277089) (lf 83571340410904)) (node (node (lf 13745439023113) (lf 6124994649384040972300) (lf 13745439023113) (lf 13745439023113)) (lf 12396716465226540220432) (lf 3285391) (lf 94566053675052)) (node (node (lf 11476983971) (lf 122056528871456) (lf 11476983971) (lf 11476983971)) (lf 6913024035) (lf 94567329103916) (lf 963870381587464246))) (node (node (node (lf 1597603) (lf 6711574604) (lf 1597603) (lf 1597603)) (lf 3691405331) (lf 140753864851644) (lf 702645112806801432)) (node (node (lf 5436219409) (lf 7517028452) (lf 5436219409) (lf 5436219409)) (lf 1153027620231151776) (lf 3473717) (lf 85767007715356)) (node (node (lf 15944730714125) (lf 82473304375316) (lf 15944730714125) (lf 15944730714125)) (lf 47834326425623) (lf 3187075) (lf 1053936878321745964)) (node (node (lf 56628540137507) (lf 122056931524646) (lf 56628540137507) (lf 56628540137507)) (lf 130307900334283) (lf 100060658843659) (lf 105558217064506))) (node (node (node (lf 319495) (lf 123153758814284) (lf 319495) (lf 319495)) (lf 1098981675319459988) (lf 3449251) (lf 819738701910687768)) (node (node (lf 29138736029715) (lf 16442818572) (lf 29138736029715) (lf 29138736029715)) (lf 12027664488512300269574) (lf 3342661) (lf 85769423847452)) (node (node (lf 6375612447) (lf 7010456384819777716246) (lf 6375612447) (lf 6375612447)) (lf 14899888330) (lf 83567984181255) (lf 98964100186164)) (node (lf 129204361732267) (lf 69826438324327) (lf 105562176585792) (lf 128649974677562))) (node (node (node (lf 42334217805837) (lf 1053959967663112276) (lf 42334217805837) (lf 42334217805837)) (lf 1414164371814629402) (lf 3244303) (lf 83571340050456)) (node (node (lf 810733705035423890) (lf 16443621486) (lf 810733705035423890) (lf 810733705035423890)) (lf 5436465227) (lf 3359063) (lf 864785690750566444)) (node (node (lf 106113677893785) (lf 855766397941694486) (lf 106113677893785) (lf 106113677893785)) (lf 15101321423) (lf 85767544340487) (lf 100063611666486)) (node (lf 8707709976289488486564) (lf 2007267) (lf 117656804573268) (lf 105558754033728)))) (node (node (node (node (lf 1138821) (lf 1008911877164236864) (lf 1138821) (lf 1138821)) (lf 106114751783085) (lf 16577650871) (lf 9060679780)) (node (node (lf 1695919) (lf 8456634452) (lf 1695919) (lf 1695919)) (lf 105565935550638) (lf 3211559) (lf 774704903452196892)) (node (node (lf 1261021641035644936) (lf 8781325796003048243212) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 5839151171) (lf 3482023) (lf 94565516869676)) (node (node (lf 1351717) (lf 8781559994178788212768) (lf 1351717) (lf 1351717)) (lf 128658095751330) (lf 98961147199499) (lf 1053942375477051446))) (node (node (node (lf 2483101701) (lf 8053751884) (lf 2483101701) (lf 2483101701)) (lf 12148170899) (lf 1720444884026638398) (lf 774702704428941336)) (node (node (lf 1204243) (lf 128651317035108) (lf 1204243) (lf 1204243)) (lf 4765294659) (lf 3522871) (lf 85767544733724)) (node (node (lf 88521223397525) (lf 91269397528596) (lf 88521223397525) (lf 88521223397525)) (lf 14430134423) (lf 3383707) (lf 819754093328646196)) (node (node (lf 12282290339) (lf 12751241278) (lf 12282290339) (lf 12282290339)) (lf 1071986469458690250) (lf 100064618643510) (lf 105561169854522))) (node (node (node (lf 9739988966106397196292) (lf 128649974825036) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 11437512784544503578646) (lf 3383707) (lf 83570937249816)) (node (node (lf 29138736029701) (lf 16442982432) (lf 29138736029701) (lf 29138736029701)) (lf 99740291179273090748661770) (lf 3260743) (lf 8634085118581622439964)) (node (node (lf 4228112407) (lf 720658409120333846) (lf 4228112407) (lf 4228112407)) (lf 794709) (lf 963853892201398296) (lf 98962758074420)) (node (lf 1053937981860438154) (lf 16040935598) (lf 9060384844) (lf 117656200593466))) (node (node (node (lf 95118293082253) (lf 1053965465221333076) (lf 95118293082253) (lf 95118293082253)) (lf 12953559197) (lf 3195157) (lf 1053925882802634776)) (node (node (lf 47830433718291) (lf 855771894291628040) (lf 47830433718291) (lf 47830433718291)) (lf 5302214727) (lf 3514795) (lf 94564845568044)) (node (node (lf 123708011454617) (lf 90170288537626) (lf 123708011454617) (lf 123708011454617)) (lf 1843297) (lf 963856091224653852) (lf 7896071254737473241142)) (node (lf 11879702699) (lf 2023603) (lf 123151745449995) (lf 1053947873035124800)))) (node (node (node (node (lf 1138823) (lf 105561572802624) (lf 1138823) (lf 1138823)) (lf 12953460881) (lf 25233924214) (lf 128650377510923)) (node (node (lf 2214731789) (lf 117655798153302) (lf 2214731789) (lf 2214731789)) (lf 175926223028272) (lf 3244331) (lf 810733701544968220)) (node (node (lf 87971199107220) (lf 87970325725196) (lf 87971199107220) (lf 87971199107220)) (lf 14430134467) (lf 3252619) (lf 1008900882047959084)) (node (node (lf 10773132750418740527108) (lf 104464611000356) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 61029808136231) (lf 963869285364187188) (lf 963870384271835190))) (node (node (node (lf 2483200005) (lf 1053959967663112268) (lf 2483200005) (lf 2483200005)) (lf 169328347856932) (lf 3187075) (lf 810731501447970840)) (node (node (lf 5570224147) (lf 128650914381926) (lf 5570224147) (lf 5570224147)) (lf 14161633475) (lf 3244351) (lf 1053928081825824796)) (node (node (lf 103914654638221) (lf 9932668948) (lf 103914654638221) (lf 103914654638221)) (lf 1108007568553951382) (lf 3539327) (lf 864790090139303988)) (node (node (lf 1368229) (lf 130854635290686) (lf 1368229) (lf 1368229)) (lf 1071985919098699946) (lf 100064618856502) (lf 6845726778))) (node (node (node (lf 106507) (lf 128650377510988) (lf 106507) (lf 106507)) (lf 855784546461073558) (lf 3260681) (lf 864774698855563288)) (node (node (lf 83418980732527781374738436) (lf 16443113520) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1053955576127045770) (lf 3195211) (lf 810742497772208172)) (node (node (lf 35736342749209) (lf 104463671476246) (lf 35736342749209) (lf 35736342749209)) (lf 696349) (lf 83571944325144) (lf 98964100251700)) (node (lf 26941055131661) (lf 202317723713616) (lf 123154631229516) (lf 6845923386))) (node (node (node (lf 774698310208405636) (lf 6845923412) (lf 774698310208405636) (lf 774698310208405636)) (lf 1564735) (lf 3293463) (lf 963853891194765336)) (node (node (lf 84023517438318590189256710) (lf 557064) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 7449731143) (lf 3457381) (lf 864785691555921964)) (node (node (lf 1008911880453030032) (lf 90170691190816) (lf 1008911880453030032) (lf 1008911880453030032)) (lf 15101321377) (lf 85771236130844) (lf 963870381587398710)) (node (lf 12819226795) (lf 1108019663920054450) (lf 6845792267) (lf 963875879145603136))))) (node (node (node (node (node (lf 286725) (lf 105560633147456) (lf 286725) (lf 286725)) (lf 1450033) (lf 8121147479) (lf 9060728916)) (node (node (lf 1187975) (lf 128649974825044) (lf 1187975) (lf 1187975)) (lf 69823350956087) (lf 3178785) (lf 83570937610264)) (node (node (lf 963870385950048390) (lf 15972810760) (lf 963870385950048390) (lf 963870385950048390)) (lf 62127843434573) (lf 3391851) (lf 1008900880974053420)) (node (node (lf 3422871587) (lf 10737991712) (lf 3422871587) (lf 3422871587)) (lf 7181475939) (lf 1053936877918584843) (lf 100063074943030))) (node (node (node (lf 1597579) (lf 105561572966464) (lf 1597579) (lf 1597579)) (lf 3557187603) (lf 2007277) (lf 702645111464624152)) (node (node (lf 5435957257) (lf 123153356292192) (lf 5435957257) (lf 5435957257)) (lf 141300197630113) (lf 3309873) (lf 819740899189112860)) (node (node (lf 1286173) (lf 8781370831999322030092) (lf 1286173) (lf 1286173)) (lf 5704818709) (lf 3473785) (lf 1053936877919060012)) (node (node (lf 12148056197) (lf 11140644902) (lf 12148056197) (lf 12148056197)) (lf 1630363545429098538) (lf 100064618299446) (lf 100064014680118))) (node (node (node (lf 1105927) (lf 1053965465221333068) (lf 1105927) (lf 1105927)) (lf 1098981675319574676) (lf 3293443) (lf 810731504266543128)) (node (node (lf 12013723795) (lf 128651317149802) (lf 12013723795) (lf 12013723795)) (lf 55531042021381) (lf 3522881) (lf 85768618541084)) (node (node (lf 2214846491) (lf 130851816718356) (lf 2214846491) (lf 2214846491)) (lf 15034138776) (lf 810731504870522904) (lf 98962892226612)) (node (lf 58827831877675) (lf 69826572574827) (lf 123154631229498) (lf 123151745450042))) (node (node (node (lf 1269899) (lf 8456699980) (lf 1269899) (lf 1269899)) (lf 34638576115755) (lf 3244301) (lf 83569729437720)) (node (node (lf 99516339626117) (lf 16443326538) (lf 99516339626117) (lf 99516339626117)) (lf 5436448837) (lf 3342673) (lf 7084369473998944649260)) (node (node (lf 87046200935750735069642768) (lf 122055857782806) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 69825364418591) (lf 810733704162213916) (lf 100061195747382)) (node (lf 103915460010125) (lf 679987) (lf 8053686283) (lf 128649974825018)))) (node (node (node (node (lf 548899) (lf 8634040102376557953088) (lf 548899) (lf 548899)) (lf 1369129474381414416) (lf 8523800631) (lf 9060614244)) (node (node (lf 1695883) (lf 128650914381908) (lf 1695883) (lf 1695883)) (lf 105565935550638) (lf 3195173) (lf 6641602571436743295004)) (node (node (lf 18143619768329) (lf 82472767504396) (lf 18143619768329) (lf 18143619768329)) (lf 12396716473473078771728) (lf 3309935) (lf 94566456328236)) (node (node (lf 12013887651) (lf 130852622024736) (lf 12013887651) (lf 12013887651)) (lf 7181459523) (lf 94566456066055) (lf 1008906378532257846))) (node (node (node (lf 7158066364012550996100) (lf 6845792332) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 3959840787) (lf 1720444884563640414) (lf 702645113209454616)) (node (node (lf 10805715085) (lf 8456552548) (lf 10805715085) (lf 10805715085)) (lf 9445602264933595480224) (lf 3522869) (lf 85767544586268)) (node (node (lf 1946378261) (lf 84672327663636) (lf 1946378261) (lf 1946378261)) (lf 52232641372183) (lf 3219847) (lf 1053936879261270060)) (node (node (lf 1324087979878400006) (lf 130853024677926) (lf 1324087979878400006) (lf 1324087979878400006)) (lf 130307900137643) (lf 100064618512438) (lf 105558753935418))) (node (node (node (lf 581639) (lf 6845923404) (lf 581639) (lf 581639)) (lf 1499191) (lf 3482023) (lf 819738702581776408)) (node (node (lf 46732801122323) (lf 16442884116) (lf 46732801122323) (lf 46732801122323)) (lf 12027736546106338197510) (lf 3162439) (lf 85769960718364)) (node (node (lf 2080595991) (lf 87970996813846) (lf 2080595991) (lf 2080595991)) (lf 14899888282) (lf 83571944030232) (lf 98964502839348)) (node (lf 129204227498147) (lf 61030076833871) (lf 105558753935367) (lf 7516880954))) (node (node (node (lf 80999653353768227677749252) (lf 117655261069396) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 1414162721943142426) (lf 3260687) (lf 963853888913047576)) (node (node (lf 810731505810817156) (lf 9932275720) (lf 810731505810817156) (lf 810731505810817156)) (lf 5436465223) (lf 3490135) (lf 94563637608492)) (node (node (lf 123705863938201) (lf 87971265249306) (lf 123705863938201) (lf 123705863938201)) (lf 123710025162959) (lf 85770967351324) (lf 100064014319670)) (node (lf 8707655931444491223180) (lf 2007219) (lf 117653516222475) (lf 1008911876090331200)))) (node (node (node (node (lf 1204357) (lf 105559962189888) (lf 1204357) (lf 1204357)) (lf 12953460911) (lf 16577642678) (lf 9329115236)) (node (node (lf 927837190414745734) (lf 8456699988) (lf 927837190414745734) (lf 927837190414745734)) (lf 12819284142) (lf 3227943) (lf 810733699934355484)) (node (node (lf 1261025489527685128) (lf 5903651734897633214476) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 5839151123) (lf 3359091) (lf 94566053740588)) (node (node (lf 55528894275619) (lf 1071944679627030560) (lf 55528894275619) (lf 55528894275619)) (lf 195719848542276) (lf 98965375254580) (lf 100063075008566))) (node (node (node (lf 4630585349) (lf 8456405068) (lf 4630585349) (lf 4630585349)) (lf 12282388643) (lf 17248821441) (lf 774702705502683160)) (node (node (lf 1543675923) (lf 8053981284) (lf 1543675923) (lf 1543675923)) (lf 5033730115) (lf 3359035) (lf 1008892084881031196)) (node (node (lf 88521223397517) (lf 93468420816916) (lf 88521223397517) (lf 88521223397517)) (lf 16577716439) (lf 3408255) (lf 98961147248692)) (node (node (lf 12282355879) (lf 12751257662) (lf 12282355879) (lf 12282355879)) (lf 1071986469458690218) (lf 100064618659894) (lf 5637767226))) (node (node (node (lf 9739988966106397196292) (lf 7517028428) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 11437512780695877238806) (lf 3178761) (lf 83571339903000)) (node (node (lf 46730922074117) (lf 16443015204) (lf 46730922074117) (lf 46730922074117)) (lf 13893198019) (lf 3293511) (lf 1008892086491807772)) (node (node (lf 6375596055) (lf 90170020102166) (lf 6375596055) (lf 6375596055)) (lf 794701) (lf 83569594793991) (lf 98962892292148)) (node (lf 1053936882281627786) (lf 131407344681134) (lf 9328820300) (lf 123152013983802))) (node (node (node (lf 95118293049477) (lf 123152819290196) (lf 95118293049477) (lf 95118293049477)) (lf 12685058221) (lf 3277077) (lf 83570400591896)) (node (node (lf 47830836387863) (lf 11006148616) (lf 47830836387863) (lf 47830836387863)) (lf 6375989323) (lf 3375461) (lf 1053936877918699564)) (node (node (lf 123708011454609) (lf 91269800181786) (lf 123708011454609) (lf 123708011454609)) (lf 53332689952801) (lf 85771235917852) (lf 864791190724673590)) (node (lf 12819243183) (lf 1859795) (lf 123154631229524) (lf 105560633081920)))) (node (node (node (node (lf 1204359) (lf 1053947873035337792) (lf 1204359) (lf 1204359)) (lf 864788446912544912) (lf 3080313) (lf 9060728952)) (node (node (lf 3288473613) (lf 123152819322976) (lf 3288473613) (lf 3288473613)) (lf 175926223028256) (lf 3309867) (lf 810733701679185948)) (node (node (lf 1269787) (lf 7010483400919983849484) (lf 1269787) (lf 1269787)) (lf 1728707) (lf 3375481) (lf 94564845912108)) (node (node (lf 10773348923200854310916) (lf 93469628776486) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 13208400242012121219142) (lf 98965107015732) (lf 1008906379606097974))) (node (node (node (lf 4630814725) (lf 117655261069388) (lf 4630814725) (lf 4630814725)) (lf 169328347856916) (lf 3195139) (lf 810731502521712664)) (node (node (lf 10134659219) (lf 128651317035110) (lf 10134659219) (lf 10134659219)) (lf 15235375299) (lf 3350935) (lf 85769423781916)) (node (node (lf 846764701413228692) (lf 9932685332) (lf 846764701413228692) (lf 846764701413228692)) (lf 1843415) (lf 100064618266635) (lf 98961684267060)) (node (node (lf 1450151) (lf 13556596806) (lf 1450151) (lf 1450151)) (lf 15906726061) (lf 5100748811) (lf 128649974612026))) (node (node (node (lf 221195) (lf 128650914381900) (lf 221195) (lf 221195)) (lf 1107989974220161190) (lf 3293449) (lf 83568521478168)) (node (node (lf 83418980840616371454885892) (lf 134701986218032) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 44535388921925) (lf 3244363) (lf 810742498443296812)) (node (node (lf 35736342732825) (lf 10066886678) (lf 35736342732825) (lf 35736342732825)) (lf 630813) (lf 83571944390680) (lf 98964502904884)) (node (lf 24741897609229) (lf 202317723713584) (lf 6845726731) (lf 128649974808634))) (node (node (node (lf 774704907479523466) (lf 128649974808660) (lf 774704907479523466) (lf 774704907479523466)) (lf 35738356244535) (lf 3490073) (lf 83569729634328)) (node (node (lf 118209782161559) (lf 573448) (lf 118209782161559) (lf 118209782161559)) (lf 7449862223) (lf 3539301) (lf 864785692092792876)) (node (node (lf 2617548835) (lf 91270202834976) (lf 2617548835) (lf 2617548835)) (lf 17248821409) (lf 819749693805658119) (lf 1008906378532192310)) (node (lf 16040452267) (lf 2007221) (lf 7516880907) (lf 1008911876090396736))))) (node (node (node (node (node (lf 548869) (lf 105561170018368) (lf 548869) (lf 548869)) (lf 35737416605713) (lf 8121147447) (lf 117656804851798)) (node (node (lf 1433745) (lf 8053899348) (lf 1433745) (lf 1433745)) (lf 34638576148511) (lf 3211553) (lf 83570937692184)) (node (node (lf 1253401) (lf 81373255860236) (lf 1253401) (lf 1253401)) (lf 62128917192781) (lf 3441003) (lf 94564711497772)) (node (node (lf 3422904355) (lf 111061412429856) (lf 3422904355) (lf 3422904355)) (lf 6778806339) (lf 94567060602924) (lf 100063611813942))) (node (node (node (lf 1335443) (lf 117653516222540) (lf 1335443) (lf 1335443)) (lf 3959873587) (lf 2007229) (lf 702645111598841880)) (node (node (lf 3288604689) (lf 123153758945376) (lf 3288604689) (lf 3288604689)) (lf 869299194305052832) (lf 3391797) (lf 819740899725983772)) (node (node (lf 18143888236565) (lf 91268860657676) (lf 18143888236565) (lf 18143888236565)) (lf 1531270608053633044) (lf 3506553) (lf 94565517017132)) (node (node (lf 810742502000967812) (lf 111061815083046) (lf 810742502000967812) (lf 810742502000967812)) (lf 1630361895557480490) (lf 100060658843655) (lf 100064014762038))) (node (node (node (lf 73735) (lf 123152819290188) (lf 73735) (lf 73735)) (lf 1098977826827436180) (lf 3318163) (lf 819738700165857304)) (node (node (lf 14161207443) (lf 8456700016) (lf 14161207443) (lf 14161207443)) (lf 11953868503918561476612) (lf 3547567) (lf 85768752758812)) (node (node (lf 2214846487) (lf 5903651740395191353366) (lf 2214846487) (lf 2214846487)) (lf 14967005339) (lf 819738704125280280) (lf 1053941275965358132)) (node (lf 10994520700901422022666) (lf 62129856929871) (lf 9060679738) (lf 6711574586))) (node (node (node (lf 1400971) (lf 117654455763028) (lf 1400971) (lf 1400971)) (lf 34638576050203) (lf 3162383) (lf 1053925882802569240)) (node (node (lf 6641530511650192507012) (lf 2007120) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 44535388872717) (lf 3342675) (lf 819749695819005996)) (node (node (lf 87046201075363972919820312) (lf 130851950936086) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (lf 12913153249393488019486) (lf 85771235573788) (lf 1008906378532044854)) (node (lf 130303739076749) (lf 1666396739890462770) (lf 9329115212) (lf 8053899322)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963875880890449984) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1369155862660481040) (lf 7986798679) (lf 7517011979)) (node (node (lf 1433735) (lf 128651317035092) (lf 1433735) (lf 1433735)) (lf 12886466742) (lf 3309861) (lf 6715389547731715719196)) (node (node (lf 18143619751945) (lf 7010438364923710062604) (lf 18143619751945) (lf 18143619751945)) (lf 1728595) (lf 3408241) (lf 1008900880974118956)) (node (node (lf 15235113123) (lf 855771894828744736) (lf 15235113123) (lf 15235113123)) (lf 15772442819) (lf 819754097288069172) (lf 100062269702198))) (node (node (node (lf 872488965) (lf 128649974677580) (lf 872488965) (lf 872488965)) (lf 12282405043) (lf 1720444884563640382) (lf 6641602569237720039448)) (node (node (lf 11879456909) (lf 128650377511012) (lf 11879456909) (lf 11879456909)) (lf 1153027620231053472) (lf 3359031) (lf 864776895462899740)) (node (node (lf 18143888187405) (lf 87970862596116) (lf 18143888187405) (lf 18143888187405)) (lf 12618104422856248672278) (lf 3416479) (lf 94566053969964)) (node (node (lf 1324114368157466630) (lf 11409080362) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 131407411962027) (lf 100064886947894) (lf 105559827677242))) (node (node (node (lf 1237127) (lf 8053882956) (lf 1237127) (lf 1237127)) (lf 34638307581975) (lf 3514795) (lf 83569595072536)) (node (node (lf 29139004497941) (lf 16442900502) (lf 29139004497941) (lf 29139004497941)) (lf 1663051) (lf 3211591) (lf 85770363371548)) (node (node (lf 4228112411) (lf 7010483406417541988374) (lf 4228112411) (lf 4228112411)) (lf 14899822746) (lf 83571944095768) (lf 963869282075836468)) (node (lf 783720904639398026) (lf 13503584177088541573198) (lf 105562176651328) (lf 8053751866))) (node (node (node (lf 81000833945388945089052676) (lf 123152013983828) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 12953559221) (lf 3293455) (lf 83569595285528)) (node (node (lf 810733704834072708) (lf 10066509832) (lf 810733704834072708) (lf 810733704834072708)) (lf 6376005711) (lf 3277151) (lf 1008900880973905964)) (node (node (lf 106113677893777) (lf 7010483408616565243930) (lf 106113677893777) (lf 106113677893777)) (lf 14967038159) (lf 85767544340491) (lf 864791189114060854)) (node (lf 8707709976289488486540) (lf 2023651) (lf 117657073008724) (lf 105559827775552)))) (node (node (node (node (lf 1335429) (lf 1053947873035321408) (lf 1335429) (lf 1335429)) (lf 12953460909) (lf 25233924214) (lf 9060728932)) (node (node (lf 1187857) (lf 117654590095446) (lf 1187857) (lf 1187857)) (lf 1581121) (lf 3309863) (lf 810733700471226396)) (node (node (lf 1261025489527668744) (lf 84671790792716) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 12470386349580669698066) (lf 3391859) (lf 94566456393772)) (node (node (lf 55528894341157) (lf 91270471270436) (lf 55528894341157) (lf 55528894341157)) (lf 195719848542244) (lf 98965106884660) (lf 100064014532662))) (node (node (node (lf 2483134469) (lf 117654455763020) (lf 2483134469) (lf 2483134469)) (lf 1482805) (lf 17248813248) (lf 774702706844860440)) (node (node (lf 1812111379) (lf 8456634468) (lf 1812111379) (lf 1812111379)) (lf 5570601027) (lf 3391803) (lf 85768618475548)) (node (node (lf 86322065875085) (lf 96766955749396) (lf 86322065875085) (lf 86322065875085)) (lf 14967038103) (lf 3441023) (lf 98961684119604)) (node (node (lf 819750800901554310) (lf 111063425695806) (lf 819750800901554310) (lf 819750800901554310)) (lf 1071986469458493610) (lf 100064618807350) (lf 123151745384506))) (node (node (node (lf 1188959098322862084) (lf 8053899340) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 105015642742935) (lf 3211529) (lf 864774696976515096)) (node (node (lf 46732801155093) (lf 16443031590) (lf 46732801155093) (lf 46732801155093)) (lf 15772278987) (lf 3342663) (lf 810742496027377708)) (node (node (lf 6375858207) (lf 91269531746326) (lf 6375858207) (lf 6375858207)) (lf 794653) (lf 83571944226840) (lf 1053941275965423668)) (node (lf 1417261) (lf 16040706222) (lf 117656804573260) (lf 123152148201530))) (node (node (node (lf 6346382602072256233604) (lf 123153356161108) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 12685058205) (lf 3162391) (lf 83570937462808)) (node (node (lf 47832447000599) (lf 11140382728) (lf 47832447000599) (lf 47832447000599)) (lf 7449731147) (lf 3391845) (lf 94565516656684)) (node (node (lf 864779649611399312) (lf 10335338522) (lf 864779649611399312) (lf 864779649611399312)) (lf 6510223393) (lf 85770967646236) (lf 864791192066850870)) (node (lf 16040468655) (lf 1859763) (lf 9060515924) (lf 105561169952832)))) (node (node (node (node (lf 1335431) (lf 105560633294912) (lf 1335431) (lf 1335431)) (lf 1466419) (lf 2105589) (lf 9329164408)) (node (node (lf 5435957261) (lf 123153356193888) (lf 5435957261) (lf 5435957261)) (lf 175926222913568) (lf 3178801) (lf 810733702350274588)) (node (node (lf 10404098780955983101962) (lf 720652910891106316) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 1728659) (lf 3408249) (lf 1053936877919043628)) (node (node (lf 11611185315) (lf 96768163708966) (lf 11611185315) (lf 11611185315)) (lf 13208400242012121219110) (lf 98965107032116) (lf 100062404050998))) (node (node (node (lf 10000375941) (lf 117655797940300) (lf 10000375941) (lf 10000375941)) (lf 169328347742228) (lf 3219847) (lf 810731502655930392)) (node (node (lf 10403094675) (lf 8053981286) (lf 10403094675) (lf 10403094675)) (lf 124258908455107) (lf 3375425) (lf 85769960652828)) (node (node (lf 846764701413228684) (lf 111060607123476) (lf 846764701413228684) (lf 846764701413228684)) (lf 15101255833) (lf 9060384779) (lf 963869282075770932)) (node (node (lf 1450149) (lf 130855440597066) (lf 1450149) (lf 1450149)) (lf 15906717868) (lf 5637619723) (lf 7516815418))) (node (node (node (lf 352267) (lf 128651317035084) (lf 352267) (lf 352267)) (lf 1107989974220161174) (lf 3326217) (lf 963853888912982040)) (node (node (lf 99516339626131) (lf 16443228222) (lf 99516339626131) (lf 99516339626131)) (lf 5436448843) (lf 3178833) (lf 810742498980167724)) (node (node (lf 35736342700049) (lf 10066903062) (lf 35736342700049) (lf 35736342700049)) (lf 1826911) (lf 83571944439832) (lf 98964503052340)) (node (lf 26941055082509) (lf 202317723467824) (lf 7516815367) (lf 7517012026))) (node (node (node (lf 253969) (lf 7517012052) (lf 253969) (lf 253969)) (lf 35738356244511) (lf 3195163) (lf 83570400722968)) (node (node (lf 819738705199775878) (lf 13556596744) (lf 819738705199775878) (lf 819738705199775878)) (lf 14966972619) (lf 3359079) (lf 864785693166534700)) (node (node (lf 2885984291) (lf 7010510433512864399392) (lf 2885984291) (lf 2885984291)) (lf 140752589668512) (lf 819749699241558060) (lf 100062269636662)) (node (lf 12819226791) (lf 2023543) (lf 9060679764) (lf 105559827841088))))))
set_option maxRecDepth 524288 in
private def p15064 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x29961178277048912a625484c294070a245014a6386062742530c383072d0c66071824481e30c641a640eb81e200540754507878a10ba26cc39509b2141a52fc4ad04752976110828504a5296e137842a81fb104c07e825e94b305c41554a57883617ee274829c8bbb17741ac85fa94ab0fac1da4a53844609b2528c18903a10e9e030805f074d293e2798506949b085c15443a7870a0e9a17bc06105ee121a525c063015a0252524c2cd09b7136c02b436f86de291e18c834a81f3054c12780f8948b0cdc0824a43817e04cc0914a4188aa015a51fc2a302f528f60198056946f0e4451b4a3b84ee090a51cc48f088928ce1178242943b0bbc2434a19805e0b9c02a853900dd282e027809493b30acc1654533817a0412297c30309dd14b610189d88a57088c13441e785ce01ba0f2c1e703ca10aa23fc48708fd128e24384a289df080c1eb43cf89de0f3a081c3370205148e06d84750885146e22c805683db0ef40f541e983da10a40f4451989be0c2228ac0ad00f5031601380c5048a069a0f7c3bd03dd144e29780568a1b0544243450b84060a4a03cc03f00f1098e080841304b9096e12d83f304c5142650c82cc88db012c236447b809611ea281c0ab1465001e02680068007051c00144f980b6282a02bc04700ad01560238054835b012c0d6407180b601c20e4c05f0391047e02e811e859b0134166406d80b601b2169c06105a50b2e02682ca8363012c0d840fb809203ea07cc04901f10b4603082d080df016c03744d98a4613e2220c51b0881121e2958486887314ac21c44c78a561362262c4c7098912b626384ac8a03144c28444ff8a26140227dc51309f51126299844889e314cc28144bd8a6613fa18bc4bd062d139625e84e4899712f426544ef89e21432247c4f1091d139e28584ee8917142c245443d8a5a10f2246c52d09190f9e28c83e6889314541f3431789ce0c5a007c449001d1116222800e8887110c00744418882003a21ec43d001d10e621c800e80a7028402380529413012c50449e980ce27a2123c3fd048d09261fe824885b701a416d41b780a206da0e7c067039d074603381d083a7019c0e9418b80ce062a0eac06703a9040e0278102820b013c082407780c601da03ec06300f904060278100848b0ff4122424b87fa092a121c3fd0485048e0328122938301444e04079827201e2029ca1d00a528de1c7802c93c302f407fc04f01fd1286053829904191266250849880f3018c056807889770dec0bc449586e20abe18c835084cf012c0a782671412125428d84ba854f0abc21182a688db28240e289e0835f012c0d7408188da020251ac215012911d6285847494670f6418544db899a1152267c4cf0a5a136a518c0b1012928b612b8294941700bc038452f88b2126a28bc2eb008e0ae416644a389be0c2a233c08108ce14ac22a805688e311c4040449786ea28b2243c467010111ee50581ae851714bc28b83e684cf099c145405988b2128a005c04700b1000e08680a1008e000c2788497035a002c00284868007011c22e847b000507d60fa82949427003c0408a1308791276278849c945f013c19b81008993146c26444d7897a135a234c4690101274e04089d3061128b6040830d13a7274c2334a2b89d20a7a50eca1d02c514e622c8464838f017c0e3452185020a6a25bc52f096d13a627984c2889f113c27444f38a461482237c46f010113b627684f30a7128a6111823c944f27e411d4a25844608ea511c401142d144605685108a6314cc29889ee944307240408a130931287e28d8494943b122422cc51b08b1286e0868162942f27e420c44638a5a118a502ca05041d1ca64e484f48e4f017c0258183142e072424984918a5a1262223c171056110ee39483c50e4d001e24884970876111c22a84d5000d11ae2358080800f001c02b44d18a36134250cc49709e2135250bc183035d000e029800301f1128629684a088f3146c23c44a5888e1292003c007059901ee031807a8a23018c09c851088ef14ac23b49cb80a602044e584548903142c24049e193c2083250ac52b0921133629584cc942714b4234448583ea0a8c148447f890a059221fc08108d210fc23f811e890f03e402984770a561152239c4870a5a11ca508c447092d283e0b8837e8a0b14bc2824a0d8152058a505c4970102111c2374a09830606b2503c20d140b020424f89cb8a56119a288c03f00ed11362268510896710044e5445188a212ca227c44f0a4d280e4f9845388a614c2500c0fd04c127fe201841693df100421844b593de12d24fec22313f7106c11e89f98a3e129e29784a693ef0ff44fb444b8a42112c261829a88a7114c28e841a93ef08bc12249f58802106a4f9c40d086112fe14e8253097e12be29984ae93e3088411e471981ee094a383c71906aa1c1a23ec44f08f927be299851c89d714cc27549ed93da0fea254c523095127b60138029072527ae20880f7065d27a60fd81ce93cf082c0af829e93cb1034142825093c70ff4137824293c31244295849e93bf09c421549dd811205e24edc08d012200b24ecc3030129275e05e80e893ab02c410e49d38a56137a4e8c1f707ad062e0c581ce939f10641cb89cd8a3e13de29784f693971064217851d139314cc29849c7880a106a4e2c4070835270e113827d04d127060c581f9036d) (q (ReplayFast.packedGroup 6 0x2c46110823d81ae08f2587c11d02790e961c283a4961b12a411e482b86aa20aa585c3bf085500fe09e813f007e03b243cc3c5152521de10483dc9097212c43c484786b2211a3a8c3c907b9198606b86608e7b0d4c1aa873c8e831d441ac8740909321241a983551065212643b835910912c2617f82da960f0d544174b058daa29cc4ff45158a4a13fc1cf4141827a14540a04b038412112a580c221080e094257fc2ff06e11e96200840708061e92540c38907860e923b9c08302f62a02239c407080a1dca06dc0db08e6059254fc3c5154d2a4e53a89f48dab0f241ed46d3832e10044fa89cf0a3e0f8c54f46d18da20d5c1aa86ba8da321141ae86d2847f2a4c11f46bf8da21afc1aa86d48da30d741ab88488d6f1b441aa83570d6d1b46420835d0da11a661aa88508d2b1a543a0835d0d311a561aa83570d29112e2258418939b273427a4afd905a0d544384afb879610242164aa984422aa2425c35910951916068864495f30d7438146978e7a0d7434b4af786b21afa57ac3590d751a461ad869095e70d641ad86948e870d643a1474586b21d12578c3590e9912f625e851c95df065c576c3830806273a513ca2713892bae1ae882a95d30d6435b4603844208ea15dc2bb0c051b0e1c483cb07451ad635a88290d660d54361482986ae0d7441446b586b20d4c1ad86b495cf1b341ae88328d631fac1ae86b0872708140f542bd857a0e4a513c221144d2b96514823d04421da24e5c9cb08352b8e13e8a7095c30a145384adf863600b2515ca2b08352b762068285085d2b6e1c48403155114ae14089f5096a14aa511ca2314512b162018ac50b712b665678ad789e614da56ac3c909652b4e513841c95a3141428783da959f10241e4842c8c5b036406b862c9397272c28f44a38156128a566c21903e1114e1e2845295970f1425944f389e627d2563c3c914f12b0e4a0892f06ea250a557c3c5151d146e052851a9407103450140c5817a031253dc409155d132615a84c88c3f016c30f42118156084251fc04b14f5140e178850283cf10145614071816228fa01bc03700e1027e04f81e69433027c50c43d385d60f4a18cc277063127ce14289f289f3026427c41f981c629920c5c1f903150eb61d681e1158e01ec00b801903a2024c16d400587360012564c05d00be294a563c0870112074401582da958b293c20d4007860207f41d883d4800b00140034ac386220cc2560c40f080a102c4604abf94c20e5c1c2885288a7100422943d3856a0b7416843d187a2024c1e94abd82f217040bb45d588060e0c2ea841895770e6c0d7445388a610b2098c13102c911be0e3849d08dd2ae60aa832d01f504ee09d842a80a7051c0294ab7849e000a038c1df00e12ad6292841c956705f40d64ab1838a270a557c3c907392ab61e4828514f12aae0478435052511ee0c1847a8957065c11f84ab073114c629889f4942f285c4f84aa9882e112428e49cb894e08fa4c1c02f139525764ae810d13052a9e200842c954b05f423d4aa3850227ba550c2b905a1184e2c485a1032e184a54fc4a704752a5e1c1839494932a5c20e400d810a041c0bd8a2c800b00340028a48945b013c5164a9d88aa133416544fd89fa2982543c059041d28b64f58a2d11da013c52fc10911dd28b602788f113d727ac086810f125527ae497810b1299262e086898a8a77131429d45db894e08f22a0c5db0a81277e027895f11fa04344c2492980a2013c11782608d37013c4b18901021a262231ec3530b59001e00381ae897f05340a784be8a370c2428d84e089930bac16e82d1058e132426e462583fe28b230fc09d08d5182618d8603857a0fea2fac1610bdf17ec20e45e78bce17bc31280d70d8917be06780d90cdd179e31e869b01a21d4a2a0c5410a9e03642a245db8bb6158c06b856c8bb7034406785968bab147c27b83948b8b0e141c4884c8b8310d44ef44f5870a0e5226cc38509b20e8a278c38509ea13c41d145b987860e241d14571850a0a7227eca5f09f907a62a8806300ce085c0d181e88acf068c12545518aa215c42e287190ace0d6c2e0457186a617022a8c5b90e3215c42a8858b0af2179c03586150bce022c0318603052a187c1618289125116e62a8860906a6180a1a7c06900ca0d3a2d7c2b9142515c62a885b88ad305cc15845518aa216bc2b4857106ba17522b8c5510b5e0d6c2b4c57106b215a22d7c7190bea0d642ed455186ae16bc0348065153a2a1c1a98551138a2a241a783510a3a17bc1af830f09d627aa54ec3530ae12a1e0318065150d0eee1eb83ba95370f042174a99925e24b40948906952f147c2538a28952b035c4fd4a93872e12ae27d84aa9523018c03281408e3309cc03180650e3116be1a985ae951f0a24259471982e204fa2edc5db06a61752208c4110e312a361c283969517101c129841b08a214a252dc3fd14b52a260348065055d2a1e139816b027d2a16031806502da04fa541c407044e09f425f4a8180c6019409f418d831a063c1fd446f80be11ba53fc37b06e110e6025817d087129f603082f5090d29ee0ab846a94f3102421745318a62147253bc385139d27364e6841894eb0f74539c44d0a4929c62fd89c494df00bc536c2e100dd29ae02180ec94d310f422b4499841a12640e34a6782fe07640e4421187b20842082c0c30209) (ReplayFast.packedGroup 6 0xf0c4624981930223e24b3c98d12ce0434482498380b6011c04c8982904b209416b8094971f0ee41d98b8d83fa0f5a52dc43514b5288602f8a20971725f44ab810d11ed2e260e081ff83fe06da5c3c0f712b52a4e1e48a92970b089c1454317832e13dc2538317072d2a6e1c083e115360ed2207c9971336093c4aa4053821a014a1f3c383081e0f9a00bc017004e03a25c1c08702ed189e3138b8301a2036431f4b838ce2033c3aa407d815a01f25c0c3c507492a763b482ed153916be03085ae96ff07145404adf81822b7a5bec2c3072903f611780fc8bdf05742f74b7b84f204f25bcc41d022211f42934a01845e28025bbc275034628ca34fcb7701a2035c34f4b778d96033c3ac4b75884210a41544b7392c62504085890094b310d41398a5896e30f0c1ed4a05814e28125b7c1c50b450416082811a96db0e1427345db8442176c28f89c687df0fdc1f7825c96d7041c07589ea96d3029c23542ad84e60ab250ec0a9143927de13789f686030f441eb830107712d9e01a8768965704640804a99829629f2517c24f0359125e0a5849694370bc423542cd87360b324aec4e5061123ee05284668f530bac15a82d289470f64251449785de125a3bbc05f08d51dd608c8a2e8ed3029402b420f83b2083a23dc05f08f51c060558004825704ac54c46eb8ffe0a043e346e58f46206c13e87e28d471a8c3ba82890f5d1a8e14282810ed11a7634e86e50dd60a24380469d96561ba413e86f88d1b1ddc3d44679938a1e8a319c0a1143518be31686788c431884317869301ae1a32317c0cf01a21b62310c6330c420364317464592ba23ea185c2dd0615189e31386c701ae1a72316c62d0c8a1a8a5b2c49501292d8e3cb87d104fa2022408c7d30f3609f44084b6186b60d744164a9181c62a4225ac9c5096a270a597c0ab1699006e00d8063004a004c0118b2e83df018c03381ee892b023424a4b5f87ae0eda4c0c981021a256a5aec10b12712c361118b0c8b5f0bcc2d743bb811a022c0348067077504a60948164949b09c45264b5b834620a2091c12306a114ee140853b10412d6616184f496af0c04277476196ae1d6a345c3fd0ec21a2c4484b5785861d2a46ec0a5014623720c2c17d030a08ea18bc3e304750ade15b8317001d2cee0db81c08433029410c46cd8c86065c34046a18d9a035c350496d86aa20b2345c0d70d0d09b611181c504d90e4e13e89c30536070c1c944fb840a13ea276c303167510c620584ed0861036e05a814701b5168e144822704d104be5a683a4825704bc09585a2825f04bc2d142fb8e521a2a002c2fb0009245e04c80568b47246c0938916825704ac4b6458b8c2a162c0cb85a280db00bc036413f84e604fa0c6c18d13d1016602c820c929705244a54b5585720bcc1664b53805e01525a8c2cf06952d3e113826a8dbb1b7451486f6969b05fc0ec84989697017c0ec8a069693269412789b4950f030c08044798092012c12a40fb88f2110418980fa8bb7035c2ed444f81462a1c02b43278622035c193844f138d0c2e175830a8e070d4c3814a8f87922a3a5a3c26f14652d1616c834a8a03055c2804729958e1ca453045f182d60a9a280c0ab05de281a27dc38509f614042f8839695a32b441d14467808e119a0e9c2f305720b2a0c7c1d3039e063c1d9498b968a13024b2c0a300ad17462e882850b61240e4b2898b1205142617d817d0a112d1625b8b4096870d4c1ab856c967b088459e4b41844609aa59fc5d906a60d542e94b3386a6165a55dc3530bb129061118448887300cc21c8a4094d329a402b4a0f844e09f412845f1874a064c0e181ea8bb317641ac85f0905309dc5994793886a283a04ec35b105100de04e8036897f051425f45098736142455d4219806a0152109c219042602523c1c79306b21e0a59ec0cf13f52cee0fb8a30961b2c344104acd80e62b3259cc06500d20d4224ac06500d212541a74ac187ee0fbc12f419183660642412c36f01291ea63d4882486370c6c15f489995822262597c277028604fc06f8b2e94bf0da407849eb93d623c452f88ec966f1cdc1ac8734966b076414d4b2f80ca00b2554c4230285212e554884a96570a1414086e296530d4c1aa87ea9613048459441f383e607dc1da4aff83e6073a52ec1c504d1027e01c809e83ab06240ea40fb816a03ea3f4caff06a110362068a5c8f531fa413e87a890430a0414e426384c6096a16dc31f02420b6c584835085b70d2c1a682db0242276a3bbcb2f0eed1f9e06f802c8f6708c4119802c867301440478b2a86670ce419983fa885b10b421984090fce0a0441047778f660a243bb4b3381c6092a598c28104d11eb63d682890ee12cbe14282810ed51d9e11182210ecd2cb61408ac69657013c148825a96530c7c1a6489988062262593c3bd0b8108fe0cb823e964b0f14591c28509652c8627b84f49633008458c47a78802101c3d34105820a04f258fc38507452c763d284169637065c569cad307c621023abc28505351d1e3a383590ead2c6600980ed15212c5e1ac88608f1b06ec130453b8a7610ba3bec78d06b21df258ac35306aa1de2276c4ed065d21064208396962706840d2802c956b064c4f14aa986a60d5441a4a01882628021b3c36710dd20ae1a9882a908313ec55a44e7880e2aa21b3c3591081020604084e706cd))) (q (ReplayFast.packedGroup 6 0x2ccc077800d042e01c4110823d032e161c1838580819f163c2d981970afd02160278051001a03bc0088071003a03b451682a304b6103c20d85b680ef01c42ae8545144e05a42a3406b80d62d0c19e85d880d703bc006821700e20144027801d0022142407380cf0aa628b4151825b0ace01ac2bf854d0b0501ae067804f00a200340778011003a01c428480e70aa628b4151825b16e6021410b80770a82241c2ad806b05ce158c2b983270ad9156e2eb85910b52176c2e94553819e01c4284855302d30144027825b04f601c40b445538aa610142a38545044215044fd454d8a9a158c2ed856c8a9b2cf41ad8596819f004400e80710a12039c04280ef001a085c03b855d0b1215dc2d080cf0a9a241a284c0ef001a09bc28481bf0495153603585e28a1301c400e801101d10a361598508847710d40b982aa81df0a3411d800d086a09bc04782a901de27dc14a453f87fe24a429e428d851a014455d81c10bee17e40c98aec8a7b101c20185b484770a3411d80510382064c2ce8aed0b3d08ee146823b00a2013c29e825b038209ec0c98ad30c1a185c56a860a8a7b01440e08193083716cc57685b4847b08f42fb423b84760a3211ec23d0aad08ee203841b0a3e129c110823b032601440e040ef801a00740088435088e03bc074826f0ad1111e21a8273088d136606b89fc82d315742ad855f15aa15620b3c16900fe059a1b2c3c310ed0ce650a845512c9044616f84d881ab09f459a89c2808b100c1e188c2801b0034022854f00e30d0c59f405f8142028c5154045801a0d4c1ac85d906861532006c5b1009e00740088107008a0ce407689eb001a0dec19e805f0b42181c06b892b127a0cb44a1405f809e0044083801d01da0cf44f5837b00a2035403880d712660d6402f4071809e0044083801d01da27ac0ac805100e103560278011020e00740768b73067a0dcc20389c50a3e147425384eb1622166c18880f7065e257c477892b05f203540884339808a041c2d88051009e007400885ff0b2e03b429f89eb001a056419e8b730bd6271c28f8529094e131414e827b04b616b44f880f70506034c4af88ef05270bb447d40718b1e166c12d89c704f617ea022c5b1011e014402780711716277c14680450c0a0ce42d682930b950ce6028804f04b609ec32285f8808b01c4027804512060a344ef8051171616c419c89810a6218641cd852f12cd0ce6028804f04f6096c29e86e5050a1692022c5b1020e01c4027835f06ca0d141bf833915562604022853d8b7609f42e44045809e01c42d88365020e0d141af833906fe2aac4c0869b06e61744142853d06b201121b2c33d157501164ef82ed009e0114196836511de253405089d280e301c4146c5ff06b2178a088c3590a3501c603880c902b216c414685c7080e106c293847d022203dc57185c28b8f0214083833d02f50a360ac85b100a2013c36785ad06b216a2038c085020e05dc0bd81590b62023c532833d051a171c03885a509d216ea038c5b1011e0a342e3861d00e203dc14288108c3b013c541895b050a17222e3c04f0c0e171c2db861d05022e1a367c25b125209ec1ff8a568c8b0e6c25945cf809e19122e5c285130114561c185148b63173c1ac85ca8acf101420385b08127024c14a411782be28ac051811687470f0c1d183da8a330b8427c44d7883e109c1584471880a1e6a1d6c3fb063f0c7c1d6443f82da2dea1d6c31d00590d861ae8830861b0bc41ec830c859b100c1e189ff0c522bb44618525169a113405583da829f0ef41c881cd076904ee09d814d028e054c4b7413b827605140a7894e8277252c4a3411993820ed2038cb5d11f1018613a856680bf017c4a1894105de012c49e88ed014a018449b8701128a24ec159803516ce2a7428d845508b20d8453e87770d9e24fa030c0a505de012c28c830906e610fc16684d109ae117c030892b02aa11c4000805680c302c402588cd023201c40bc817b12720a940ab8a3f0eee016c0308935120e24fc1d6813a887f0dcc058804b06520cb41b0892b1656046405980c302f224b4092805d087d146602584e109be13441668329065a24ac59580c3125a143602e850c859b276449d405f92822b0c4a182ef125e02a418484df09c213440a5804b0a32121c49f800900be2514166893c80bf017c367c0071269146617580a915321462320c09900090e8e16e83a28c5327fc5278a8087571b3c57340d98d3e18a406c864086a30fd41d5835091770d7441a46cf86b62bda251c2f109451b0645d88c0899f0bcc26781d2832307341c881908d430acc54e462f93160a72316c62d0c5e1b3c067875c8c571b3c1ac86c081a318ac35080d1019e1d6a315c6770c5603643214b9784fa2d3a5cac12710411b9614085308d471a8c3724b9385022d023cdc40708021e6a04dc145013518ce0a38632959b054408f42db804e0b6a550c27315990bce1798aa096a70b743d44aa785da276248bc09916a522660178916885b2a9c21642db802a0b6a062c015018904a620088988137026c0944b9183fa0ec452844e9904213a44fa4b0f84fa231253ac0f716f105be139821b02de0ac2134ca2104d123161138410918729d420c40f581922c3a079c0f501e6284a45fca0f0e4e270a27ec19709f922ee45d88bf0796230a45dc3c5079222ea460c8c1118e) (q (ReplayFast.packedGroup 6 0x141402585b50b6e037620380f7138a14742758311065e079c17c852708fa2734162832502bd017e1438115138a1494226851d095e2c3c07d805f01b903ee13a86ed0f9a0d943e440dd938a14742578b0f0f92101c07b89c50a3a13ac197833105f2149c23e804b15b617f443f821f14ee27340c9803d049203240af405f846e271428e84af080e0f9418a847900be177443d8a77035e273202fc40701ee271428e84af07ca095418983150a4e11f402581ab01ba17f443f80fb14ee00cc02f85ea81bb012c43f840701ee271428e84af07ca09540d5852509fe0b2423c8313062a149c23e851f0a0a29dc4e683a7007a057c221847501b9045608a8311038e056c31f8b6d0cf9056e1c4815a838f045414389c50a3e129c588854100961d120adc4e706b218e208ac287138a149427f851f0a0a129c20381150ce219d431d8389078616e402282210c0627c4273839f073a082c0be803b062a0cac2d78283151504564e2851d095e101c166804b0bba093c3aa404b81ee271428e84af161e149c23e8525089a13fc203838905920d9431483c3008a2dc41cf820b009606ac23781c702b6126c53a811508b200c43b442cd961e1f32143c5a108e6105c292844d09fe147c282834506e60a1c3fd880b101e0e241e185b9008a2dc41ce82eb03a602ac26884e106b20c22143c4730ab6105c28f838905b60f3414387ff06222e143d74287882e149427f838907860e7c025844d16e201140558629059214742578a77059a2d2c14388c4879b20141ac87f485b70e2432b865b0cb20c4416d430d882e1494226851f0a0a1e7c3bf87a1078616e416f83da81ab035438f42db970a0b320afc0f714ea044c0ad815f08cd0b261c483cd05920e72127c51f094e1474301843d13e1057633e8897161e1f6a07dc15d0bde093c08a40f381560c32014c02905b5012602480f2817702ec07d45eb808e29a22d7c04d0b5d178e2038b3c8bb7052c50e40d581aa1f7221ec03b095e088423c843c8bb306fc223407193ea01c429245d7870a27341908448835f00f40d745d38e36228c3ce88a716de1f622e8c08b0521023e047882880ef01dc22345cf83f21ad22e5c2090a4117261408aca8b8f0e041fb8ab5072d124e373835b0d1d10461108410887b032c0d7438d84e605ac08241af895e03dc12a817d035e124c21e838d062611222e1cb0710e516ee1a983590cc116de45788ab0b0e22da2dac61b074e183a2bfc57f15ea1b222bfc35b06ba20ba1b0c57f06c10f9e138821707cd16ce1e288ac8b631a0c32482850cb116b63e3855986b21ee22abc5590aad16a639e87408b4b2d8c1ac87890ff209f43e145a18ee20d643b7459f962a1df22cdc59d034a06842cd459d84ee28ec12580e50265166e13b801d026609122cbc62b06b622ea2c8c6b106b60d64357458f810e05e22c4c5890ef20d74353458986b60d64352458787962c8a2c1c6ff102e2dbc3d7454f8a9e1f52217c401085d0d861b086ca8b03228c409879d0e3612d43ec457f86b60d6435e44b5838a12d22bbc9c50a52131459182fd15c21d5c0a58a048287101c0a1457393e210340848ae08adb21fc1a9889c8ad30d6c354414384422a52020c0410086050a2a9c217088d15362a9854c8a8b15141a988468acf0d7c5a84563803a299229fc53f0abf2bac362455d86b219922adc80106b21fc22acc35b06b21ae22abcb610d8d154e1a9896c8a9f0d4c3e3454d90860d64438418f831e0eda2a4caf30d2d151e578875c8a131424441454590ea0d54418436b86d602422a1c7590a830d643a4417582ea086c153453f86b62ba2254ca250952148229ec3590cc514b61ac87ee8a130d6442844fb86d61e4a1b3c82b06cd13b614084b288f727c43a340db8212036a20dc173054d0ab621a81710559103e0e18a9a87cf10d42b442518e4e2c02113c289044e100459189c515c6147c28e85291406052c25b84af098a0bf42d182510a42029c23d4071878a01c21d2c1c50749084e10d8212875b064c530400d801a0eb218fc00d063d0c9e0068824851b003456f423d801a2d92109c00d14690776006821282d300342764133801a1eca077c00d1461033e0068a4a812b00342964091801a0252016c00d0059023e0c98a8c810b12b41f340798446273419289fa80e3113427d83dc80d7003418f8b45005901460068a36809f00340d08b13071e0eb200fc3bd0855007600680e50fcd004605e8100801b03bc0088071003a06fc006806b04e603bc10b8297011e0144027801f049625544cb88f5039e04344cc897b054604cc4cd840f04ce25ca00ec01101de06fc00e40718022003403582730326092c00f808f01de085c0e78071012201e41518159010a0d1419485d900a200740648b470c7a07745a48169049e23dc4d480cf13450776077800d042e013c4ac8b79121a07742c4416991f226cc4dc80cf806a1a82048c0110326014400e804f0b9e02445c5828d13bd0246048804f12cd0246077809113a102160c98011001a03bc5a3806b00ef07d452c401d801a2d1c038855d0a9e155c2ac85490a8e14fc1c189ff0a3e13dc5c28321152d0046077800d042e01c400885430aae15140cb8076802303bc0df801100e20074076806b001a085c028804f145a2dcc151817104b6176404286130a7a105c28f84a7019e) (ReplayFast.packedGroup 6 0xabc1a58a4306be0cd41538141001902ee58e8525089a147c25b87a50c120cd40788a43054e09ec12180bb0492044c1e185b284930f6c2598851060e228205dc4f714ee2afc1ac80ba8487174c2b6835514ee216a115c1a503420ff4027833500d508a63f4834c828309ec0a0422585ae0dba0a0cb1d0a62147c27b85c70d32050210fc2c3112107fe35b8a770da104fe152813e83cf2c5c44841c7837e06ba0dbc359111906be4f18b47046209bc12581af038207fc4e081c7036e2dd407282010466061c1fc8849163a147c28e85051392212c089803d0a99074e33483590ced06be5a3821513c607a435a859d04360fdc1fc81af057d050644f85311141006600c83f707e60fe418d833b0692050208bc26f022d071e0ff81ab036d06be16a80908357163c153419b86020ed20c3c3b5076e01a4028411793c608c408b415f89e22a3208bcb89055104161fe80e9046603044f640fb83ea0a542c782b081bb024c1b840d58486091402189d681772214394888e811f12f420c404995f21a4a01ec6c30ace2bea01dcb93172a28a2007c0490b3e00f42bf80dd0076101c04784190a3e12dc01e800f02da038c13b813d023a2e5c3ee808f080e106428f84b70076003c07180dd02da09dc09e811d172e13dc01e8829075a1f9201dc00f020e00f407d808f0e8e289c20384190a52131428f84b701aa101c20c851f096e1474257822113f6289c01d8479163606542c286f504fa2e5c4e18a0f04a612fc0e4872709360e0c05d8a4081f703ec01e857e81f700f4082800f01ba023c20384190a3e129c07d843f096e04745cb87bc820b023c20384190a3e003c06e803d094e03ec21f84070832147c25b811d172e00f41ac87ca81f70324071847a81bb037401e80fb06b2037601e85c2811f037401ec08f007a0cfc007403d807a045c2ab85870b2d00f601e8277011e003c0b680e30209056e13b86b4811f00f408b800f02be1ad4047815a82bf1ad40078b5b007905761ac870481970d543da409d8e861d4a01ec03d00930d0c007403d80921a54024800f020e1adc04e803c80930d9c092800f020e16a401ec40714ee273401e84190a3e14141d383850a3a12bc253822113e2065427380cb08f2012418983150a45056e2a784b50e0d045e0078343022b2ca43fe83590fd9023e20384170a3e13dc047404b81ae2922007c04b067a003a07bc0d715c9012e025859e81730f1443c8acb153e14041ed404b81ee02e420384170a3a2724025835910b6214c556885e8097222c02588848227170c1ac80fb86a6211207bc0b901bb1fcc1ac880281b3036434f867481a70d643e140b981ba101c05c84170a3e12dc06980fb0b6e2ac459287e281a7101c20b851f096e03da05cc0dd0172003c06989c50a4a113428f8407139a0e1419e83530b020c845c287d706ca1bba07dc71d0b0e1c8a07bc5831035037607b80dd01720d644288587109903de06e800f0172032c20389cd14ee0d641c281d7065203dc42c8b2510a903de4e28525089a13fc203858710c600f41e1862916e20e740bf80f7154d032e4e2851d080e032a06ec0d3102a101c20b851d1392206c1e586a314f1034e00780b906520e14203841706b2149427f87f50fe20f0c56284cf0739032e11085d68173032c00780d30cde02e42fa827d0f8d034e4e28525089a101c0078a77139a00f419e8afd0a8a2b142648b708197101c3ff8801070a105c28f852509ee141422684f50fd60e8c4024049807a0e9c1c2804881730cf44374049880e08844f8819509ce11e405c82b6801f0124007878280972ab44474049801e11c420b80cb0092012c1ac883a8097003c238841701960124025800f08e2105c06580490a3a12bc58783590f79012623884170a3a12bc02440cb8a3e11c4401881d101a205c1c18311170a1ec2025c3590ccd0126339886b161e1f2a007c00f01960a1c0258471082e149422684ff0a3e08dc069831106a60d642d587850b8a1dfc3c0862916e20a2c4e682c1058a0b240c3851b064a191c29484c50a4e11f44f380490225034e23884170a4a113427f851f01f61e62065c04b0f220e2423884170a4a113428f85050f2a1e3c3bc83a31399003e025800f0f160d643bd400f81a6012c06580d3050e012c1888405083a149c23e8525089a13fc28f8505061a29dc1c289cd074e0d6416082c505161ccc3c285a70f0208e40c0822506a60b245b8811712ba003a069c40500961e543c7841d0a3e14144e6877905c62c7c1e2879681970d64323404b8096032c33683590cbd032e14389c50a3e13dc2828525089a012c06580dd046e2714292844d09fe147c20380d301f7141453b8385139a0d64162883d10720d9431483c30b7205fc1ce81d301ef066c24784d481bb21b44348389104e0e8c27a886681a70d6441b40cb8096271428f84a701ba012c4e2851f094e1d3c30189f101a6032c43385ed0bd2101c1c289cd032a0adc27340dd96220d6439f404b850e2714292844d0a3e141427b811500960374188855d046e271428f840707122b6c5c2822b0452193c4e28525089a147c282840714ee27341d3835905820b1407b865106ca18c207bc1d70336152c51c40dd8ce219d41c4865d074613d4337405f86b20d6c311404b80be0a1c4e2851d095e012c2ee80dd02b9012e14389c50a3e)))) (q (q (ReplayFast.packedGroup 6 0xd7c298802906d200fc238811d082e147c28e84b7095e2d043b6865508221f4a0adc3bd14aa2c9a08bc79300f1030603c80c10436085408b40c180f20ab413d80c10a620d7c3c940e596361bb2060c0e50a8d01e6006804903262b4c2a4403b8a3e14a425384b7098a00ea024c53f001a165c02480c100be15242c8857f13ea14a4262851f096e129c20081a30d5601e435940498182017c2a48591163601241de859713ea14a4262851f096e129c0ad81a386b600ec3da415b93ea14744e484010d561acc1118a2303560c8c22440c1801a15240ad805f0b222c6c1ae83590afe165c356856b0ade100414084e90a6212cc225814b078a03020adc54903462b4c0ca815b03ae0e841ae8359034906ae2958281081d06962cb86ad0ad615bc200852b050213a422581c90a6212cc053849105fa052c23441a380be16420d0c73b16361bf206dc1c31661018605380da80bf1ad429f805f168e10d40ad8a4d04f601842cb415b8a922c6c024c04906b21a4202fc15b07ce00343d284170a3e129c0d181a10a7e0d842ea859700be2c14172865c834714fc00687a5082e147c25383610b2e15242ab8589160a175458885e305ca1aca0d0c6270c7e27c4325415b8686056a0c3c75313e21e3a0adc00d0b2e14fc200811902b5057e054849680d70d3c035415b8c42124c50b854882331b4c2a441178e3202ea07fc4070f2d039658d80df8e1a0d6438b40dd85860e6206ac27302d60ac205dc4fb012101460de83ee809f2a8413c8225064e07740e581ea807b20d42d187b480370b7c184401786aa1c0a006c03d1092046400b8a65007a09dc5198193001a0ff45bb81a103aa03941e886c1077e10ac1be837900360c7c1a582cf1362045c0af80ba801b003408c8277002e03745328a330826039406f804e801b046413b800d002e07e45328a3301ca037c0d080d50b36014407f4133843e218208bc117116104661d5803d807a2ddc00b40fd80661da206ac5d107760404560403d801a005c06a8a65045e28ec0d080e501fa046401e89f513fe22b201ec51f0a4a1474282844d139204cc01e88190f5e1bfc40a8b7f102d00f601e88a90fb61724455403d82b61844457831f0079056e59683c910ee1bc2099c8ad116e1f8c3918b7f1165046606a8017045e28ec0d08a6501ca037c0fc800d009e0fc459c806b06be142456b85090b5a10b4551852d0355013e117800d07fa013c2e88a890202097a07ec00d0326046407e841714ee147c29484f7098a298445e88b90fca1c942e5881c823306840c98a6501ca037c11783fd02320ffc0948a89009d046653280e5082e147c27b839707020eec2b180ff863e03fa07ec3e1108103ee1818b8e81ab003420e851d1392149422685970b220d842ab83c9165a21dc06a86ec81bb003407e8a01036a0a4206ac35b06b21aaa069c3590f89030617e8a04817f034c3e84093910e0d6442b40618966155c1e48360804b22041ac884e802f03ec006802504ee005c0c980c10125005e0308025017e09d413b8423001a0d0c00b80d5018203741bf4061804a09d4214800d00c100761c8801c80c3091c1fb8231003207cc03081190381048e0918289050a1eaa091c76305021dba08bc7e1038a1c8205fc15b00490076028801d00ce061a012c00d051e009400783d1017d03ee1e8800d001e06ba012c0fb0246091408b80250b360eec1fa8b38804b037c20a8a3b034a0ff4012804e822f0cf408b412381f60fdc1dd859b05b2048c07d4061828204cc03082010381045e07d800d022e068a0d5c87b11060f2443f4117801a06ac0078117035f0a3c05f41ab871e0b6418e82be8347166c54887728283021c04483d6803b0f4402883af0752022c00e412387f20fdc0a0411781f6048c18c83f707f2045c1e88141857e0eec2cd413383ee0872091c00d01f61dcc2cd811707a20e3c18d8344822f03ec034859b05b20f42082c55715da0eaa07fc2d9057d03ee00683ab06c203042cb8ad50aad03c65b187ad05020a143b240e9951e089a071c6870d0a0bec34040dd86be165c29883aa81ab2e0c4ea8b3a818316442d282850b1102fe34686c11375018610e8b3a801b00341a180610b9e0032030c00d0d6a038c1a0838c8033073c0cd400d84de00341fe801900c202fc21a8b0a817f0064137800d049606944fb824500ee07a4099823307f20b640914019801a00642ec8019001a02fc120819304de10d406a80c1055206e412d40bf801a01dc05f40c184f6024a05fc019034a003407480c1017e09041fe8a5f082a296c082835107f5024e29f83610aae1ca42cb4019801a10d400c826f1466045a00cc26f146607d4137800d13c60fe421a82ab14860dec1a6400d868a09bc0068245046606bc0d189f70aa2069409981a1012603fc00c409387e60fdc1fc819301ba27a404984ef01e2061c21080fa81bb064c06e80f18d7e1e940ff40dd81ba08540d540dd839e066c2108b750556086c4ee84bb14160cea006c345035e06840d2800d0d6a037c20982410f1a0ff419b833301ba0af452340dd892a014200ec38f030e276c1eb400d801a06bc0d1855103421ad400e81c7048206941fe831f0452290c15380dd082a0aec1a5400d801a212205dc1b710b9003635a81af038e06940d1855103420a3406f801d0482064c1fe822b0176) (q (ReplayFast.packedGroup 6 0x2e2c087893300220ca455389a281330b9c4d14001934a00044d5400991ee03f44cb4001800226a4057899f01e605044d64001815a25f447b804d13520bbc04b84e109be13442ed80010a1a00240838b8b12ea0b2c1948a868123116444c4001808e138426f84590bb6000402a4071869225d2027c1071716043c19b804e80a30d244d3404f802224ca00bc017109200342d48b1b06cd005e06c8017001a212407080d30a3e129c04c85a9144a064c10b8367092a212c28e89c90d6a09cc2a2807102260ef40278051004d01c62008507012201c2070c02906cd036600b80d30a3e045442486b504f20264425828109d2056407a80d881a7107442440cb8a6a056407a40998196034c3db4095877a09e40f881ed00ea03ea03dc0a108fd0196201851513fd018e1c1874d16fa1d72002c063000a05ac4784063800a23f40318005020e049414b8a6300f62d5403284d309162404506814911f101ee482839b037a23da032c063000a041c092829716aa134c26a848b142201ec4808a0d028e0194477407b820e01ec506890080f709340a381b111de095c47b4065866e0382031c00501c623fa002c0e302d6041c092821b052e01ec073800b08b6122c03181630292051404c8979136e019404a89bf066e26f400280e104ae269a04cc10702d6039c005845b09160a5c092806302ce058c0a2814908aa131c50a807b042e02641aa82f281330cdc070824d136a25dc471825704b20d1c0c689a5141226ba031c16b01c6261c083816b01ce002c22b8463024a02645378105022e0c0c10980631235045e0b5898c820b05ac073898502d600140de897c81c314cc1c6409982d6262203dc16b042e086c08d80e1020a028404c80a500f6248a082c16b0236038c08381250436002c22b8463020a045c0958065026e025408c8987027629bc4c4413b923e00140de89188257045c08281070016115c231845501c605ac092813b0a5e04fc0ae8153025505764b88a6f1229054e08c8047029a0bda09fc16b130d04ee0b5811b01c2085c10d807a822f041c005845b0916049414b81630c6605144a481070016116c2458125052e18cc082845708c605ac08d80e30436019409b809512c2045c4898911000a06f44854117805e01bc1708962820b041c005845b0916115c231816b0236038c092821b042a0a5c52c823d0606041409d8137022e18cc0a4890f12d229bc4b54117822e054c4a8812b92a629bc4844117837a0572082c215043629640b5823d06060ba4083800b08b6122c22b846308aa046c0718125052e058c0828137022e04664c98925005e29b44ca4117808e260c17b8920820b086c0b582730556046c070821700f604fa073c0a1014a2622071c06905fe084a028c023009215142a681ab1095008e006834300460cf4013402386860144006801300421c6407380e3004609c40f740238e32004c0068023034e01242c581050c29038e0318065001a085c242812b0aea15942b0857b0da615e2028c435149a0cf4071823b02e6106c214821500a2084c08b81af031d045e181837e80a3019c03480510771038e006802700ce008403481010345036e014800e81b300342d440cb86a6032a062c3e301b62a6a05dc1591041024613d8b74810b115426383d280bf1c6c1aa8708804f0d14013819101d5009e1a28191068a024401380bb04260a841518217010a06fc02f408585d203444768941125e03145b58084818b2a1c08080c5125a24c402e8145006623ea05dc3450122009c13d8373088e07040c9811711da250449b80a3126624ec49e8035000a0bb44a2851b16ae0b7449f4027886a0a5c52c825b149a2a1c05d802701b203442f3862d0232188206cc24d126624e449682671269009e21a8a4d15fe009c11a8262817710d452681b904b502461a28435036a0244075816f0175021606886850cee194c34086430cf60c4411180851451024604880e3037a0dcc14b844704f605d431680d9096505d6476893702ea2502071c62504f6062c10b82a313d6038a0c5c373052e111c068894101a224dc4768175837624c449d893d00662d9c176851b08ba0b74252893f04222d5c4a24091812229640dd80488123296406888ed037a011c49c8435149a05d40da8297054e24dc048837b01460ba40c58943126a055c5a581bb1261038e07186cd0c6d06e60e08101002b009c00a81a6836f269417c89aa822f045c2f340d981b218b41e486268307060c51041af85fe0dfa0d5c9f514e60f2456a83dd04f608142f841a581ae21fa060c3bd05b2030403541a39582096c1dc81bd16e9056e11a815a833f2a1c1144191888e13ec109415d91e624744bf898f0c8226420adc19f0321045e31680d90e52189a07dc1cd00d503d625384b70079030607d83b2817314e444c4029801a00a2035cb0900d500fe05e803e807b28a407a8b40805300a442581170182085c0148079007a05ac153827b13ea14744e48545158e153201ec9f50a3a12bc28f84b703ae0a5c05c85450b3e0d541a9803d0f6a0a245578a8f04a102e64fa851d095e2724292844d0a3e12dc25384010efa1d9c23c854513e216ec2f987c501720a2454782510b45045e01485a8818300a42d48b1b002f005c0ae870e805303041f38079042e0ab413d817104e6045c1af8531052a151c0fd820302b6) (ReplayFast.packedGroup 6 0x236c1f5842507b223ac180800711ca238c28b801300ca0e2c0ce401991aa28f422a84c70066004446d81b3036a0fac21280c50742066c00c844f07b223ac00388e516a6238200cc3eb084a075c00c4053916a04cc470403f80660ff41ec8543089e25940cb845f10fe13941a980f28023032c0348011016201bc01f81bd037e232400088d502f600cc1bd80c311c6239c47088e9065a029415988cf011202cc595403f80de033a008c06900de06f40df88d30002232446a80a102fa00cc51e8455142a00fc00881d2807f2324469812500de0814213841f084a04a4060805d007e014a060c8d3024a01bc1028427019204f45438053919e014c517844a807f109c1fe8a87007d00464698427083e109446480c1021e004402e40cf82e20d12065c343002d030606088ce818f109c20f8425021e043402e89e1119d01a6213841f084a0ff403440c587a21b0447540c391c6239c35088e08183232408688d2804f0034013406b87921024140806b165902f62a98016807b13a40ac803c8173008c00b403d850200f2043caad010d02be5428b18815b064c04a4005800a0352043cadd13e60bf41428221098a12b4228829b053a180c4f280a70296021a051c8010ffe20240388805100e02161e48383049a10740098ad915262bb42598525156613fc2268a1f14f61b5417680ab010901c640387ff101220044028771080e106428e89c90a4a11342e686d5159e2b1c54982ef0156055c006807115de1cea04fc00d03421ffa04dc7c70133039439b402b805615da04bc02b08fd024601585da810300ac040408f8056286a046c02b02bd022e0158a12811300ac21c408780562a92042c02b147d020e015844280ff00ac243407d8056111203dc02b088101c60158a06805f00bc227406b819614ea015c06b083a147c00684b7005616fc5648598805712dc1ac8593159216f200ec3bd0242007401580c080d718041ac85e4808309e404a804100d501a6075802100b9019e0338069011602345af406f867a005a02ec8cd0855016e46280f50961016651489f10dc50156006854280a32a343a3404f801a1d5200fc279003d013614080c4807300cc19c8ab2806f029c0c140358c6e1b7c06b87148043034403c85e68027100c047839e8013028c53380330a2500064d18009134e00044d488f7010a0862004c9a511ee26a4009897d06ee00044d482ed009a0084009897d001224cc038805d028a049c03d4021802625f44d480a9001224cc00089ab02960dd409889a300020082009c9a9134a00044d188f7043211640528047002600dc4ab803512ea017401c815113560bfc53f403985da11aa01bc2ed002600dc00089a311ee086422a847708b202940238ab913560d244ba805d029a11aa01bc009126602cc05a805a8027268c000803708aa004a01bc3291346133455389a4806b030c5954009802e00241a1804e8013005c1b98001024a00244938139026e25f44ba8145134626a405481650043122422c8013843223da004c9a3024a000447b8a19135100064d48021002600d44be807d020e0004010803512fa00e40bb803700fe10d414b88d70026075c55e81e503c6267c02c8008806f0084009803512fa01f446b8001020e00d44be8013004200e447b80a5086a0a5c4d282ed009a079455e899703c2078c01b4039804200d44be8107000205e2010c9a505da004c01a897d027204d4499897511ee042c0188957004200e401a897d020e05444d58775066e031c0cf403991ee017447d4037933e2d2c4ce4021802600d44be813512ea04e449988f706f626ac0a8803100ba0a4c4d240139346249c1738039006e014402a8069134e0ad4163800d0042004c083859501da035c499405591ee0b9c01c803512fa01545b3851b08ae118c1ab809e80a323dc49384cb00a100de47b899f124e0244173846509ba138427c80370a06075c0ed8997135a26740c48b9103fa07444d383a10f51016e595895680ab0bc417789ad02d226aa01ac03511ed013e00680ea806b056402781b7134a043c4998b8b017a028408381010652268c01a84db13b1014622f88988003015449389a511ee00044d482ed012e2264017845708be118c272806f06ae0c22000c05511ee249c048800100aa249c4d482e1134e0d244ba80830112021c4d2805112fa03bc4cf82ed009a29fc19b8957029a187a028c92711ee26a4176809702b2034c027848909c2016c184809b05c201444ba405b86ee26a202ac001015a013c4d180ad12fa02bc4cf88f713522694176804d012e0224043803500aa115422f8459098e139402d83d9135a14bc1ea89a1074205243bb8b53133a0ec44d3405b935202b44be80af133e0bb402680970616269c1a4897500ba05145b4404f92fa013c47b4001800226940438089135226ac1ba897d019e249c04c80d9134e021c04489a906ea25f4067892700b623dc02380b1133e0bbc05c81d703be076c4cb899d172229444d683a107b2128c2818363079e138a05cc087011226a41ba897d019e249c47b80b909f103664d4837512fa02c44cf80870112033c49388f705de0ae417080d90a32118426382d081b326a4170808703ae077c0ed8997133a29441d082d301221372000c9ab0002249c47b802f13520bbc28d8099813226a2069c1591352134422c8917020e))) (q (q (ReplayFast.packedGroup 6 0xb041628a8d080214744e485050bae0604116802f0fea141c1328b80805f107429484c50a3a272455188210a4213b42e482fd014e052c2ef808a80230d6c35d8279001a0042016c015005a0d6442f402d883a147c27b8015094e13d45ac8325145200ae006874c803f0054016841d0a3e13dc007802b083a147c27b800f003e217c0c980dc805b005420e851f09ee003c016801f0326037442d808510a500b620e851f09ee003c015ca8d0326007e05e8048802b00544188835010a20b200ac079001e02f4007807904f2107428f84b7094e028c00a87c9111200f4027401580f200340078279083a147c00b80af0a52131428e89c90a4a113425b84f70baa29841728193002a02145b883df111e08141de81f103da025403981cb06d500562a187cd0062224a008c41d0a3e12dc25387bd0e8e1fcc01e885e801f007c20e851f094e13dc0068011001e13d436e83250e25003e00f800f002200a4395802300bd004600f802d00221cb401c86f48023007c20e8525089a00b4008802b08760f6a008c00f003e00a420e851f09ee0a5c5308011002900ae016802b003e107428f84a709ee00cc514802f007300ac0078029003e00b400a8401083a147c282851d070a0f142298a41163e0d7c1878b50806700b4007801f083a147c28284f7052e1be437a8a8d17022cbc43c402d801e02e4014402b801e00a4006801f0dc2021436d401f801e00a420e851f002e0c5c00f802b001a008c3a383c507861d7a015c41d0a3e0c5c02a401f883a147c18b8055001e0034014841d0a4a11341ee83db0156147c18b80170a0a13dc14b80230e8e01441d2812e801f003c58d802a801f00b4015841d0a521314292844d001e1cc400f820b053e02a41ef401f801a107428f84b70a52131400786f9044600e42538a29006613dc00f8ad3033206542c6873100f61494226808b007e010c1ed83050e19010e0068079083a147c25386f9145200cc2c68ad30332065427b801f00fa127404184810e6212dc09283c714ce047c529403f87ba023c1ef403984fe0a740a2826a803f0e1c1ca8325003d00ce066801e801f003c569841d0a52131428e89c90a3e12dc03c80310dee02143794031824a0a042748a230a562d045518521014e02dc5668483093a129453385c9041d003e018802b01b60e8434e8ad3032a106452b844b0a3e147429480a7094e12dc4e480590472037c29884b302960bf400786e30afa09a2007c087001e1bda018c401080e1ba2017c72d0e2e0c9427a402d8df60d6404f402b883a14a4262800d0a8600ac1ac875d014602642e586d880571b5c39c87350b961d3200fc71716361d7200ec121003a00b2007c4f3049a0a5c00782850972130c29b8b4f0b460a744f7842f023a070c0ac835f07820d3400b83f5076a10841bf401b803603a400d84070832147429489c9010e003459b401b849a003c1d08407017e09f4284800d1606106452b80df0a3e14740ac827909ee12dc25780f500c622fa00cc83f0f821e1c02d874a8003000400f401380021702008c389083a1494226824d0c520f0c5b8804502fe004c0558010802b1c94395871f010a1cb2008c46d093100264fa80ff0831001e14284010c0627c40cc840d0896018452b400380061474257851f094e004400381d7002a00243c785730145005600185290a3a272432485550cb227cc043802a800f004411b80030a3e129c00381250a52131428e89c9002a19242aa85b10cde18d432c89f3053612cc538814b040e0bf41a98096802b000c29484c50a3a12bc28f84a70012028c3c7840d0ae204244f840118f461a0c0a18882801714f433740098006147c25380f6800f179c0c389f10ad1000e4fa86788003000c00888c911ba002400383e907da0ff40e080cb11ce0f64475801b005e115422b847708c6002c00c88e90a5e09740348125000229ac09c80151196075c0364001884e107c212805d0206000200cc2ef0031000600083e907da233c13080b5021603e428588de801700bc22e84a508aa001c00488c9000600440e088e707b223ac00088dd008e0fa41f683fd0016234c106809103ae23a400a852f11be09745228ab7119d00be46488e716ce238200dc011084e107c21282970552135c29788e905de006422a849f1132015c10688cb0062075c288805c8033011c213841f084a143403f88d102aa290c467805d150e00c419480c28017082422e84a508aa239c46983d90122128447588e90a5e237a001c01111922374004800707fa150c00c81c10326000400583fd0022135c47388d30a86006c00180c703a6289c326401b87fa150c41180a30cb6207c06b84031395000e1fe8543049a00e4023808d00060a6400d853115a622da00dc89103a60584452833d11360c4421888c680330ff42a180111192237400480070382064c00080190017041c0058455142a014c51381ad083a27e40c2401987fa150c213841f084a006c02e80310d16113c00c86d3034a19fa00dc3fd008603b407580150272075c01788ca80331a2406b88928013004446d400791ce06ec00888c911ba001c4e088db11aa236401f800911d60e841e84007835200440da88db11aa28f422f84e5003200cc0ec88d9002e0dcc07988eb171a001c174801b11c900ce51e8457091a115426680330022236c22780330022) (ReplayFast.packedGroup 5 0x9cc13d800d0006009401b8359003a002427e4023803a0d64015401b80460d64051400984460884004401980360d64014400380060062012c003004900ee00181e68073000c0e94035800600d201bc003012500ce00187608063000c1d5402f800620ca016c0030e1500ae001874a8053000c42e402380061fda00fc0030bc10076001875a8037000c446401580061c52009c0030e5d00460018864801f000c44a400b80061f02004c0030ed5001e3e780038196001c00580070a12004c200800309b20022001c0110006004c00380a3001e09e43e386eb083a147c29480f5098a02ea007c011001a003c20e4011802e000c00385530a7d002600385ac8007000c003855f083a14a4262851d1392147c25b84a70006001c00887ff0026220c006800901350046003800311061c4400987c70446005c00a841d0046288c28f887d096e09b452e812d04f6296436240038022004c003801b0196000a00dc011002b005403b80168023005400b8013000e107428f801104e6008c52c844702e209ec10280f50fc61f7443c87de8023006c00880070ab1004600980150022107428f84a70a52131428e89c9096e002200dc0070a590056003853e80270034003809c8023001c284400f800e220c05187530d8a00ec3e3400980622892003c0070022003c06d83a10052075c00487a70f0a218c2ef87f508320a1428f851d0a5212cc29884b7095e131417e87bf172e283c41089c30a42051401b4009800e004401480090ede1fe43d58a8f0fe10026003801100f2003c06d83bd04f20e840eb80090f12101c20c851f0a3a14a427b84b7095e13143e188bf075a0e4a004c9f50a52131428e84af1392147c25b8007002201e400780db0052048c217853107820d7c0a780090ec620842908159040a0102004c0110052001c0918ad50802003c06d83a103ae021c45f8012800f0d640038011005203c4008802900e201e4004851f0a3a14a425b89c9098a0a6c10280150f2e006c449401580f2003c06d83bd0802013455189cf06be02b2003c01100f2005c092837300520d6403887650fa2101c20c851f0a3a129c2578007001a1cda008c01506b2004400e87bf010a1eea00ec0110f85004e00687348023003c00883bd003a004c00b401d8022005420e851f094e003c00f859706b2005c00e866b009600aa00ec27900020ef403381f902da1d3451480c9027a2aa40ad80750039007e00a83590022007c3fa80850fe1007e00783bd083a14a4262851d1392147c25b84f71546208429084ed009a0d7c0ac820507820e5c0a7819300820122008c015001e007c01683590022107428f84f709ea)) (q (ReplayFast.packedGroup 3 0x35c21f8038802b0a0400f8385078a056407a84c10a6a148428384330416102c0a5808105de0bd4568401386b20046012803b078a0044017400f803600ec104800f000a12a40cb802480230e1400883db15a2143c1718b2080230b94088400f801a008a004c3590029000e00184470061001e0088359001d001600383590015000e10b8205001a00dc0128003000a00cc0128009002a0b0c0164009870608fa002c025152e13dc28780050956037c3a88012800b151c3a885428007003400183430041000e21a817106fe00140018a58800b10d40028719088e084c1b6802680070cf421a800502e200e42a9800d006a) (ReplayFast.packedGroup 2 0x40018016800300c4003800d001e00040048005004609e400d803b00d600da000c0110032006c007803b005e00ac005802d050209e400084370026056407a8535165a00da009c2810039004600d800f0076009400880130056002c016828104f2005c1a98015003b18bc586811d0192)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15064 : (runProg 6 (evenMask 217) (s15064,get4 s15064 0) p15064).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  intro h23 h28 h30 h46 h64 h79 h84 h92 h93 h100 h102 h106 h108 h109 h116 h127
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u116 (R u108 (R u100 Z1852 100) 108) 116)
  have u98 := (R u116 (R u108 (R u100 Z1858 100) 108) 116)
  have u104 := (R u116 (R u108 (R u100 Z1861 100) 108) 116)
  have u68 := (R u116 (R u108 (R u100 Z1864 100) 108) 116)
  have u44 := (R u108 Z2242 108)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u100 (R u84 Z2702 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2708 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2711 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2712 84) 100) 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s15064 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5612 u106 106) u115 115),(R u1 Z4 1),(R u1 Z4 1)⟩,(R u71 Z1174 71),(R u57 Z3019 57),(R (R Z4583 u106 106) u124 124)⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R (R (R Z5777 u106 106) u114 114) u124 124),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,Z1557,Z3446,(R (R Z4892 u114 114) u124 124)⟩,⟨⟨(R Z541 u79 79),(R (R (R (R Z6843 u28 28) u68 68) u92 92) u104 104),(R Z541 u79 79),(R Z541 u79 79)⟩,(R u71 Z2019 71),Z3789,(R Z5246 u127 127)⟩,⟨⟨(R u1 Z819 1),(R (R Z7444 u28 28) u92 92),(R u1 Z819 1),(R u1 Z819 1)⟩,Z2507,(R Z4210 u102 102),(R (R Z5459 u102 102) u115 115)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5645 u115 115) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u57 Z1239 57),(R u126 Z3201 126),Z4734⟩,⟨⟨(R u7 Z339 7),(R (R Z5842 u114 114) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1634,Z3546,(R Z4950 u124 124)⟩,⟨⟨(R u109 Z632 109),Z6940,(R u109 Z632 109),(R u109 Z632 109)⟩,(R u46 Z2141 46),Z3860,(R (R Z5301 u114 114) u124 124)⟩,⟨⟨(R u84 Z892 84),(R (R Z7588 u28 28) u92 92),(R u84 Z892 84),(R u84 Z892 84)⟩,Z2719,(R Z4306 u124 124),(R (R Z5496 u114 114) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5732 u102 102) u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1322,Z3321,(R Z4796 u120 120)⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5868 u115 115) u124 124) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1720,Z3615,(R (R Z5011 u102 102) u127 127)⟩,⟨⟨(R Z703 u110 110),(R (R (R Z7132 u28 28) u92 92) u104 104),(R Z703 u110 110),(R Z703 u110 110)⟩,(R u108 (R u100 Z2277 100) 108),Z3974,(R Z5366 u102 102)⟩,⟨(R (R u84 (R Z1017 u68 68) 84) u92 92),Z2825,(R (R Z4384 u93 93) u106 106),(R (R (R Z5540 u93 93) u102 102) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5750 u102 102) u120 120) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R Z1391 u92 92),Z3372,(R Z4852 u102 102)⟩,⟨⟨Z477,(R (R (R Z6538 u28 28) u92 92) u98 98),Z477,Z477⟩,Z1928,Z3691,(R Z5207 u127 127)⟩,⟨⟨Z777,(R (R Z7251 u28 28) u92 92),Z777,Z777⟩,Z2408,Z4056,(R (R Z5415 u120 120) u124 124)⟩,⟨Z1112,(R u57 Z2939 57),(R (R Z4545 u102 102) u124 124),(R (R (R Z5575 u93 93) u114 114) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5616 u106 106) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,Z1197,(R u57 Z3029 57),(R Z4668 u124 124)⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5782 u106 106) u115 115) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1566,Z3471,(R (R Z4902 u120 120) u127 127)⟩,⟨⟨Z547,Z6902,Z547,Z547⟩,(R Z2052 u36 36),Z3806,(R (R Z5265 u102 102) u120 120)⟩,⟨⟨(R u65 Z843 65),(R (R (R Z7448 u28 28) u92 92) u104 104),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u57 Z2518 57),(R Z4246 u124 124),(R (R Z5463 u102 102) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5710 u102 102) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u57 Z1250 57),(R u126 Z3208 126),(R Z4748 u120 120)⟩,⟨⟨(R u7 Z343 7),(R (R Z5853 u114 114) u115 115),(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1654 u92 92),Z3566,(R Z4960 u114 114)⟩,⟨⟨Z654,(R Z7001 u98 98),Z654,Z654⟩,Z2189,Z3864,(R (R Z5306 u115 115) u127 127)⟩,⟨⟨Z917,(R (R (R Z7592 u28 28) u92 92) u104 104),Z917,Z917⟩,Z2746,(R Z4326 u102 102),(R (R Z5508 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5736 u102 102) u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1339,Z3327,(R Z4807 u114 114)⟩,⟨⟨Z440,(R (R (R Z5990 u28 28) u68 68) u92 92),Z440,Z440⟩,Z1782,Z3635,(R Z5017 u106 106)⟩,⟨⟨(R u7 Z713 7),(R (R Z7178 u28 28) u92 92),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u109 Z2336 109),(R Z3994 u93 93),(R (R Z5370 u102 102) u120 120)⟩,⟨(R Z1046 u23 23),Z2830,(R (R Z4418 u93 93) u127 127),(R (R (R Z5546 u93 93) u106 106) u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5756 u106 106) u115 115),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R (R Z1469 u30 30) u61 61),Z3384,(R (R Z4857 u102 102) u124 124)⟩,⟨⟨(R Z488 u106 106),(R (R Z6558 u28 28) u92 92),(R Z488 u106 106),(R Z488 u106 106)⟩,Z1977,Z3713,(R Z5221 u127 127)⟩,⟨⟨Z784,Z7259,Z784,Z784⟩,(R u109 Z2428 109),(R Z4080 u102 102),(R (R Z5425 u93 93) u114 114)⟩,⟨Z1123,(R u121 Z2949 121),(R Z4553 u106 106),(R (R (R Z5586 u93 93) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5624 u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1207 u20 20) u23 23),(R u57 Z3034 57),(R (R Z4684 u114 114) u120 120)⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5786 u106 106) u120 120) u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,(R (R (R Z1603 u79 79) u93 93) u127 127),Z3498,(R Z4926 u102 102)⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z6910 u99 99),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R u57 Z2086 57),Z3829,(R (R Z5271 u106 106) u114 114)⟩,⟨⟨Z859,Z7460,Z859,Z859⟩,(R u121 Z2551 121),(R Z4270 u102 102),(R (R Z5468 u106 106) u115 115)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5714 u102 102) u106 106) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u121 Z1270 121),(R (R Z3234 u61 61) u64 64),(R Z4770 u93 93)⟩,⟨⟨(R u71 Z368 71),(R (R Z5858 u114 114) u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1658 u92 92),Z3574,(R Z4981 u106 106)⟩,⟨⟨(R u46 Z665 46),(R (R Z7085 u28 28) u92 92),(R u46 Z665 46),(R u46 Z665 46)⟩,(R Z2213 u44 44),Z3880,(R (R Z5311 u120 120) u127 127)⟩,⟨⟨(R (R Z942 u20 20) u23 23),(R (R Z7651 u28 28) u92 92),(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,Z2761,Z4334,(R Z5517 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z5742 u102 102) u114 114) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1363 u28 28),Z3339,(R (R Z4823 u93 93) u120 120)⟩,⟨⟨Z453,(R (R Z6254 u28 28) u92 92),Z453,Z453⟩,(R Z1893 u45 45),Z3645,(R Z5036 u114 114)⟩,⟨⟨(R u7 Z720 7),Z7196,(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R (R u109 Z2346 109) u110 110) u125 125),(R Z4012 u106 106),(R Z5375 u106 106)⟩,⟨Z1072,(R (R (R Z2872 u115 115) u120 120) u127 127),Z4434,(R (R (R Z5550 u93 93) u106 106) u127 127)⟩⟩,⟨⟨⟨Z270,(R (R Z5769 u106 106) u115 115),Z270,Z270⟩,(R u126 Z1541 126),Z3390,(R (R Z4863 u106 106) u115 115)⟩,⟨⟨(R Z492 u106 106),(R (R (R Z6783 u28 28) u68 68) u92 92),(R Z492 u106 106),(R Z492 u106 106)⟩,(R u7 Z1987 7),Z3756,(R (R Z5229 u93 93) u114 114)⟩,⟨⟨Z800,(R Z7302 u104 104),Z800,Z800⟩,(R (R Z2452 u79 79) u127 127),(R Z4084 u106 106),(R Z5433 u106 106)⟩,⟨Z1128,(R u121 Z2956 121),(R Z4562 u106 106),(R (R Z5603 u102 102) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5640 u114 114) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1222,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z4706 u115 115) u127 127)⟩,⟨⟨(R u7 Z335 7),(R (R Z5810 u115 115) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1614,Z3519,Z4945⟩,⟨⟨(R u108 Z579 108),Z6933,(R u108 Z579 108),(R u108 Z579 108)⟩,(R u121 (R u109 Z2121 109) 121),Z3841,(R Z5292 u114 114)⟩,⟨⟨Z884,(R (R Z7502 u28 28) u92 92),Z884,Z884⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z4275 u106 106),(R Z5475 u114 114)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5720 u102 102) u115 115),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1296,Z3317,(R Z4788 u102 102)⟩,⟨⟨(R u1 Z396 1),(R (R Z5863 u115 115) u120 120),(R u1 Z396 1),(R u1 Z396 1)⟩,(R u1 Z1672 1),Z3593,(R (R Z5007 u102 102) u115 115)⟩,⟨⟨Z689,(R (R Z7128 u28 28) u92 92),Z689,Z689⟩,(R u108 Z2225 108),Z3885,(R Z5341 u102 102)⟩,⟨⟨(R u84 Z997 84),(R (R (R Z7736 u28 28) u92 92) u104 104),(R u84 Z997 84),(R u84 Z997 84)⟩,(R Z2770 u125 125),(R Z4364 u124 124),(R (R (R Z5536 u93 93) u102 102) u114 114)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R (R Z5746 u102 102) u115 115) u127 127),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,Z1386,Z3353,(R Z4832 u114 114)⟩,⟨⟨Z459,(R (R Z6454 u28 28) u92 92),Z459,Z459⟩,(R u109 Z1914 109),Z3661,(R Z5198 u106 106)⟩,⟨⟨Z758,(R (R Z7228 u28 28) u92 92),Z758,Z758⟩,(R u62 (R u46 Z2365 46) 62),(R Z4030 u115 115),(R (R Z5379 u106 106) u120 120)⟩,⟨Z1077,Z2888,(R Z4526 u102 102),(R (R Z5569 u93 93) u120 120)⟩⟩,⟨⟨⟨(R Z295 u102 102),(R (R Z5773 u106 106) u127 127),(R Z295 u102 102),(R Z295 u102 102)⟩,(R u126 Z1546 126),Z3425,(R (R Z4867 u106 106) u127 127)⟩,⟨⟨Z514,(R (R (R Z6839 u28 28) u68 68) u92 92),Z514,Z514⟩,(R u7 Z1995 7),Z3778,(R (R Z5234 u93 93) u127 127)⟩,⟨⟨(R Z806 u79 79),(R (R Z7356 u28 28) u92 92),(R Z806 u79 79),(R Z806 u79 79)⟩,(R u108 Z2486 108),(R Z4116 u124 124),(R (R Z5454 u102 102) u106 106)⟩,⟨(R u71 Z1167 71),(R u121 Z2963 121),(R (R Z4570 u106 106) u115 115),(R (R Z5607 u102 102) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5613 u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u71 Z1175 71),(R u57 Z3020 57),(R (R Z4584 u106 106) u124 124)⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5778 u106 106) u114 114) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,Z1559,Z3447,(R (R Z4893 u114 114) u127 127)⟩,⟨⟨(R Z544 u79 79),(R (R (R Z6845 u28 28) u68 68) u92 92),(R Z544 u79 79),(R Z544 u79 79)⟩,(R u71 Z2023 71),Z3801,(R (R Z5258 u102 102) u106 106)⟩,⟨⟨(R u1 Z823 1),(R (R (R Z7445 u28 28) u92 92) u98 98),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u57 Z2509 57),Z4218,(R Z5460 u102 102)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5650 u120 120) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u57 Z1242 57),(R u126 Z3203 126),(R Z4740 u102 102)⟩,⟨⟨(R u7 Z340 7),(R Z5847 u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1640,Z3547,(R Z4951 u127 127)⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R Z6941 u104 104),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,(R u46 Z2143 46),Z3861,(R (R Z5302 u114 114) u127 127)⟩,⟨⟨(R u84 Z901 84),(R (R (R Z7589 u28 28) u92 92) u98 98),(R u84 Z901 84),(R u84 Z901 84)⟩,(R (R Z2740 u54 54) u61 61),(R Z4308 u124 124),(R (R Z5498 u114 114) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5733 u102 102) u115 115),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1336 u92 92),Z3323,(R Z4797 u124 124)⟩,⟨⟨(R u65 Z424 65),(R (R Z5869 u120 120) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1729,Z3616,(R Z5014 u106 106)⟩,⟨⟨(R Z704 u110 110),(R (R Z7134 u28 28) u92 92),(R Z704 u110 110),(R Z704 u110 110)⟩,(R u108 (R u100 Z2286 100) 108),Z3982,(R (R Z5367 u102 102) u114 114)⟩,⟨Z1023,Z2826,(R Z4386 u93 93),(R (R (R Z5541 u93 93) u102 102) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5751 u102 102) u120 120) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R Z1392 u92 92),Z3373,(R (R Z4853 u102 102) u114 114)⟩,⟨⟨Z478,(R (R (R Z6542 u28 28) u92 92) u99 99),Z478,Z478⟩,(R u46 Z1929 46),Z3694,(R Z5208 u93 93)⟩,⟨⟨Z779,(R (R (R Z7252 u28 28) u92 92) u104 104),Z779,Z779⟩,Z2411,Z4058,(R (R Z5420 u93 93) u102 102)⟩,⟨Z1118,(R u57 Z2946 57),(R (R Z4546 u102 102) u124 124),(R (R (R Z5576 u93 93) u114 114) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5620 u115 115),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1202,(R u57 Z3030 57),(R (R Z4674 u114 114) u115 115)⟩,⟨⟨(R u71 Z325 71),(R (R Z5783 u106 106) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,(R Z1574 u23 23),Z3472,(R (R Z4903 u124 124) u127 127)⟩,⟨⟨Z548,Z6904,Z548,Z548⟩,(R Z2053 u36 36),Z3823,(R (R Z5266 u102 102) u124 124)⟩,⟨⟨(R u65 Z849 65),(R (R Z7450 u28 28) u92 92),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u57 Z2522 57),(R Z4248 u124 124),(R Z5464 u106 106)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5711 u102 102) u106 106) u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u57 Z1251 57),(R u126 (R (R Z3210 u110 110) u125 125) 126),(R Z4749 u124 124)⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5854 u114 114) u115 115) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1655 u92 92),Z3568,(R (R Z4968 u93 93) u102 102)⟩,⟨⟨Z657,(R (R Z7043 u28 28) u92 92),Z657,Z657⟩,Z2204,Z3866,(R Z5307 u120 120)⟩,⟨⟨Z932,(R (R Z7594 u28 28) u92 92),Z932,Z932⟩,Z2751,(R Z4327 u102 102),(R (R Z5510 u93 93) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5737 u102 102) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1340 u92 92),Z3333,(R Z4808 u115 115)⟩,⟨⟨Z443,(R (R Z6062 u28 28) u92 92),Z443,Z443⟩,(R Z1787 u36 36),Z3641,(R (R Z5018 u106 106) u120 120)⟩,⟨⟨(R u7 Z714 7),Z7179,(R u7 Z714 7),(R u7 Z714 7)⟩,(R (R (R u109 Z2342 109) u110 110) u125 125),(R Z4005 u102 102),(R (R Z5371 u102 102) u124 124)⟩,⟨Z1053,Z2836,(R Z4426 u102 102),(R (R Z5547 u93 93) u106 106)⟩⟩,⟨⟨⟨Z267,(R Z5757 u106 106),Z267,Z267⟩,(R (R Z1470 u30 30) u61 61),Z3385,(R (R Z4858 u102 102) u127 127)⟩,⟨⟨(R Z489 u106 106),(R (R Z6566 u28 28) u92 92),(R Z489 u106 106),(R Z489 u106 106)⟩,(R u7 Z1981 7),Z3716,(R Z5222 u93 93)⟩,⟨⟨Z796,(R Z7260 u104 104),Z796,Z796⟩,(R u109 Z2429 109),(R Z4081 u106 106),(R (R Z5429 u93 93) u124 124)⟩,⟨Z1124,(R u121 Z2951 121),(R Z4554 u106 106),(R (R Z5598 u102 102) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5635 u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1210,(R u121 Z3060 121),(R (R Z4686 u114 114) u124 124)⟩,⟨⟨(R u71 Z332 71),(R (R (R Z5787 u106 106) u120 120) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R Z1604 u79 79) u127 127),Z3500,(R Z4927 u106 106)⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z6916,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R u57 Z2097 57),Z3830,(R (R Z5274 u106 106) u120 120)⟩,⟨⟨Z864,Z7478,Z864,Z864⟩,(R (R Z2556 u114 114) u115 115),(R Z4271 u102 102),(R Z5469 u106 106)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5715 u102 102) u106 106) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u121 Z1271 121),(R (R Z3235 u61 61) u64 64),(R Z4774 u106 106)⟩,⟨⟨Z387,(R (R Z5859 u114 114) u127 127),Z387,Z387⟩,(R u1 Z1663 1),Z3579,(R (R Z5002 u102 102) u106 106)⟩,⟨⟨Z679,(R (R Z7097 u28 28) u92 92),Z679,Z679⟩,(R u108 Z2219 108),Z3881,(R Z5316 u102 102)⟩,⟨⟨(R u84 Z945 84),(R (R (R Z7733 u28 28) u92 92) u98 98),(R u84 Z945 84),(R u84 Z945 84)⟩,(R Z2766 u125 125),(R Z4346 u114 114),(R (R Z5519 u93 93) u124 124)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5743 u102 102) u115 115),(R Z162 u20 20),(R Z162 u20 20)⟩,(R Z1364 u28 28),Z3341,(R (R Z4824 u93 93) u124 124)⟩,⟨⟨Z454,(R (R Z6310 u28 28) u92 92),Z454,Z454⟩,Z1894,Z3647,Z5038⟩,⟨⟨(R u7 Z722 7),(R Z7197 u104 104),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u62 (R u46 Z2360 46) 62),Z4014,(R (R Z5376 u106 106) u114 114)⟩,⟨(R Z1073 u93 93),(R (R (R Z2873 u115 115) u120 120) u127 127),(R (R Z4514 u102 102) u106 106),(R (R Z5558 u93 93) u127 127)⟩⟩,⟨⟨⟨Z287,(R Z5770 u106 106),Z287,Z287⟩,(R u126 Z1542 126),Z3413,(R Z4864 u106 106)⟩,⟨⟨Z497,(R Z6784 u68 68),Z497,Z497⟩,(R u7 Z1990 7),Z3763,(R (R Z5230 u93 93) u115 115)⟩,⟨⟨Z803,(R (R Z7310 u28 28) u92 92),Z803,Z803⟩,Z2454,Z4086,Z5434⟩,⟨(R u71 Z1158 71),(R u121 Z2957 121),(R Z4563 u106 106),(R Z5604 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5642 u114 114) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u84 Z1225 84),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z4711 u120 120)⟩,⟨⟨(R u7 Z336 7),(R (R Z5814 u120 120) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z3521,(R Z4946 u114 114)⟩,⟨⟨(R (R Z593 u68 68) u92 92),(R (R Z6936 u28 28) u92 92),(R (R Z593 u68 68) u92 92),(R (R Z593 u68 68) u92 92)⟩,(R u121 Z2123 121),Z3854,(R Z5295 u120 120)⟩,⟨⟨(R Z885 u20 20),(R (R Z7522 u28 28) u92 92),(R Z885 u20 20),(R Z885 u20 20)⟩,Z2632,Z4278,(R Z5480 u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5721 u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z3318,(R Z4789 u106 106)⟩,⟨⟨(R u1 Z402 1),(R (R Z5864 u115 115) u124 124),(R u1 Z402 1),(R u1 Z402 1)⟩,(R u65 Z1703 65),Z3609,(R Z5008 u102 102)⟩,⟨⟨Z692,(R (R (R Z7129 u28 28) u92 92) u98 98),Z692,Z692⟩,(R Z2241 u99 99),Z3886,(R Z5342 u106 106)⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),(R (R Z7740 u28 28) u92 92),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,(R Z2771 u125 125),(R Z4366 u127 127),(R (R (R Z5537 u93 93) u102 102) u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5747 u102 102) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R Z1388 u92 92),Z3355,(R Z4835 u120 120)⟩,⟨⟨Z462,(R (R Z6494 u28 28) u92 92),Z462,Z462⟩,(R Z1920 u102 102),Z3663,(R Z5203 u115 115)⟩,⟨⟨Z764,(R (R Z7248 u28 28) u92 92),Z764,Z764⟩,(R u62 (R u46 Z2367 46) 62),(R Z4038 u120 120),(R (R Z5380 u106 106) u124 124)⟩,⟨Z1079,(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4528 u102 102),(R (R (R Z5572 u93 93) u114 114) u115 115)⟩⟩,⟨⟨⟨(R Z296 u102 102),(R (R (R Z5774 u106 106) u114 114) u115 115),(R Z296 u102 102),(R Z296 u102 102)⟩,Z1553,Z3428,(R Z4874 u124 124)⟩,⟨⟨Z515,(R (R (R (R Z6840 u28 28) u68 68) u92 92) u98 98),Z515,Z515⟩,(R u7 Z1996 7),Z3780,(R Z5236 u102 102)⟩,⟨⟨(R Z809 u79 79),(R (R Z7401 u28 28) u92 92),(R Z809 u79 79),(R Z809 u79 79)⟩,(R u108 Z2487 108),(R Z4120 u127 127),(R Z5455 u102 102)⟩,⟨(R u71 Z1169 71),(R (R u121 Z2964 121) u125 125),(R (R Z4571 u106 106) u115 115),(R Z5608 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5614 u106 106) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1182,(R u57 Z3021 57),(R (R Z4586 u106 106) u127 127)⟩,⟨⟨(R u71 Z319 71),(R (R Z5779 u106 106) u115 115),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1560,Z3469,(R (R Z4896 u115 115) u124 124)⟩,⟨⟨(R Z545 u79 79),(R (R (R Z6847 u28 28) u68 68) u92 92),(R Z545 u79 79),(R Z545 u79 79)⟩,Z2033,Z3803,(R Z5261 u102 102)⟩,⟨⟨(R u1 Z825 1),(R (R (R Z7446 u28 28) u92 92) u99 99),(R u1 Z825 1),(R u1 Z825 1)⟩,(R u57 Z2512 57),Z4239,(R (R Z5461 u102 102) u120 120)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5652 u124 124) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u57 Z1245 57),(R u126 Z3204 126),(R Z4745 u114 114)⟩,⟨⟨(R u7 Z341 7),(R (R Z5850 u120 120) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1652,Z3550,(R Z4955 u102 102)⟩,⟨⟨Z652,Z6945,Z652,Z652⟩,(R u46 Z2154 46),Z3862,(R Z5303 u115 115)⟩,⟨⟨(R u84 Z904 84),(R (R (R Z7590 u28 28) u92 92) u99 99),(R u84 Z904 84),(R u84 Z904 84)⟩,(R (R Z2741 u54 54) u61 61),(R Z4314 u93 93),(R (R Z5502 u115 115) u127 127)⟩⟩,⟨⟨⟨Z88,(R Z5734 u102 102),Z88,Z88⟩,(R Z1337 u92 92),Z3325,(R Z4798 u127 127)⟩,⟨⟨(R u65 Z427 65),(R (R Z5871 u124 124) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1732,Z3619,(R (R Z5015 u106 106) u114 114)⟩,⟨⟨(R u7 Z707 7),(R (R Z7136 u28 28) u92 92),(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R u108 (R Z2291 u106 106) 108) u124 124),Z3986,(R (R Z5368 u102 102) u115 115)⟩,⟨Z1032,Z2827,(R Z4396 u93 93),(R (R Z5544 u93 93) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5752 u102 102) u124 124) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1458,Z3375,(R (R Z4854 u102 102) u115 115)⟩,⟨⟨Z483,(R (R Z6546 u28 28) u92 92),Z483,Z483⟩,(R u46 Z1935 46),Z3696,Z5209⟩,⟨⟨Z780,(R (R Z7254 u28 28) u92 92),Z780,Z780⟩,Z2420,Z4060,(R (R Z5421 u93 93) u106 106)⟩,⟨Z1119,(R u57 Z2947 57),(R (R Z4547 u102 102) u124 124),(R (R Z5577 u93 93) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5621,(R u1 Z17 1),(R u1 Z17 1)⟩,(R (R Z1203 u20 20) u23 23),(R u57 Z3031 57),(R (R Z4682 u114 114) u120 120)⟩,⟨⟨(R u71 Z326 71),(R (R Z5784 u106 106) u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,(R (R Z1600 u79 79) u93 93),Z3489,Z4921⟩,⟨⟨Z551,(R (R Z6907 u28 28) u92 92),Z551,Z551⟩,(R Z2055 u36 36),Z3824,(R (R Z5267 u102 102) u127 127)⟩,⟨⟨(R u65 Z854 65),(R (R Z7452 u28 28) u92 92),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u57 Z2524 57),(R Z4249 u127 127),(R Z5466 u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5712 u102 102) u106 106) u115 115),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u57 Z1254 57),(R (R Z3232 u61 61) u64 64),(R Z4750 u127 127)⟩,⟨⟨(R u71 Z362 71),(R (R (R Z5856 u114 114) u115 115) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1656,Z3570,(R (R Z4969 u93 93) u106 106)⟩,⟨⟨(R u46 Z659 46),(R (R Z7058 u28 28) u92 92),(R u46 Z659 46),(R u46 Z659 46)⟩,Z2207,Z3868,(R Z5309 u127 127)⟩,⟨⟨(R (R Z938 u20 20) u23 23),(R (R Z7596 u28 28) u92 92),(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,Z2755,(R Z4330 u106 106),(R (R Z5511 u93 93) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5738 u102 102) u114 114) u115 115),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1341,Z3335,(R Z4810 u120 120)⟩,⟨⟨Z450,(R (R Z6130 u28 28) u92 92),Z450,Z450⟩,(R Z1788 u36 36),Z3642,(R (R Z5019 u106 106) u124 124)⟩,⟨⟨(R u7 Z716 7),(R (R Z7192 u28 28) u92 92),(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R (R u109 Z2344 109) u110 110) u125 125),(R Z4006 u102 102),(R (R Z5372 u102 102) u127 127)⟩,⟨Z1056,Z2837,(R Z4429 u106 106),(R (R (R Z5548 u93 93) u106 106) u120 120)⟩⟩,⟨⟨⟨Z268,(R (R Z5758 u106 106) u120 120),Z268,Z268⟩,(R (R Z1472 u30 30) u61 61),Z3386,(R Z4859 u106 106)⟩,⟨⟨(R Z490 u106 106),(R (R (R Z6738 u28 28) u68 68) u92 92),(R Z490 u106 106),(R Z490 u106 106)⟩,(R u7 Z1984 7),Z3722,(R (R Z5225 u93 93) u106 106)⟩,⟨⟨Z797,(R (R Z7297 u28 28) u92 92),Z797,Z797⟩,Z2432,(R Z4082 u106 106),(R (R Z5430 u93 93) u127 127)⟩,⟨Z1125,(R u121 Z2953 121),(R Z4555 u106 106),(R Z5601 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5638 u114 114) u115 115),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u84 Z1213 84),(R (R (R Z3069 u115 115) u124 124) u127 127),(R (R Z4688 u114 114) u124 124)⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R (R Z5788 u106 106) u124 124) u127 127),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,(R (R (R Z1605 u79 79) u93 93) u127 127),Z3501,(R Z4941 u102 102)⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z6917,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R u57 Z2099 57),Z3833,(R (R Z5275 u106 106) u124 124)⟩,⟨⟨Z873,(R Z7482 u104 104),Z873,Z873⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z4272 u102 102),(R (R Z5470 u106 106) u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5716 u102 102) u106 106) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u121 Z1276 121),(R u126 Z3306 126),(R Z4778 u114 114)⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5860 u114 114) u120 120) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u1 Z1666 1),Z3589,(R Z5005 u102 102)⟩,⟨⟨Z680,(R (R Z7108 u28 28) u92 92),Z680,Z680⟩,(R u108 Z2221 108),Z3882,(R (R Z5329 u93 93) u102 102)⟩,⟨⟨(R u84 Z948 84),(R (R (R Z7734 u28 28) u92 92) u99 99),(R u84 Z948 84),(R u84 Z948 84)⟩,(R Z2767 u125 125),(R Z4350 u115 115),(R (R (R Z5532 u93 93) u102 102) u106 106)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R (R Z5744 u102 102) u115 115) u120 120),(R Z163 u36 36),(R Z163 u36 36)⟩,(R Z1365 u28 28),Z3351,(R (R Z4825 u93 93) u127 127)⟩,⟨⟨Z455,(R (R Z6362 u28 28) u92 92),Z455,Z455⟩,(R u109 Z1908 109),Z3649,(R Z5040 u124 124)⟩,⟨⟨(R u7 Z723 7),(R (R Z7205 u28 28) u92 92),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u62 (R u46 Z2362 46) 62),(R Z4025 u114 114),(R (R Z5377 u106 106) u115 115)⟩,⟨(R Z1074 u93 93),(R (R Z2874 u115 115) u120 120),(R (R Z4516 u102 102) u106 106),(R (R Z5566 u93 93) u114 114)⟩⟩,⟨⟨⟨Z290,(R (R Z5771 u106 106) u120 120),Z290,Z290⟩,(R u126 Z1544 126),Z3417,(R (R Z4865 u106 106) u120 120)⟩,⟨⟨Z500,(R (R (R Z6796 u28 28) u68 68) u92 92),Z500,Z500⟩,(R u7 Z1992 7),Z3775,(R Z5231 u93 93)⟩,⟨⟨Z804,(R (R Z7322 u28 28) u92 92),Z804,Z804⟩,Z2463,(R Z4100 u114 114),(R Z5437 u114 114)⟩,⟨(R u71 Z1163 71),(R u121 Z2961 121),(R Z4564 u106 106),(R (R Z5605 u102 102) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5643 u115 115),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1232 u120 120),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R Z4730 u124 124) u127 127)⟩,⟨⟨(R u7 Z337 7),(R (R Z5840 u114 114) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z3524,(R Z4947 u115 115)⟩,⟨⟨Z599,Z6937,Z599,Z599⟩,(R u121 (R u109 Z2126 109) 121),Z3858,(R (R Z5298 u114 114) u115 115)⟩,⟨⟨(R Z887 u20 20),(R (R Z7568 u28 28) u92 92),(R Z887 u20 20),(R Z887 u20 20)⟩,(R Z2634 u52 52),(R Z4290 u114 114),(R Z5491 u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5722 u102 102) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z3319,(R Z4793 u114 114)⟩,⟨⟨(R u65 Z415 65),(R (R Z5865 u115 115) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u65 Z1704 65),Z3613,(R (R Z5009 u102 102) u120 120)⟩,⟨⟨(R Z701 u110 110),(R (R (R Z7130 u28 28) u92 92) u99 99),(R Z701 u110 110),(R Z701 u110 110)⟩,(R u108 (R u100 Z2273 100) 108),Z3915,(R (R Z5363 u102 102) u106 106)⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),(R (R (R Z7748 u28 28) u92 92) u99 99),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,(R u126 Z2807 126),(R (R Z4379 u93 93) u102 102),(R (R Z5538 u93 93) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5748 u102 102) u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R Z1389 u92 92),Z3357,(R (R Z4849 u102 102) u106 106)⟩,⟨⟨Z465,(R Z6514 u104 104),Z465,Z465⟩,Z1925,Z3665,(R Z5205 u120 120)⟩,⟨⟨Z770,(R (R (R Z7249 u28 28) u92 92) u98 98),Z770,Z770⟩,(R u62 (R u46 Z2368 46) 62),(R Z4042 u124 124),(R (R Z5381 u106 106) u127 127)⟩,⟨Z1082,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z4535 u102 102) u115 115),(R (R Z5573 u93 93) u114 114)⟩⟩,⟨⟨⟨(R Z297 u102 102),(R (R Z5775 u106 106) u114 114),(R Z297 u102 102),(R Z297 u102 102)⟩,Z1554,Z3437,(R (R Z4889 u114 114) u115 115)⟩,⟨⟨Z529,(R (R (R (R Z6841 u28 28) u68 68) u92 92) u99 99),Z529,Z529⟩,(R u7 Z1997 7),Z3783,(R Z5237 u106 106)⟩,⟨⟨(R u1 Z814 1),(R (R Z7413 u28 28) u92 92),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u108 Z2499 108),Z4193,(R Z5457 u102 102)⟩,⟨(R u71 Z1171 71),(R u126 (R u121 Z2998 121) 126),(R (R Z4579 u106 106) u120 120),(R Z5610 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5615 u106 106) u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1196,(R u57 Z3022 57),(R Z4614 u124 124)⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5781 u106 106) u115 115) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1565,Z3470,(R (R Z4901 u120 120) u124 124)⟩,⟨⟨Z546,(R (R Z6891 u28 28) u92 92),Z546,Z546⟩,Z2044,Z3805,(R (R Z5262 u102 102) u114 114)⟩,⟨⟨(R u1 Z828 1),(R (R Z7447 u28 28) u92 92),(R u1 Z828 1),(R u1 Z828 1)⟩,(R u57 Z2515 57),(R Z4242 u120 120),(R (R Z5462 u102 102) u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5708 u102 102) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u57 Z1248 57),(R u126 Z3206 126),(R Z4746 u115 115)⟩,⟨⟨(R u7 Z342 7),(R (R Z5851 u120 120) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1653 u92 92),Z3564,(R Z4956 u106 106)⟩,⟨⟨Z653,(R (R Z6961 u28 28) u92 92),Z653,Z653⟩,(R (R Z2160 u44 44) u58 58),Z3863,(R (R Z5304 u115 115) u120 120)⟩,⟨⟨(R Z915 u114 114),(R (R Z7591 u28 28) u92 92),(R Z915 u114 114),(R Z915 u114 114)⟩,(R (R Z2744 u54 54) u61 61),(R Z4325 u102 102),(R (R Z5507 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5735 u102 102) u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1338 u92 92),Z3326,(R Z4802 u102 102)⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5872 u120 120) u124 124) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1734 u36 36),Z3620,(R (R Z5016 u106 106) u115 115)⟩,⟨⟨(R u7 Z710 7),Z7173,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u109 Z2334 109),Z3990,(R Z5369 u102 102)⟩,⟨(R Z1044 u23 23),Z2828,(R (R Z4414 u93 93) u124 124),(R (R (R Z5545 u93 93) u106 106) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5755 u106 106) u114 114),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1461,Z3382,(R Z4855 u102 102)⟩,⟨⟨Z487,(R (R (R Z6550 u28 28) u92 92) u104 104),Z487,Z487⟩,Z1937,Z3706,(R Z5212 u106 106)⟩,⟨⟨Z781,(R (R Z7256 u28 28) u92 92),Z781,Z781⟩,(R Z2423 u45 45),(R Z4068 u93 93),(R Z5424 u93 93)⟩,⟨Z1121,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4548 u102 102) u124 124),(R (R (R Z5579 u93 93) u115 115) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5622 u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,(R (R Z1205 u20 20) u23 23),(R u57 Z3032 57),(R (R Z4683 u114 114) u120 120)⟩,⟨⟨(R u71 Z328 71),(R (R Z5785 u106 106) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R (R Z1602 u79 79) u93 93) u127 127),Z3495,Z4922⟩,⟨⟨Z557,Z6908,Z557,Z557⟩,Z2083,Z3827,(R Z5270 u106 106)⟩,⟨⟨(R u65 Z856 65),(R Z7454 u99 99),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u121 Z2550 121),Z4254,(R (R Z5467 u106 106) u114 114)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5713 u102 102) u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u121 Z1265 121),(R (R Z3233 u61 61) u64 64),Z4768⟩,⟨⟨(R u71 Z363 71),(R (R Z5857 u114 114) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1657 u92 92),Z3572,(R Z4980 u102 102)⟩,⟨⟨Z663,(R (R Z7072 u28 28) u92 92),Z663,Z663⟩,(R Z2212 u44 44),Z3875,(R (R Z5310 u120 120) u124 124)⟩,⟨⟨(R (R Z940 u20 20) u23 23),(R (R (R Z7645 u28 28) u92 92) u99 99),(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,Z2758,(R Z4332 u106 106),(R (R Z5515 u93 93) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z5741 u102 102) u114 114) u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1358,Z3337,(R (R Z4820 u93 93) u114 114)⟩,⟨⟨Z452,(R (R Z6194 u28 28) u92 92),Z452,Z452⟩,Z1871,Z3644,(R (R Z5020 u106 106) u127 127)⟩,⟨⟨(R u7 Z719 7),Z7193,(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R (R u109 Z2345 109) u110 110) u125 125),(R Z4010 u106 106),(R Z5373 u106 106)⟩,⟨(R Z1070 u93 93),(R Z2849 u23 23),(R Z4430 u106 106),(R (R (R Z5549 u93 93) u106 106) u124 124)⟩⟩,⟨⟨⟨Z269,(R (R Z5768 u106 106) u114 114),Z269,Z269⟩,(R u126 Z1539 126),Z3388,(R (R Z4862 u106 106) u114 114)⟩,⟨⟨(R Z491 u106 106),(R (R (R Z6754 u28 28) u68 68) u92 92),(R Z491 u106 106),(R Z491 u106 106)⟩,(R u7 Z1986 7),Z3754,(R Z5228 u93 93)⟩,⟨⟨Z798,Z7298,Z798,Z798⟩,(R u109 Z2438 109),(R Z4083 u106 106),(R Z5432 u102 102)⟩,⟨Z1126,(R u121 Z2955 121),(R Z4556 u106 106),(R (R Z5602 u102 102) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5639 u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u84 Z1219 84),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R Z4690 u114 114) u127 127)⟩,⟨⟨Z334,(R (R Z5802 u114 114) u115 115),Z334,Z334⟩,Z1606,Z3505,(R Z4942 u106 106)⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z6922 u28 28) u92 92),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R Z2105 u45 45),Z3835,(R (R Z5276 u106 106) u127 127)⟩,⟨⟨Z882,(R (R Z7491 u28 28) u92 92),Z882,Z882⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z4274 u106 106),(R (R Z5472 u106 106) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5719 u102 102) u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1288,(R (R (R Z3315 u120 120) u124 124) u127 127),(R Z4782 u124 124)⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5861 u114 114) u120 120) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u1 Z1668 1),Z3591,(R (R Z5006 u102 102) u114 114)⟩,⟨⟨Z683,(R (R Z7118 u28 28) u92 92),Z683,Z683⟩,(R u108 Z2222 108),Z3883,(R (R Z5330 u93 93) u106 106)⟩,⟨⟨(R Z969 u115 115),(R (R Z7735 u28 28) u92 92),(R Z969 u115 115),(R Z969 u115 115)⟩,(R Z2769 u125 125),(R Z4362 u124 124),(R (R Z5535 u93 93) u102 102)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R (R Z5745 u102 102) u115 115) u124 124),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,Z1384,Z3352,(R Z4828 u106 106)⟩,⟨⟨Z456,(R (R Z6410 u28 28) u92 92),Z456,Z456⟩,(R u109 Z1911 109),Z3651,(R Z5197 u102 102)⟩,⟨⟨(R u7 Z725 7),(R (R Z7217 u28 28) u92 92),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u62 (R u46 Z2364 46) 62),(R Z4026 u114 114),(R Z5378 u106 106)⟩,⟨Z1076,(R (R (R Z2876 u115 115) u120 120) u127 127),(R Z4518 u102 102),(R (R Z5567 u93 93) u115 115)⟩⟩,⟨⟨⟨Z294,(R (R Z5772 u106 106) u124 124),Z294,Z294⟩,(R u126 Z1545 126),Z3422,(R (R Z4866 u106 106) u124 124)⟩,⟨⟨Z503,(R (R (R Z6808 u28 28) u68 68) u92 92),Z503,Z503⟩,(R u7 Z1993 7),Z3776,(R (R Z5232 u93 93) u120 120)⟩,⟨⟨(R Z805 u79 79),(R (R (R Z7355 u28 28) u92 92) u99 99),(R Z805 u79 79),(R Z805 u79 79)⟩,(R u46 Z2469 46),(R Z4114 u124 124),(R Z5441 u124 124)⟩,⟨(R u71 Z1165 71),(R u121 Z2962 121),(R (R Z4566 u106 106) u114 114),(R (R Z5606 u102 102) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5644 u115 115) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1235,(R u126 Z3200 126),(R (R Z4732 u124 124) u127 127)⟩,⟨⟨(R u7 Z338 7),(R (R Z5841 u114 114) u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z3545,(R Z4949 u120 120)⟩,⟨⟨(R Z621 u45 45),(R Z6939 u99 99),(R Z621 u45 45),(R Z621 u45 45)⟩,(R u121 (R u109 Z2128 109) 121),Z3859,(R Z5299 u114 114)⟩,⟨⟨(R u84 Z891 84),(R (R Z7578 u28 28) u92 92),(R u84 Z891 84),(R u84 Z891 84)⟩,(R Z2635 u52 52),(R Z4294 u115 115),(R (R Z5494 u114 114) u115 115)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5723 u102 102) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z3320,(R Z4794 u115 115)⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5866 u115 115) u120 120) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R Z1706 u98 98) u99 99),Z3614,(R (R Z5010 u102 102) u124 124)⟩,⟨⟨(R Z702 u110 110),(R (R Z7131 u28 28) u92 92),(R Z702 u110 110),(R Z702 u110 110)⟩,(R u108 Z2275 108),(R Z3935 u106 106),(R Z5364 u102 102)⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),(R (R Z7758 u28 28) u92 92),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,(R (R (R Z2821 u102 102) u114 114) u120 120),(R (R Z4383 u93 93) u106 106),(R (R (R Z5539 u93 93) u102 102) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5749 u102 102) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R Z1390 u92 92),Z3359,(R Z4850 u102 102)⟩,⟨⟨Z472,(R (R Z6534 u28 28) u92 92),Z472,Z472⟩,(R u46 Z1926 46),Z3689,(R Z5206 u124 124)⟩,⟨⟨Z775,(R (R (R Z7250 u28 28) u92 92) u99 99),Z775,Z775⟩,Z2401,(R Z4046 u127 127),(R (R Z5411 u115 115) u127 127)⟩,⟨Z1088,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z4541 u102 102) u120 120),(R (R (R Z5574 u93 93) u114 114) u120 120)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R (R Z5776 u106 106) u114 114) u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1556,Z3443,(R (R Z4891 u114 114) u120 120)⟩,⟨⟨(R Z540 u79 79),(R (R (R Z6842 u28 28) u68 68) u92 92),(R Z540 u79 79),(R Z540 u79 79)⟩,(R u71 Z2018 71),Z3784,(R Z5241 u114 114)⟩,⟨⟨(R u1 Z817 1),Z7414,(R u1 Z817 1),(R u1 Z817 1)⟩,(R (R Z2504 u104 104) u110 110),Z4194,(R (R Z5458 u102 102) u114 114)⟩,⟨(R u71 Z1172 71),Z3018,(R (R Z4582 u106 106) u124 124),(R (R Z5611 u106 106) u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15064 ok15064)
