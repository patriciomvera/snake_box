import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s20014 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 134705745428584) (lf 155653) (lf 155653)) (lf 100617327796375) (lf 128108608643271) (lf 136350985551916)) (node (node (lf 14228299922) (lf 6493929530858903093260) (lf 14228299922) (lf 14228299922)) (lf 9371810785588751548574) (lf 2023635) (lf 136354877866086)) (node (node (lf 11208532131) (lf 882806692772347936) (lf 11208532131) (lf 11208532131)) (lf 14631395522) (lf 1148555359906676926) (lf 138001863180296)) (node (node (lf 846773498580123788) (lf 7305793463174249873470) (lf 846773498580123788) (lf 846773498580123788)) (lf 122610245066955) (lf 3440987) (lf 1130525562998865952))) (node (node (node (lf 1409392645) (lf 101165136265224) (lf 1409392645) (lf 1409392645)) (lf 1531963) (lf 8121032805) (lf 125357211287616)) (node (node (lf 153933775536136) (lf 972859992816402452) (lf 153933775536136) (lf 153933775536136)) (lf 106115557105825) (lf 8523800679) (lf 7084387493895012302902)) (node (node (lf 125905692565637) (lf 8560054952304818077732) (lf 125905692565637) (lf 125905692565637)) (lf 1728595) (lf 3244303) (lf 1130512367516958732)) (node (node (lf 12819243183) (lf 1071984269159415912) (lf 12819243183) (lf 12819243183)) (lf 778331) (lf 3457387) (lf 1130507971215212582))) (node (node (node (lf 11543879812) (lf 891802890870751240) (lf 11543879812) (lf 11543879812)) (lf 9224227823600260169882) (lf 1630363544824922154) (lf 139653412798566)) (node (node (lf 2214846491) (lf 972886381095862292) (lf 2214846491) (lf 2214846491)) (lf 14161600707) (lf 25233924214) (lf 8043645209526441345082)) (node (node (lf 126456052433063) (lf 855785095410728998) (lf 126456052433063) (lf 126456052433063)) (lf 1531274456545656852) (lf 3211569) (lf 1130496975025029142)) (node (lf 105564995961004) (lf 843875) (lf 3539321) (lf 1130512369932877872))) (node (node (node (lf 10134659219) (lf 999906875724562440) (lf 10134659219) (lf 10134659219)) (lf 106115691405471) (lf 1958065) (lf 136351925076026)) (node (node (lf 12819095703) (lf 118759605059606) (lf 12819095703) (lf 12819095703)) (lf 647239) (lf 2056381) (lf 9150612001129799385178)) (node (node (lf 1417261) (lf 999903583229689918) (lf 1417261) (lf 1417261)) (lf 1777876) (lf 3547567) (lf 1130507970409906202)) (node (lf 1499191) (lf 125909316706469) (lf 1490998) (lf 1130534361105285182)))) (node (node (node (node (lf 548899) (lf 1130534363923857512) (lf 548899) (lf 548899)) (lf 7010591510958326464662) (lf 128108608413863) (lf 116560447045686)) (node (node (lf 1237015) (lf 828753600296828940) (lf 1237015) (lf 1237015)) (lf 1581121) (lf 1859795) (lf 8412535047308448284716)) (node (node (lf 11476983971) (lf 972885282389524512) (lf 11476983971) (lf 11476983971)) (lf 13624713357) (lf 3252619) (lf 16846094344)) (node (node (lf 3288719403) (lf 8560181067388035842110) (lf 3288719403) (lf 3288719403)) (lf 9224371956933029675210) (lf 3440993) (lf 1130496975964553252))) (node (node (node (lf 11074117765) (lf 882790193923571720) (lf 11074117765) (lf 11074117765)) (lf 1414162721943142426) (lf 16712016101) (lf 119860995244116)) (node (node (lf 1270064576834289691) (lf 972865490374623252) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 869299194305052832) (lf 7986798647) (lf 9371783759039157452854)) (node (node (lf 1026915284114751620) (lf 855785095276511268) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 14698586323) (lf 3162395) (lf 1130485979774369812)) (node (lf 16040452267) (lf 8523604047) (lf 3359091) (lf 1130525563401519142))) (node (node (node (lf 1216014783430770704) (lf 792726996127137800) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 105565801365676) (lf 1957999) (lf 126455380754476)) (node (node (lf 4228112411) (lf 828750302432985110) (lf 4228112411) (lf 4228112411)) (lf 1613893) (lf 136905775325369) (lf 8412670162993851039802)) (node (node (lf 3959808043) (lf 118759605190694) (lf 3959808043) (lf 3959808043)) (lf 121510599237829) (lf 3424565) (lf 1130511268676403222)) (node (lf 417811) (lf 15504007363) (lf 3391869) (lf 1130534360165761072))) (node (node (node (lf 10403111059) (lf 1044943972181000200) (lf 10403111059) (lf 10403111059)) (lf 140200686117047) (lf 974899) (lf 126456722931776)) (node (node (lf 1318945) (lf 8560181045397803286550) (lf 1318945) (lf 1318945)) (lf 1884359) (lf 137455329837244) (lf 137998104625160)) (node (node (lf 26941055082509) (lf 999906881764573252) (lf 26941055082509) (lf 26941055082509)) (lf 16644776148) (lf 3375445) (lf 1130525562596212762)) (node (lf 34638307581975) (lf 1099004218327990436) (lf 1785946) (lf 1130525565414785092)))) (node (node (node (node (lf 1597573) (lf 792710503452475400) (lf 1597573) (lf 1597573)) (lf 9076653869361651826838) (lf 8781695141208057757862) (lf 139650191573046)) (node (node (lf 10604437650) (lf 828759097855049740) (lf 10604437650) (lf 10604437650)) (lf 106115691421881) (lf 2040053) (lf 8412670155297269645356)) (node (node (lf 15235113123) (lf 8560181050895361425440) (lf 15235113123) (lf 15235113123)) (lf 14832672909) (lf 3449251) (lf 1130485979237498892)) (node (node (lf 3154468903) (lf 1044953873959944260) (lf 3154468903) (lf 3154468903)) (lf 1810525) (lf 3391845) (lf 1130507971080994852))) (node (node (node (lf 13221798021) (lf 891800691847462920) (lf 13221798021) (lf 13221798021)) (lf 103916399648923) (lf 7315480619) (lf 139652204838996)) (node (node (lf 120409073901723) (lf 828752501322055700) (lf 120409073901723) (lf 120409073901723)) (lf 5033730115) (lf 16712130743) (lf 8412670160794827784246)) (node (node (lf 1324114369164197927) (lf 999900283352629284) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 14698569875) (lf 3178789) (lf 1130512368053829652)) (node (lf 8781505959783715651750) (lf 139652943790238) (lf 3539315) (lf 1130507971483648042))) (node (node (node (lf 2214731789) (lf 122058139484168) (lf 2214731789) (lf 2214731789)) (lf 69823350956087) (lf 13503584176538181550126) (lf 125356540198966)) (node (node (lf 6375858207) (lf 6272631657866327261206) (lf 6375858207) (lf 6375858207)) (lf 15369543875) (lf 1121531563521802424) (lf 9371981919621785370682)) (node (node (lf 102816082665643) (lf 1044953871946678310) (lf 102816082665643) (lf 102816082665643)) (lf 9003002018649834406036) (lf 3522871) (lf 1130525562327777302)) (node (lf 12282388627) (lf 59930162520101) (lf 3506557) (lf 16443441336))) (node (node (node (lf 14161240211) (lf 1044957166320730120) (lf 14161240211) (lf 14161240211)) (lf 105015911309471) (lf 1666396739890462770) (lf 126458065109076)) (node (node (lf 12886220958) (lf 828753601236353050) (lf 12886220958) (lf 12886220958)) (lf 7047012361) (lf 1720444884563640382) (lf 137999044263944)) (node (node (lf 97318390292621) (lf 999907981276201030) (lf 97318390292621) (lf 97318390292621)) (lf 51133398212635) (lf 3490133) (lf 1130494776672829472)) (node (lf 11437512784544503578646) (lf 61029942616135) (lf 2080894) (lf 134704671539270)))) (node (node (node (node (lf 106663500726404) (lf 118757188075528) (lf 106663500726404) (lf 106663500726404)) (lf 136352328261814) (lf 1908841) (lf 125356808634426)) (node (node (lf 2214780949) (lf 891813890684928012) (lf 2214780949) (lf 2214780949)) (lf 106115691389089) (lf 8523817079) (lf 8486484153190006341676)) (node (node (lf 6778363941) (lf 8560289137286418513952) (lf 6778363941) (lf 6778363941)) (lf 7449731147) (lf 3260685) (lf 1130496974353940492)) (node (node (lf 7449468967) (lf 1044953874094161990) (lf 7449468967) (lf 7449468967)) (lf 14832853205) (lf 3457383) (lf 1130496976098770982))) (node (node (node (lf 1206988890464952324) (lf 765702099425329160) (lf 1206988890464952324) (lf 1206988890464952324)) (lf 9224227824150620029098) (lf 6644391979) (lf 126459138850916)) (node (node (lf 119859250970779) (lf 118759605043220) (lf 119859250970779) (lf 119859250970779)) (lf 13624713411) (lf 1144050661371723958) (lf 9371927874227233570870)) (node (node (lf 127005875364007) (lf 8191246171619522560036) (lf 127005875364007) (lf 127005875364007)) (lf 1531274456545771588) (lf 3195179) (lf 1130488178931875862)) (node (lf 1369129474381430800) (lf 193520355475488) (lf 3424633) (lf 1130525563669954602))) (node (node (node (lf 3288604689) (lf 118760006991880) (lf 3288604689) (lf 3288604689)) (lf 96114251527134608588390430) (lf 140203773452463) (lf 105565599039546)) (node (node (lf 14966595743) (lf 972867689532129302) (lf 14966595743) (lf 14966595743)) (lf 15369543813) (lf 2056379) (lf 9150566961834990714964)) (node (node (lf 95669055742114) (lf 882806693846089776) (lf 95669055742114) (lf 95669055742114)) (lf 6375923735) (lf 3522875) (lf 1130494776270176282)) (node (lf 20669939748) (lf 13134568224772871192612) (lf 3408255) (lf 1130512370872401982))) (node (node (node (lf 5704425491) (lf 972858892767887372) (lf 5704425491) (lf 5704425491)) (lf 140200551833775) (lf 2007251) (lf 139652607492186)) (node (node (lf 2617548835) (lf 7231862355198526914592) (lf 2617548835) (lf 2617548835)) (lf 6107553867) (lf 140203773386943) (lf 138000118136840)) (node (node (lf 97318390243469) (lf 127557845844072) (lf 97318390243469) (lf 97318390243469)) (lf 50033349713947) (lf 3490135) (lf 1130507970812559392)) (node (lf 105015777091735) (lf 56631493189671) (lf 116559775957036) (lf 1130525565817438282))))) (node (node (node (node (node (lf 286725) (lf 138004682965102) (lf 286725) (lf 286725)) (lf 105015642742935) (lf 131407277777095) (lf 139649520484396)) (node (node (lf 116558232961156) (lf 828752500785184780) (lf 116558232961156) (lf 116558232961156)) (lf 9371810785588751483038) (lf 2023603) (lf 139653412798566)) (node (node (lf 11476967587) (lf 891813892027105312) (lf 11476967587) (lf 11476967587)) (lf 1663173) (lf 3187075) (lf 138001997414408)) (node (node (lf 846771849111306380) (lf 972885284402790462) (lf 846771849111306380) (lf 846771849111306380)) (lf 122610245066907) (lf 3490139) (lf 1130531060557086752))) (node (node (node (lf 2483134469) (lf 118757322309640) (lf 2483134469) (lf 2483134469)) (lf 34638576115739) (lf 15638257893) (lf 126456722931776)) (node (node (lf 1269787) (lf 8559964871516177481748) (lf 1269787) (lf 1269787)) (lf 106115288670369) (lf 1040503) (lf 8043618185729653817398)) (node (node (lf 94569074278532) (lf 828759099465662500) (lf 94569074278532) (lf 94569074278532)) (lf 696403) (lf 3260687) (lf 1130514566540247052)) (node (lf 16040468655) (lf 8523604059) (lf 3285391) (lf 1130511269750145062))) (node (node (node (lf 253969) (lf 999889283538255880) (lf 253969) (lf 253969)) (lf 12953559227) (lf 893029) (lf 139654620758136)) (node (node (lf 2214846487) (lf 8560181044298291658772) (lf 2214846487) (lf 2214846487)) (lf 15235342531) (lf 25233924200) (lf 8486367067296275890234)) (node (node (lf 1035927981531652258) (lf 882806693175001126) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 121510599237843) (lf 3244337) (lf 1130500273559961622)) (node (lf 1466419) (lf 15504023779) (lf 3187075) (lf 1130514568956166192))) (node (node (node (lf 10403094675) (lf 909835981346619400) (lf 10403094675) (lf 10403094675)) (lf 140200686117051) (lf 1908913) (lf 139650460008506)) (node (node (lf 14966579351) (lf 999900282413105174) (lf 14966579351) (lf 14966579351)) (lf 843847) (lf 2007261) (lf 9371972930014716657754)) (node (node (lf 26941055131685) (lf 1044939579503476798) (lf 26941055131685) (lf 26941055131685)) (lf 16644776148) (lf 3408201) (lf 1130511268944838682)) (node (lf 34638307680295) (lf 128108474179749) (lf 1523770) (lf 1130512371275055172)))) (node (node (node (node (lf 1161964990027153412) (lf 666609712007053320) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 9076653869361651925158) (lf 131407143297191) (lf 119858981978166)) (node (node (lf 450583) (lf 828755799320117260) (lf 450583) (lf 450583)) (lf 35738356162593) (lf 1859763) (lf 7084387488397454164012)) (node (node (lf 12013854883) (lf 8560172043696106668064) (lf 12013854883) (lf 12013854883)) (lf 1810629) (lf 3293443) (lf 138003608223752)) (node (node (lf 3288719399) (lf 999917877283504190) (lf 3288719399) (lf 3288719399)) (lf 9224371956933029675162) (lf 3490145) (lf 1130500274499485732))) (node (node (node (lf 13221601413) (lf 891797393312530440) (lf 13221601413) (lf 13221601413)) (lf 105016045559979) (lf 136355080093924) (lf 125358553464916)) (node (node (lf 10404369013426501148690) (lf 8560009907512451268628) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 869299194036617376) (lf 974903) (lf 8043645207327418089526)) (node (node (lf 125355869642884) (lf 882806693040783396) (lf 125355869642884) (lf 125355869642884)) (lf 14295916739) (lf 3195163) (lf 1130491477332590612)) (node (lf 12819226791) (lf 140202699612319) (lf 3391859) (lf 1130534359494672422))) (node (node (node (lf 1433759) (lf 101166881308680) (lf 1433759) (lf 1433759)) (lf 1564735) (lf 8523735143) (lf 136350985551916)) (node (node (lf 6375596059) (lf 7305631311597431685142) (lf 6375596059) (lf 6375596059)) (lf 6778560579) (lf 136904835801273) (lf 8486484160886587736122)) (node (node (lf 3959775267) (lf 999900283486847014) (lf 3959775267) (lf 3959775267)) (lf 121510599237781) (lf 3473717) (lf 1130512368188047382)) (node (lf 3959873587) (lf 15504007331) (lf 3416479) (lf 138001461477438))) (node (node (node (lf 12013723795) (lf 122060286967816) (lf 12013723795) (lf 12013723795)) (lf 140200686117039) (lf 811091) (lf 136352327729216)) (node (node (lf 532513) (lf 1044953870872936470) (lf 532513) (lf 532513)) (lf 15436669122) (lf 69826975227967) (lf 134700106678280)) (node (node (lf 59926672416805) (lf 1044942878038360132) (lf 59926672416805) (lf 59926672416805)) (lf 1794139) (lf 3391829) (lf 1130531060154433562)) (node (lf 65425170161703) (lf 1099005867796758692) (lf 1867876) (lf 1130531062973005892)))) (node (node (node (node (lf 1335443) (lf 101164465094664) (lf 1335443) (lf 1335443)) (lf 9076653868811560468630) (lf 9076843046387410583718) (lf 105565599039546)) (node (node (lf 12215050386) (lf 972874285930905612) (lf 12215050386) (lf 12215050386)) (lf 106115691421873) (lf 2007269) (lf 8486457131592242069548)) (node (node (lf 8338730055520019054755) (lf 8560199065293870940192) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 120959836651660) (lf 3547567) (lf 1130488178260787212)) (node (node (lf 4228243499) (lf 1071975471724216388) (lf 4228243499) (lf 4228243499)) (lf 761947) (lf 3424613) (lf 1130514568150859812))) (node (node (node (lf 882795696851353733) (lf 118757993480200) (lf 882795696851353733) (lf 882795696851353733)) (lf 103916399583387) (lf 7449894987) (lf 125358956118106)) (node (node (lf 120409073868947) (lf 7305649324896429572116) (lf 120409073868947) (lf 120409073868947)) (lf 5570650179) (lf 17114783975) (lf 8486457137089800208438)) (node (node (lf 10847144912193109418018) (lf 1044936279626416164) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 981901281160872082) (lf 3162407) (lf 134704671129620)) (node (lf 1450033) (lf 17047478430) (lf 3252619) (lf 1130511270018580522))) (node (node (node (lf 3288473613) (lf 127555697704968) (lf 3288473613) (lf 3288473613)) (lf 69823216705591) (lf 17114718439) (lf 126456051843126)) (node (node (lf 10805829787) (lf 6493992586751244533782) (lf 10805829787) (lf 10805829787)) (lf 125908377182403) (lf 1121530463204868280) (lf 9371927879724791709760)) (node (node (lf 102815948431523) (lf 828759099868315690) (lf 102815948431523) (lf 102815948431523)) (lf 9002984002601856041108) (lf 3359035) (lf 1130531059885998102)) (node (lf 12550824099) (lf 57731139018789) (lf 3539325) (lf 138003608961118))) (node (node (node (lf 7748434236364146507923) (lf 828743704692031500) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 140200551866551) (lf 2023669) (lf 139652204838996)) (node (node (lf 12886220958) (lf 882806692369694746) (lf 12886220958) (lf 12886220958)) (lf 7046995977) (lf 1720444884563509310) (lf 137999446966280)) (node (node (lf 103915460059301) (lf 1044943977549987910) (lf 103915460059301) (lf 103915460059301)) (lf 52232909905995) (lf 3539285) (lf 1130496975696117792)) (node (lf 11437512780695877238806) (lf 61029942616103) (lf 100067101294636) (lf 1130525565549002822)))) (node (node (node (node (lf 872488965) (lf 1044916484389896200) (lf 872488965) (lf 872488965)) (lf 16644513974) (lf 66527500755045) (lf 136351925076026)) (node (node (lf 1543675913) (lf 8560289126291302236172) (lf 1543675913) (lf 1543675913)) (lf 106115691323553) (lf 8121147495) (lf 9371927868729675431980)) (node (node (lf 6778298373) (lf 828753601907441700) (lf 6778298373) (lf 6778298373)) (lf 6375989319) (lf 3293453) (lf 1130500272888872972)) (node (node (lf 7449600047) (lf 1071975471858434118) (lf 7449600047) (lf 7449600047)) (lf 1810651) (lf 3359083) (lf 1130500274633703462))) (node (node (node (lf 147335631970308) (lf 792723697592205320) (lf 147335631970308) (lf 147335631970308)) (lf 9224227824150620029082) (lf 1630363545496207434) (lf 136354743648356)) (node (node (lf 119859250946194) (lf 999900282278887444) (lf 119859250946194) (lf 119859250946194)) (lf 14161584323) (lf 2039929) (lf 8486529194683838267446)) (node (node (lf 100067236438178) (lf 1044953871812460580) (lf 100067236438178) (lf 100067236438178)) (lf 1531274456545771540) (lf 3244331) (lf 1130491477466808342)) (node (lf 11879702701) (lf 23623073824) (lf 3449251) (lf 1130531061228175402))) (node (node (node (lf 1204243) (lf 1044939574134423560) (lf 1204243) (lf 1204243)) (lf 96114251522628260181950494) (lf 139654017630382) (lf 116560715481146)) (node (node (lf 10671579287) (lf 8560027923010472411158) (lf 10671579287) (lf 10671579287)) (lf 125908377182341) (lf 893021) (lf 8486529211176512684116)) (node (node (lf 102266259734699) (lf 891813893100847152) (lf 102266259734699) (lf 102266259734699)) (lf 1540295950055653446) (lf 3244351) (lf 1130496975293464602)) (node (lf 20669939732) (lf 13134568226422339960868) (lf 3441023) (lf 1130514569895690302))) (node (node (node (lf 172037) (lf 8559955859918876213260) (lf 172037) (lf 172037)) (lf 140200551833759) (lf 2007219) (lf 126459138850916)) (node (node (lf 2885984291) (lf 972867690203217952) (lf 2885984291) (lf 2885984291)) (lf 6107521091) (lf 1148555360443678942) (lf 138000520839176)) (node (node (lf 103915460010125) (lf 130856380727406) (lf 103915460010125) (lf 103915460010125)) (lf 12765570287955625001034) (lf 3539287) (lf 1130511269347491872)) (node (lf 135802505339063) (lf 65428391780391) (lf 119858310889516) (lf 1130531063375659082))))) (node (node (node (node (node (lf 286739) (lf 1130531064717836382) (lf 286739) (lf 286739)) (lf 135802505322663) (lf 131407277777063) (lf 102266795671606)) (node (node (lf 116558232961156) (lf 972867688861040652) (lf 116558232961156) (lf 116558232961156)) (lf 9371810785588483047582) (lf 2056419) (lf 139654620758136)) (node (node (lf 12013838499) (lf 118759605141536) (lf 12013838499) (lf 12013838499)) (lf 1810635) (lf 3219847) (lf 138002265882632)) (node (node (lf 846773498580074636) (lf 8560172060188781084734) (lf 846773498580074636) (lf 846773498580074636)) (lf 122610245001371) (lf 3318163) (lf 1130534359092019232))) (node (node (node (lf 4630618117) (lf 1044917583901540360) (lf 4630618117) (lf 4630618117)) (lf 34638576050203) (lf 136904835916005) (lf 136352327729216)) (node (node (lf 1270046982769172498) (lf 828750302298767380) (lf 1270046982769172498) (lf 1270046982769172498)) (lf 869299194305118384) (lf 8523800631) (lf 8412553067204515938358)) (node (node (lf 125355869642914) (lf 972874287541518372) (lf 125355869642914) (lf 125355869642914)) (lf 6107603027) (lf 3293455) (lf 1130525561656688652)) (node (lf 11745452199) (lf 1040479) (lf 3309935) (lf 1130512369261789222))) (node (node (node (lf 385055) (lf 1044925280483049480) (lf 385055) (lf 385055)) (lf 12685107373) (lf 892973) (lf 102266124582956)) (node (node (lf 4228128799) (lf 999917874464931860) (lf 4228128799) (lf 4228128799)) (lf 14161633475) (lf 136905775456473) (lf 9371810782835944980538)) (node (node (lf 1400875) (lf 891813892429758502) (lf 1400875) (lf 1400875)) (lf 119311307530437) (lf 3375413) (lf 138001058545686)) (node (lf 450611) (lf 15369789635) (lf 3219847) (lf 1130525564072607792))) (node (node (node (lf 12013707411) (lf 118760543928328) (lf 12013707411) (lf 12013707411)) (lf 106115691372719) (lf 15973810352) (lf 116561118134336)) (node (node (lf 14966841503) (lf 972886381230080022) (lf 14966841503) (lf 14966841503)) (lf 1630402) (lf 2007229) (lf 9371981937213971415130)) (node (node (lf 26941055131661) (lf 909834889216999492) (lf 26941055131661) (lf 26941055131661)) (lf 16644776148) (lf 3457353) (lf 1130512368456482842)) (node (lf 34638307680279) (lf 1099005867797004484) (lf 1572928) (lf 1130514570298343492)))) (node (node (node (node (lf 1204357) (lf 738667307118723080) (lf 1204357) (lf 1204357)) (lf 9076653869361651925142) (lf 9076870068535266394310) (lf 125356540198966)) (node (node (lf 100615985488019) (lf 972870987395973132) (lf 100615985488019) (lf 100615985488019)) (lf 1441187619047604256) (lf 1728691) (lf 9371783753541599313964)) (node (node (lf 15235080355) (lf 972886381901168672) (lf 15235080355) (lf 15235080355)) (lf 1613965) (lf 3318163) (lf 138004279394312)) (node (node (lf 4228259887) (lf 972886384317087812) (lf 4228259887) (lf 4228259887)) (lf 9224371956933029609626) (lf 3514795) (lf 134702523777060))) (node (node (node (lf 11074183301) (lf 101165807435784) (lf 11074183301) (lf 11074183301)) (lf 105016045559963) (lf 7449976907) (lf 126458065109076)) (node (node (lf 102815008776339) (lf 6272631656766815633428) (lf 102815008776339) (lf 102815008776339)) (lf 869298094524989600) (lf 17114800375) (lf 8486367065097252634678)) (node (node (lf 1324087980348203042) (lf 891813892295540772) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 14295916691) (lf 3277083) (lf 1130496974890811412)) (node (lf 16040452263) (lf 17047478490) (lf 3424627) (lf 1130500274902138922))) (node (node (node (lf 1425566) (lf 111063023042568) (lf 1425566) (lf 1425566)) (lf 35738356244535) (lf 7449927759) (lf 139649520484396)) (node (node (lf 4228112407) (lf 972865490508840982) (lf 4228112407) (lf 4228112407)) (lf 6778691653) (lf 1121531563521933528) (lf 9371927876426256826426)) (node (node (lf 10994520702001000833058) (lf 1044936279760633894) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 119311307415701) (lf 3522869) (lf 1130514567211335702)) (node (lf 12550856883) (lf 1035953273856082082) (lf 3441021) (lf 138001998348358))) (node (node (node (lf 14161207443) (lf 127557845188616) (lf 14161207443) (lf 14161207443)) (lf 140200686117023) (lf 811059) (lf 139650862661696)) (node (node (lf 12886220958) (lf 8560009910810986151962) (lf 12886220958) (lf 12886220958)) (lf 7047012421) (lf 69826438225983) (lf 137998641561608)) (node (node (lf 97318390292645) (lf 909835988728627270) (lf 97318390292645) (lf 97318390292645)) (lf 52233044189259) (lf 3424597) (lf 1130534358689366042)) (node (lf 65425170161687) (lf 1892455) (lf 1884262) (lf 1130534361507938372)))) (node (node (node (node (lf 1597587) (lf 792714901499052040) (lf 1597587) (lf 1597587)) (lf 136902151184567) (lf 9076870068535266164902) (lf 116560715481146)) (node (node (lf 12215107735) (lf 8560081960708442816524) (lf 12215107735) (lf 12215107735)) (lf 106115691421857) (lf 2007253) (lf 9150539918246993887276)) (node (node (lf 1351717) (lf 999917875270238240) (lf 1351717) (lf 1351717)) (lf 5302214727) (lf 3178765) (lf 1130491476795719692)) (node (node (lf 7449468971) (lf 8560289157077627813956) (lf 7449468971) (lf 7449468971)) (lf 6241869909) (lf 3457381) (lf 1130525563267301412))) (node (node (node (lf 1140924421) (lf 999887084514967560) (lf 1140924421) (lf 1140924421)) (lf 105015911276715) (lf 7449894955) (lf 136354072559706)) (node (node (lf 102265185853586) (lf 828753600833699860) (lf 102265185853586) (lf 102265185853586)) (lf 6644392003) (lf 17114783927) (lf 9150539923744552026166)) (node (node (lf 100617059360931) (lf 1071957877390688292) (lf 100617059360931) (lf 100617059360931)) (lf 51132995625029) (lf 3227943) (lf 1103509461987557396)) (node (lf 11215908654132681342992) (lf 139652943790238) (lf 3375481) (lf 1130512369530224682))) (node (node (node (lf 2214731785) (lf 882809985133166600) (lf 2214731785) (lf 2214731785)) (lf 96111964126363120197550110) (lf 16040911023) (lf 136351656640566)) (node (node (lf 10805829783) (lf 828752501456273430) (lf 10805829783) (lf 10805829783)) (lf 15369674949) (lf 2089211) (lf 9371981922920320254016)) (node (node (lf 102816082649251) (lf 972874287944171562) (lf 102816082649251) (lf 102816082649251)) (lf 9003002017000365523092) (lf 3391803) (lf 1130534358420930582)) (node (lf 12550824083) (lf 13134568226422340206660) (lf 3359103) (lf 138004682702958))) (node (node (node (lf 1220629) (lf 7231790286609372577804) (lf 1220629) (lf 1220629)) (lf 140200551866543) (lf 2056437) (lf 126458467762266)) (node (node (lf 1573025) (lf 891813891624452122) (lf 1573025) (lf 1573025)) (lf 180326886850628) (lf 1720444884026638398) (lf 137999715434504)) (node (node (lf 95119232770189) (lf 1071965575314260038) (lf 95119232770189) (lf 95119232770189)) (lf 52232909905947) (lf 3359063) (lf 1130500274231050272)) (node (lf 101717107957927) (lf 57731273252903) (lf 102266124582956) (lf 1130531063107223622)))) (node (node (node (node (lf 2483101701) (lf 720658405899026440) (lf 2483101701) (lf 2483101701)) (lf 136352328261814) (lf 7047274597) (lf 139650460008506)) (node (node (lf 2214780937) (lf 6493929535256949604372) (lf 2214780937) (lf 2214780937)) (lf 106115557171377) (lf 991351) (lf 8486529189186280128556)) (node (node (lf 10773348923200854310916) (lf 828755800930730020) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 7449731143) (lf 3162383) (lf 1130507969470382092)) (node (node (lf 11879702699) (lf 8560289158177139441734) (lf 11879702699) (lf 11879702699)) (lf 1810645) (lf 3391851) (lf 134702523793446))) (node (node (node (lf 147337511043085) (lf 101166075904008) (lf 147337511043085) (lf 147337511043085)) (lf 9224227824150619963546) (lf 1630363545496207402) (lf 139653278580836)) (node (node (lf 981886983952621714) (lf 7305793440084505690132) (lf 981886983952621714) (lf 981886983952621714)) (lf 15235326147) (lf 206716307161192) (lf 9371972910223507357750)) (node (node (lf 126455515504802) (lf 828755801064947750) (lf 126455515504802) (lf 126455515504802)) (lf 1531270608053633044) (lf 3309867) (lf 1130493676490096662)) (node (lf 12953460911) (lf 827491) (lf 3473785) (lf 1130534359763107882))) (node (node (node (lf 1812111379) (lf 909834881834975240) (lf 1812111379) (lf 1812111379)) (lf 106115691405495) (lf 1958121) (lf 119859250413626)) (node (node (lf 12819095707) (lf 828753600967917590) (lf 12819095707) (lf 12819095707)) (lf 1026937276495052932) (lf 25502253148) (lf 9150611997831264501844)) (node (node (lf 102266125508770) (lf 118759605272624) (lf 102266125508770) (lf 102266125508770)) (lf 1540295950055653398) (lf 3277119) (lf 1130500273828397082)) (node (lf 169328146415636) (lf 128108474425541) (lf 3506559) (lf 1130525565012131902))) (node (node (node (lf 696341) (lf 6051207673089068548108) (lf 696341) (lf 696341)) (lf 7084410014100092207262) (lf 2056439) (lf 136354743648356)) (node (node (lf 2886000675) (lf 8560027928508030550048) (lf 2886000675) (lf 2886000675)) (lf 1486237360290619458) (lf 1148555360443678910) (lf 16845832200)) (node (node (lf 846773498580123812) (lf 1044957171689521246) (lf 846773498580123812) (lf 846773498580123812)) (lf 12765570287955625000986) (lf 3359067) (lf 1130512368859136032)) (node (lf 101717107859607) (lf 61029808136231) (lf 125355869110316) (lf 1130534361910591562))))) (node (node (node (node (node (lf 548883) (lf 1130534363252768862) (lf 548883) (lf 548883)) (lf 135802505322647) (lf 135805324288199) (lf 105565330604086)) (node (node (lf 14228299908) (lf 8560027917512914272268) (lf 14228299908) (lf 14228299908)) (lf 9371806279240076607646) (lf 2056371) (lf 7822239236948668891180)) (node (node (lf 15235063971) (lf 7305793446681575456800) (lf 15235063971) (lf 15235063971)) (lf 1663117) (lf 3227907) (lf 16443441160)) (node (node (lf 1433647) (lf 972886383914434622) (lf 1433647) (lf 1433647)) (lf 120410684874907) (lf 3408225) (lf 1130494776941264932))) (node (node (node (lf 10000375941) (lf 101165404733448) (lf 10000375941) (lf 10000375941)) (lf 1414164371814629418) (lf 16712016103) (lf 139650862661696)) (node (node (lf 1270064574955216914) (lf 7305631310497920057364) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 869299194305118368) (lf 974951) (lf 8486340043499488362550)) (node (node (lf 125355399856260) (lf 8560081973902582349860) (lf 125355399856260) (lf 125355399856260)) (lf 745555) (lf 3408153) (lf 1130534357749841932)) (node (lf 12819226795) (lf 8523604059) (lf 3482023) (lf 1130514568285077542))) (node (node (node (lf 647215) (lf 101166210138120) (lf 647215) (lf 647215)) (lf 12953559213) (lf 7315693613) (lf 119858310889516)) (node (node (lf 2080595991) (lf 1044953870738718740) (lf 2080595991) (lf 2080595991)) (lf 15235375299) (lf 136905775456441) (lf 8043735281518988918842)) (node (node (lf 3959791659) (lf 909828290939273254) (lf 3959791659) (lf 3959791659)) (lf 117112149942421) (lf 3391797) (lf 1130507970141470742)) (node (lf 483379) (lf 15369789603) (lf 3375485) (lf 1130531061630828592))) (node (node (node (lf 14161191059) (lf 999907975236206600) (lf 14161191059) (lf 14161191059)) (lf 106115691372703) (lf 974947) (lf 119859653066816)) (node (node (lf 8191210140627843104918) (lf 8191246163922941165590) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 15436669122) (lf 1810621) (lf 9372063002007264231514)) (node (node (lf 24741897609229) (lf 118760410644548) (lf 24741897609229) (lf 24741897609229)) (lf 2031833) (lf 3195211) (lf 1130514567479771162)) (node (lf 30239992635415) (lf 1099005867797004452) (lf 1736788) (lf 134704671522884)))) (node (node (node (node (lf 1335429) (lf 765688905285599240) (lf 1335429) (lf 1335429)) (lf 9076626847213796245654) (lf 9076870068535266394278) (lf 126456051843126)) (node (node (lf 100066162565266) (lf 8560054939110678544396) (lf 100066162565266) (lf 100066162565266)) (lf 175926223028272) (lf 9224480056518695862450) (lf 9371810775139363586092)) (node (node (lf 12013887651) (lf 8191246169420499304480) (lf 12013887651) (lf 12013887651)) (lf 1810573) (lf 3416479) (lf 138004682096648)) (node (node (lf 7449485359) (lf 999917877686157380) (lf 7449485359) (lf 7449485359)) (lf 9224362949183415074970) (lf 3375461) (lf 138001058660388))) (node (node (node (lf 13221666949) (lf 882793492458504200) (lf 13221666949) (lf 13221666949)) (lf 103916399648939) (lf 7449976875) (lf 136353669906516)) (node (node (lf 120407194820755) (lf 6493992585651732906004) (lf 120407194820755) (lf 120407194820755)) (lf 1597507) (lf 16712130791) (lf 9371810780636921724982)) (node (node (lf 1324114368627269666) (lf 909828290805055524) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 14698569923) (lf 3293467) (lf 1103489670777962516)) (node (lf 16040583343) (lf 14967062686) (lf 3506547) (lf 138001058709546))) (node (node (node (lf 1140957193) (lf 14497021960) (lf 1140957193) (lf 1140957193)) (lf 69823350956091) (lf 8523735119) (lf 102266795671606)) (node (node (lf 6375596055) (lf 8560009908611962896406) (lf 6375596055) (lf 6375596055)) (lf 14295802051) (lf 1121531563521933496) (lf 9150620990736868098106)) (node (node (lf 96218878664867) (lf 1071957877524906022) (lf 96218878664867) (lf 96218878664867)) (lf 9003002018649834406084) (lf 3424567) (lf 138003206029334)) (node (lf 12282388643) (lf 1876069) (lf 3473789) (lf 138002266783818))) (node (node (node (lf 12013756563) (lf 130856380121096) (lf 12013756563) (lf 12013756563)) (lf 105015911309487) (lf 679987) (lf 125358553464916)) (node (node (lf 1319070) (lf 828752501724708890) (lf 1319070) (lf 1319070)) (lf 4765294601) (lf 1720444884563640414) (lf 137998775795720)) (node (node (lf 103915728511147) (lf 118760544862278) (lf 103915728511147) (lf 103915728511147)) (lf 52233044189211) (lf 3473749) (lf 1130493677161185312)) (node (lf 65424633159703) (lf 57731273482279) (lf 2031736) (lf 1130514570432561222)))) (node (node (node (node (lf 1597603) (lf 101165002031112) (lf 1597603) (lf 1597603)) (lf 12886417590) (lf 9076870067985174806694) (lf 119859250413626)) (node (node (lf 100066162565266) (lf 882806691430170636) (lf 100066162565266) (lf 100066162565266)) (lf 106115691389105) (lf 2023543) (lf 8412697176895033917484)) (node (node (lf 6778298403) (lf 1044953871544025120) (lf 6778298403) (lf 6778298403)) (lf 6375989323) (lf 3195149) (lf 1130494775330652172)) (node (node (lf 4228243495) (lf 999917877820375110) (lf 4228243495) (lf 4228243495)) (lf 761941) (lf 3424615) (lf 1130534359360454692))) (node (node (node (lf 1155085) (lf 1044923081459761160) (lf 1155085) (lf 1155085)) (lf 105015911276699) (lf 7449698347) (lf 139652607492186)) (node (node (lf 119857371898002) (lf 6494019607249497178132) (lf 119857371898002) (lf 119857371898002)) (lf 13356277955) (lf 16577781943) (lf 8412697182392592056374)) (node (node (lf 127005875298467) (lf 8191237164420267802660) (lf 127005875298467) (lf 127005875298467)) (lf 51132995624981) (lf 3309863) (lf 1130534358286712852)) (node (lf 1369121227842879504) (lf 23623090268) (lf 3408249) (lf 1130514568553513002))) (node (node (node (lf 3288473609) (lf 891817184522125320) (lf 3288473609) (lf 3288473609)) (lf 96114251527134608856825886) (lf 17114718383) (lf 139650191573046)) (node (node (lf 12819112095) (lf 7231862349700968775702) (lf 12819112095) (lf 12819112095)) (lf 14295801989) (lf 2056411) (lf 8412697198885266473044)) (node (node (lf 837765199746654370) (lf 8560081977201117233194) (lf 837765199746654370) (lf 837765199746654370)) (lf 9003002018649834291348) (lf 3473723) (lf 1130491477735243802)) (node (lf 837769598262853778) (lf 13134568226422340206628) (lf 3383707) (lf 1130511271360757822))) (node (node (node (lf 172051) (lf 7305577262904345001996) (lf 172051) (lf 172051)) (lf 140200551866527) (lf 2007267) (lf 136354072559706)) (node (node (lf 1335331) (lf 828752502127362080) (lf 1335331) (lf 1335331)) (lf 1663051) (lf 140204310388959) (lf 137999849668616)) (node (node (lf 103915728511141) (lf 122060287705182) (lf 103915728511141) (lf 103915728511141)) (lf 52232909840411) (lf 3424599) (lf 138001058627616)) (node (lf 105015777091751) (lf 61029808365607) (lf 105564659515436) (lf 1130534361642156102)))) (node (node (node (node (lf 4630585349) (lf 792716001010696200) (lf 4630585349) (lf 4630585349)) (lf 16644571321) (lf 8121032807) (lf 119859653066816)) (node (node (lf 2214764553) (lf 828744804740546580) (lf 2214764553) (lf 2214764553)) (lf 106115557171361) (lf 8121147447) (lf 9150611975841031946284)) (node (node (lf 125905692565667) (lf 972870989006585892) (lf 125905692565667) (lf 125905692565667)) (lf 7449862223) (lf 3211535) (lf 1130511268005314572)) (node (node (lf 11879702695) (lf 1044957173837004894) (lf 11879702695) (lf 11879702695)) (lf 1826911) (lf 3441003) (lf 138001058676774))) (node (node (node (lf 11610988677) (lf 882795691481792520) (lf 11610988677) (lf 11610988677)) (lf 9224218816401005428890) (lf 1630362445313294378) (lf 136354877866086)) (node (node (lf 1302559) (lf 972885281584218132) (lf 1302559) (lf 1302559)) (lf 13624729795) (lf 206716307161192) (lf 9371981917422762115126)) (node (node (lf 126456052375714) (lf 828759099599880230) (lf 126456052375714) (lf 126456052375714)) (lf 12544200348022960848916) (lf 3178801) (lf 1130494776001740822)) (node (lf 12953460909) (lf 6778806339) (lf 3506553) (lf 1130507971886301232))) (node (node (node (lf 1812127763) (lf 118760409694216) (lf 1812127763) (lf 1812127763)) (lf 106115691405487) (lf 16040927409) (lf 126456320278586)) (node (node (lf 14966579355) (lf 6494019608349008805910) (lf 14966579355) (lf 14966579355)) (lf 1630279) (lf 2056413) (lf 9371972926716181774420)) (node (node (lf 102266259726498) (lf 118760007991358) (lf 102266259726498) (lf 102266259726498)) (lf 16644776148) (lf 3408193) (lf 138001058578458)) (node (lf 20669825044) (lf 128108474425509) (lf 1409068) (lf 1130531062570352702))) (node (node (node (lf 10000416900) (lf 6272568601973985820684) (lf 10000416900) (lf 10000416900)) (lf 9371810785588751548590) (lf 2023651) (lf 139653278580836)) (node (node (lf 6644097059) (lf 828753601639006240) (lf 6644097059) (lf 6644097059)) (lf 14698504387) (lf 1148555360443547838) (lf 138001460477960)) (node (node (lf 792728653582860428) (lf 1071984267011932264) (lf 792728653582860428) (lf 792728653582860428)) (lf 12765561280206010400794) (lf 3391835) (lf 1130514567882424352)) (node (lf 105015642841239) (lf 108203214782563847118798918) (lf 126455380754476) (lf 134705074339934))))))
set_option maxRecDepth 524288 in
private def p20014 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fca140c4d709aa0c7c4e087b8840704ac140879309c2136426a8a1d055a09fc1018a4894831d944f08766943b06ac2a0c0d70099145e01c81b50a2e17142a04793947228c40d584d909ae13540fb864704fe0a1c09d8289017e039406e801702020c043c9875d0e361e2c3d687c50f860ddc0b385fa8f27287421b8792943b135c38c87890eb61edc3dc816914390a060d582810202290452380e101ae2922525c5b30a4129263a286fd013a1dda523c1ab0099033e5238769019e1ce2523c0c701961d42522c18f144528fe080802902450a060d58281009928b63ad80c70e810a0607080d705021cf43b7809d0de90a0606b80e105021dd43a1809d0df50a0609581ab050228b451f80d701ca02fc0b18a41148a016421b83070efd29160ca8a450a7e140c28e87d3063e0122522c195036d290e0d58a4183ee04ea51fc1ab027607dc3d7452d8b4614b251ec4370e99197e26c84d5028e198c225865e945b003c27081ab050205f40204793832a1f0c3c9877f0ff2058c02c831f14450a0626c8a3c8257138426c812b0502052c0d58a2d02fa28f6084815e945b052c3ea8a2989b2135414b81f704fd052e14087970f5603e4095816109c2136426a814b0086011405f8a290f0a0a6c3e4817d034e0a1c141855183c20a2451f414b8f5615443e481a1145a01340958a3d02e21ef40c884d909aa039440389b3009214842848535144e07840a54a2d8aa21f2414d878500aa1c3a0a5c14b04fd154614087970f5603e4095816109c206cc0be81a70aa213d402c87850c8e1f522a8c1a713660134072880689eb062c26c84d50092288c29082890a1209fc29a81e102590a0651e812b02c2136426a817502f21ef43e48189050202fc07280d7100e1e144d9805900921484284853509ea1eac5118a270512078413f450d89ae135451189b3145913d60d581010aa204ea140c2810f0a03b427a82818e1e143404e8280947f06d44ee812c947b04ac51c829b0f0a28f40708755013a1c3a51ec12b1472068426c84d502960a0a50fc377143d28ee02f8377014d28e627084d9030206140d38a34946f061451ac10302bd287e05380490a56171428f429b81ae136426a81a105360a0a095c7d5143e04ac3e482970381191e26c84d501ae0a64141412b94621ef4323812a943f04ac51887bd03421f24323c16302ca1e5c393864580520102286c09f013a1cdc3aa8061011d13d63c282990fa90f961bb87fd13c20d643fb414b852e1f520a4c50d0a6d04ae26b84d50c9a191c09580e5074e201a095c4d90c8a28c43de814902960f942fe8443077a135c32384d50c9a04ac1258a1f04fe0a0c0f081ab03421eac3e4812d0a6a142429084f50092015c38744f593660be427a843b0bb317642cec5cb0b39287e3ea828909b2191451887bd029204ac14c82970f0a287c3e44a338a6e01242868524944b136426b8a2494631364517c1a702b528b64e08806825728a43c28a2d0eda031c3aa8a2f0fa90496092800f025528be26c84d503f20a6413f4a2d817e28ae26c84d7017128a605f84d909ae0304061876d144a1d52513c0fd02590a061408754944b01a405e4a23836a2886024853f0b86147250fc4d709aa01640da853f0a06147402489b30762201a50ec3770bf5286e01380409367135c18d831708eb1fdc4f087fc87cb11d426a824b07ca0684325864d1366286620c846487cb0f9426c84d5050e039440384d709aa19341d38646942f040409d44759432136426a83e504fe11f423a84cf052e11921f2c70f142e200c242847d08ea286c1f383e5099e00c40fc87550246004c04d8737069a020a50dca171433200c26587d4942f285c325824b083226cc26a864c942f121423a83e50e1e2024242847d05e21fdc4e18551081d285600880170245171e2e384dc9427136426b80bc942303941da49b3893226ca2a8c1f70fa90a060fc87d484ff0a04025827e8a27114c27e410d8a261542085c10b021a123a507c49b083e12f2506c5b70a8f172c2a34a0b894e0b8c1ad4a0981ca0eca503c4b109220854268454f8922153a502c1070031274e25284f28bab09d41d945458baa175c2a2454989ba274c2a44a03873613a20f8c08b03e116b62d684708adb16ec2b64a0189aa12b427e457d8bae15f22a7c42709991446288854f03e127fe2b485758bae15d24fec4d9047608f40e9815893f727dc24749f98b7615220dec1bd009927de0098015079927d608889f3835205624f8c4ab06bb022c1ae49ef834e055a4f6c1a502b127ae1db85898b7216ec2c449e989260f924f3c323067127960d3815893c7098c11d49e1857e0c024efc1b713bb14cc2e1853e847f1364122823e93b7136411f49d981c60eba4ebc4d5080f091c274440185ce1004203848e93ab13742c989d38b761732083c105020e123a4e8c0670665273e06c83ae939b0dac26a89c1138d134e24884d29397124425684d09393012c07849c78e0a0ddc38549c581b203ba4e1c2b705cd270606c83b08a1f173428885490b92143c2db89a6937f13742be89bd8bae171a4ddc1a902b526e625f83d7136f16dc2c8c5cb0b2126d6246848101b6037410649b3897e13c44d8c5b5135f175c2ea49ad80e202da4d5c49f098126a6195832d0031269e260846903b126961c983a1064e0dea4d1c2e305e9) (ReplayFast.packedGroup 6 0x7bc58a81e70d8a1ca43238757055e0a340c581910eea1dcc2a1c1bf14610a3605f804b09aa13643bb82970eea015c146878508b60fb40dc85430b6614d40978a4f15c50ace0af8772851b1dd418f84f50a061dca0f3c09d01121ca40258b1303de079c3b086470ead07be06c80e50ef1079e0258089013a2c4c58a82890d8a121c23e82af04262b740f3818b03322ae456541e795ba07bc0f38a8f00be0acc09785370b0a2b943ed831705192b9626b8ae88567012c26a83ed08b61f841fe82e90fb10a3605f85250a16012402b8b09051a002c2af82b3056a16ae2e585ab08e12b7626b84d506b21f644f087db06ee0e9435c4ab988c21f82157c6c5013a022402584d509b2191c13f81e1006a062c0cc8add0ee900d602f8b170efe0c5c05f8ae50a6e1614292850b0092298c01a83590efa2ae407c82e5055e002a58bc4d713c20d643be4b158fba191c3c04b138d8a0224243847d049607a41098b109553065c02584d9044a1ee40af815b02e203dc0b08725025a013c00d8039155214da588c4d509b2195c127864e961f1da406c87568d53135426c83a70d511b1604e80890e52012c26b848708fa1d643b8864701b2084c3d087a90d8a2b6c1bb87a713c20d643d24adb89ae135426c8adb049a094436646c5813a1dc406c87a914d6012c04486470f42121c23e82130e521d6405f84d709b21b143cc815f02b6005c0b083010f4e0ddc35581bf0f36015c0c68a228d57135c26a84d90d561b4c12986c08d8b02743b880d90f52012c04486470f421ca43ac84d709aa13641128b0f0d8a0e9c3604b0f8096022404e87710c8e1e840c980d90f5229ac587879b05461e7a587c0bf00ae288c3c4c16102ca058c3c3c7170c8a1e1a0bcc71902f21e22586c1bf05512c2e11282549613006c00f871d061a1f5a547c04b09b203dc07e8a8e960f135c26a83ac960b0584581c01b00712c063de8abd0f2d2bfe18b831f063626cc22d840508161fd457ec7ef06060bcc3f14afb860e1eda57cc19303121efa57bc04b09aa0c5418c87f3100e2bd6205845a95e710dc3fc4af188c21e6a535c4d714d52bbe0cd87bc95db0a2c0dc4aeb89ae1f6c574c9e106b21f6250bc04b142d2b9e26b89e106021d2c559c2b905de1d22395c04b09aa116c20584050e960bc43a9440580961354202845a8e531cac3944a5180961364513812d14a21d02395c0d3144a135c26c8ab3013a1caa572c04b09b2289c0968ae394a21dca570c09d0f012b7e18f89b29497292c0984add88c21e1256dc4d709aa136435c824f0d452b663bf89e10ef92b5e02482590a46168c2ae4ad580922b4e28e85c30a7e06e2568c4610ea91ca651280d30e7629fc04f8728959f05c43884acd89ae0c5c18d874d13c21d2a565c7bf03d21d0a541c4d509b20684541453d8b0a14f23c5c4d90f1628d43d641f983f22a5a396c72d0f7201845644ac7958e1db255ec10315792b260718090958f08943de4ac5824a049c0818180958706743cc417189b205c40ad4a5994b20122560c10302452afe3d682250f7d2af626c816d02b92ace04d8ab2948704045214abb8976086a55cc055009e1dd43b781790e292ade112814c86fb0e4c19383a106f92ad626a84d901ba06841414a7d89b22a92395ca7d0e5515562e585549567027c39d4ab189960d9a557c2b705c92ab6016807e955714f4554c5850a3505e60bc8644954f0a6c3ae4aa5821206940af4aa38ea213b43aa4aa1833e04ea54fc4bf153b13742db85cb0b912a6e265821a953301840494a9789aa136414b827e952b126425f40c381861e6a2bfc5cb0afd16e62dd85b8952728943af456b8b9615aa548c1c703b52a3e0af87b0951b1364513812d14a21d6a545c2970ebd2a26513825103712a1e25183a509e52a160e381d895070374143450f8a1e1372540c0d31455289606d8a2494ff135c26c8a7d80c602ea53dc75b086e1d9a4e3c9c70de129e604e86f894d70c6c18b8a6a818f031c39c80c10e75277e20b89e113bd29de072804c94eb135c4f08a71813a1d2a284c4d70f6e27843da4503831e012429085090a6a1474281853f14e113d60d384d902b6057c0b080f709e929c626c84d514e2289a539c721003600ea537ca2702620ff43da4a6d81c207e404a4a6789ae1c144f08702818704ac10184d909aa030c07081f9050e069c3cc808f09ae00541808a688187080c39f812b14da063c26c8a670f32069c0ad864702c21dc402c80c31441299e101873f14ce29bc3b84a7183c209fc14481b894df027437b4a6d89ae0c6418e8a6b8f4e27843d24a67840604ac06b84d714ce1e944f08a69886e1e9a533c4d709aa0d641da87a88aa7175c2a94a6580ae014c18386e88e43135c4f083070e41298e02c80570de5031e06180c70ead191e26c84d5090e11f406b8647041e0a1a530c7a707fa1fba510ca21036d297e0f08a2694bb135c3ac876707fa27843b249bd88e213744de85a88a0b038452687b906ee032c004804900ae1be2004c51f0a42141428485670a6a04bc00482fc9497292c29a49df8f4e1c14527805713bd296e06080490076296628e85c30a29295e2ff81190c71295618c831d0fdd294e28485210091294607b815e949f03f40974a4d89ae13541da4a4989ae0c6418e8a458f8627843e04a1d82ca014c522479393c2)) (q (ReplayFast.packedGroup 6 0x121423e84d900aa100c20c841305be27843c980f7000a03f40af8509062e287a3c9c44d025e0c5c29985c308c214fc57687c2880701542988131003a02fc23084030f2601241458ad28807012c26a845b09b20c5c18d84030516191c07b80fd02be1422201c7c708061f023c9c01d08c211743e345318262012c26a801d08b60fb401a80d501c2022405f8779151e1f7402a844d02f3135c18b831b0fb627843ec4131803a00d40708131032e062c23087be8263007401a80e10f420634578401d806a038400e811d823a06640cd87a0823b1eac0cb87e0803b04c401a80d501c2022405f804b09b205e43d587850fc2201c4d980490a3a14842e185b30a6214d43c987bd02be056c07b810302c21e5c00e844d025a04740f0841d0faa200c54d88088f271ca43b680bf1366012428f85c50a56089405280a900020ddc3fe8a5b0c9f0c1c3934179826202240bc864f0f511e3e3c987f88c9f193c3dc84d7086e1e2e3fc873f93c20c043f982b905de1fa2327c0bf0096135c26c815f002e03dc18087f9063211341f683fd05ce1fca0bcc131006a035407084e109ae135439f82a902f21e3c327878b0ee21e843d3879b09da29423c5ca1d09c2038406a82a90096135c26a84d901ee03e4547815f0f1613b43b987b714a30a2c1bb86d2943b0c7c05f80490a4216cc29a84e101c20354154844d025a0ff40f08a7509da294450e877f06ee2b6a53ac3ed009613643ec87b102be005c1754a5189da28741458a3d15b5287618f84d709aa1b4c50e8a3d86ee1f0a3c7c03501c2035418f8729017e1e3a0bcc03501c2035439f831f0e5202fc0bc878f8eb21d843ab875d0516287239fc31f02621ca426b873f0eb21e3c53d89e106021d94519c2b913bb0bbc3b1478f8e5202fc02584d902be005c07b844d07da0ff417387648e7f0c7c09880bf009205e4327851d0b86145401a80e10096136439f84ed0d8a0ddc3db815b02e2058458187228e7f012c26c87b102b605c40b08b030e391b1626b84d50c6d1aa627683770c6d193e02584d709b20bdc18080170572057c28dc7b305de14220bcc31f026202fc02485230b46157429085b30a6a14742e18515006a038426b817906020ae4183851b0a1a29ca28dc7a30e2e00ee00f803a8a1b0ff452741eb85de1dea0bcc0bf02f2079e21b87da82f3135c26a84d909da0894366825b06ee0dd41b78435085e1e9c0f581e3137904c601a80d50096015402b804f0f0a1dd438a8171060e1dcc21b877e806b022401a80bf0096136439f875102f22b34098874102be005c0f38755033214342268057009e2b3c3a1450d87da0ff4175874a83cf00d4044875100961cfc5668179017e135422d83ed075211340c581e6889b28cc0974131806a02243a88acd0e7e05e405f804b09aa0644098875508b60fb409785370b0a149402483a980ae079e2308742826300d45738a3c811300d4071873f01ca1d1c06c873b090e11f4109808905162b6c3a18ad102f2065c02a80bf026214dc2c2852500920be418e8a750e9904c60cb84d509b204b412682510cc5022601a80e30e7e05e40728747032e036439d8055017e012c26b84d5011204bc1f681e708b61d0c3aa83fd0e9627843a68319009214742e1851502620a3621b874083cf05e439d8055017e191c3aa844d143905e602584d901ee03f40af8740811300d407180e50e8e1ca439c873f01b21cec02a8089032e14cc2e1853f02f206e4565417981c600d406c873b00aa1ca439c873f01ca1d1c0cb80bf0a6e161429280490a6a16cc2ad851b02621d041128257089e2b42098c0e301b21cec02a804b09b2056c0b8816116061c42044c197017e012c26b84d914a214dc29985350b0a170c2d985250a7e156c0248255044a1d040af815b002e058418081b50e9a1d0c18c8ad0806b121c23e8089013a1b140f3828d049607a410989dd006a0ea40278b0703d2022409881e9032e012c26c86a9044a096409680f701f2057c0bc878a84b302fc29a85b30ab60e9412c43a983d227740cb824b01121ca405f8b0701ce04c43c780f9025a14dc29a85850b6614942ad804907520962151c4d706320c7456c413184961ca426c80e70fa61f141518aa90d4100d604e86c503ce0a340f48089090e11f4125821313ba065c02b8131006a2c1c403819709b214343dc82250c9d143605f804b09ae13640af815b002e05841808a2306321fe201ac19703d2015c09889dd0e5202fc02580350d521434276831f15ad143626c850d158e2a360b0815a8263012c26a845b07da0abc09849dd832e1ca405f804b161e2a3429985350b8616cc29f855b04b213b43b684610eba015c0dc478f80961aa4112878b0f1e0a8c303478f8f5e2af43c746a989ae136435486a2851b1ca41468761013a1de43628a8f0112121c23e8213009607bc58a81e715ba1f2c4ee8ae30fc22b5456580570c8d2b5626a804b08b6135c242847d08be2b542094ae38e521d845478089017e012c0cc831f143a2b2c571812f0a6e1614292804915ca013c3ed871d02e22ba621b87b095c7135c1fe87d915ab27843ed8ab986ee199a50ec19900ae2b524eeca8f017e012c26c82a31596015c0c586470fc20c7c511816102b61ec450e81630e3a19143c846478316012c26a845b07da04bc157c9dd03710a360258089013a) (ReplayFast.packedGroup 6 0x8940c980490a3e1714295853905f60294002814d02c2095c3f9880713c22bca12bc0bf0092148c2d1855d003e00d4025837703de13b4396825684ab135c2308adf0fe62bdc34541ef89ae11d20f6c4d70fb21f744f083770fb5039e28483770f71007e12a801f05f6007453e80e701ca1dba073c1ef0e921dec1f282fb0e52007453e80bf01ce07b40244749960e1e0c0f7c77b003e03a406b81ef0e8f0d643a341ed8ef6007c01a801d017e147c2e2852b014e017c0f6874681cf039c3a4812a8f071dec01a801d0e52039c5148777013a1dec26b875106ee1d3455983008ef7007c17d801d14fa03843b7c7b10fc2079c00f84d706021d4e17782b90fad1d260ca85308e8b135c26a84d90e8a1b34055805f15451d1611285318e820d643dc425585f61ca426b86a914660c0200fc01d14fa0bec00f82550f7a14c43db425585f6007c354801d14fa0f9405f84050092147c2e28539044a1d140a6816104a91d1617d801d05be00d402580f7090a11f43a2813c84ab0bec00f86a9044a007453e83e5017e101402485230b46157416f80350096121423e82550e8b118c2064255828207040f0828904a91cb614481c08e3f135c26a84d90d9a0ddc1ac874c8d53007453e87290d1f29ec3b6468d844626f2298c01d14fa1ca43ad840b160e1ee2205c4d709aa1aa2202c19315dd007e00e8a7d05ee0c0c183801f00770bbc3d9401f87ca1ca40c9801f05de1d8c38f801b0076296c06a877a80770d643a4401f803e0364346401f87ca02fc0c980490a3a170c28a801f0ef600ec38a401f83260f94394840501c61da43f4801f0e4910160c983e50e5202743a487110e72007e00f8a5a87cb0bec18e831b160e201a17dc461006907be0f787dd01ae1e020f6ca290e8900d601a81ed0f7e035c0708775013a1d0a0f6c01d006a012c0f68a490f92101415187c705e21f020f6c01d14fa00d43d6804b09ae07b43e089e10f860a8c159c4370f910a8e26a8af48503089400382fb015507b600e8a7d006a1eb40c980bf009207b417887c683db148c2d1855d0e5200d43ae801d017e012c20287c903da2c1c3e241ed94fa1eb40c9822509ae135426c84ed0d9a096c1bb81e10f860c040f5c017027500d600e804b09aa07ac22d8405081607b401a80d501b20a0415182f1100a0d643a942a38e52007453e818d017e012428f85c50a561d943f987b50e96089402f80ab14420ddc0b287210fdd0a0614087f30fea0c5c57e428186360bc4402403589aa012c0f5801d080a116c2058035050107b60f5801d0096135422d840b080a00d40f682818f060bc43be41ed83d6007402584d508b6102c20280d70a6107ae00e8a7d040604c401a8729017e135c15981eb0eda1e1456380d501b21d54403805f1366012428f85c50a560f9405541eb8e52007401a820314fa04c415984d7050210dc15181eb03da1d5c587876701aa278439c83590ec907ae26b84ed0d1a03643bf89e106021df415c81ea8d1b135c3c542a389ae0a8c18f868e83db089401a801d017e012428f85230b8a168c295855d04b6078434680d503da1cae02f80a48d1b29f427084d509b2285c3b7817d02c61a320f6cae70e9907960f681e513790a0605f87730eb60a0406a80d900921d043dc851f0b8a14ac51d83590a111a3e18e80d90f1d1a2e4f087f8856729f40f787790fc21ec43ee80d50e8e10dc575403581d2007453e80bf0096138401a868b040611941548131056605840be818102020c1c09e84090d1e288c145809d0e551a3e52a87f7062a1ff2159c729003a29f405f809d013e1cac396868f0f96058c159472d8e5a1d023e5c1650d1d1cae3ee80e30e8d1a3e26a84d905160224511868f089e1db2345c0350d160584395816302ca0aca39ec51d00910ace00e873d01c61e5415987d28f230c1c3ed473d813a1c4451f873c8e57007401a8a7d0f72038c53c87408d17007402584d508b6102c01a8a7d017e13842ef8181060e1a2c3dc87b50f6e039418a813114411a2e00e84e114fa177c0c083070096135422d840b006a1ca405f81890f220394345872b05161d943b3831514451e4600e804b09aa116c20580bf0fe61fe418a8a208e57062400e840509c229f42ef8181060e012c26a845b081603a405f84d709b20aa4345828b044a288c36082f90ff60bc43f7468b803a012c26a845b08161014298c7df05e21f62044c28b044a1a2a01ac01d0096135457f839f01d21ca400e8a7d017e012c01a820301ce04c4024851d0b8614fc53e808915da040409d81fd0f9500d61cf80e90e52007453e80bf006a039c0988049011214742e1853f15da1f2c159c1fd142d04c657c818d0f6102260248a210a3a170c29f8aed0f62058c3c8403581c2007404e872a803b02fc044803501c2035409882b30ee21e843d48a6b00aa012428e85c30a7e0074576879a803b118400e42b38096007401a80d50112136429882b30f02015423087c50516191c07b80fd02be1ee2159c1310096135400e845b07da00d406a8729017e1364159875700aa100c3ea815f01ee11323eac75b01fa1132201c4d7062e0c6c52042b38262012c26a801d08b60fb401a80d5017e135c20182b30f26113418b831b15b11e4e02b84610ee90ace02584d901ee03f415944038a6204c402584d5003a116c1f680bf09ae))) (q (q (ReplayFast.packedGroup 6 0x135c26a8007076900f609980c9007904ce027876e807b201c0ca84d713c21fcc18e80490a3a170c28a803d0f8a0c1c0618724807b135c4f088070fe60c740ca80490a4216cc29a81ed100e06543f980070f5203f41fe813303c207a404a8750807700ec01e84d70e7d00f60d1803b100e1fe401e8057009e1f14392816b02e306740b8403d834600ec40387f9063200f43ee816b000e135426c8a7d034e28c43d4815f050e0a0c0b0819901ee0784144812d0a6e14cc2c285c30a4a14fc02481b501821f1414d8780807b068c01d8807007a29f40b5403d834600ec403803d02d710dc3dc403d80761ea40d18807063203240cd804906e20de401e87c50336012429085b30a6a1364510816102ba03dc081844d025a1e541fd83f703c605ac4de403d8a3a170c28a803b09b206740b8815b160a1c9201dc1a3000e079401d803d0326096c0278a470e21096e01d81a303ca00f40c980e7032a2b7c06580490a3a170c28a825b04061efc061871084b700f40f6c007033e01320c9c0cb044a1aa40cf843509ae1aa41808017033e064c56f804903da148c29284ed0b4616142ae85a504b611440f083ed027d07b656f8193009214742e185150f92193c061c165160500f601d81e503461aa41b7803d009e1c440d08434807b068c0f2803b0d520dbc07384d706020ae40c389e115be032c0f681a1007a1c8c1fe80c283db146c0f6436f89ae0c0415c89e1044a135426c83a909da198a061c0c30f3d00f607387d90f4a140c3e0403b8076079426b803d06de069c180875303d9146e17787d686df00f40f284d709b210ba073c12b0fc100f60f284d706020ae428d403b83ca135c18082b9007a29f401d80e6807b079426b86a90602005c0c384d906de06740ae803d086b0c1c38d403d82c2068c26b81e513c20c0415c8adf01960ea42768307009214742e18515007a29cc38b83fd0e510ea63fb82ef0fd90dbe0d187bd06de013c1d4442f82be0dd600b830086df13b40d18adf0196092c08e80490a4a16142d280e70f320ff422841e586ee068c56f80cb0ffa1aa43a387b703ca1f6c0d581a10e321c7a0f2c3770e8e1edc354818703461ff41b7837515be032c003822509da10bc21a855b033e1f0c02b80490a46168c2ae825b03c20794396455b83460ddc3fe84ed0e8e1edc11286a9030e032c00387a701fa156c0f081e90e5b0254396455b84b6156c2d9853502591d1e0d18adf01961aa40c38377033a1f0c02b8a7d0ffa069c3ed84ed0e520fb41748a608e53012429285850b4a114238cc05500ae1c643bf471f8f4e140c3e1431594be0a1a173c4d914fa057c3d3801701ee066422683ed05ce29820d1c4d70e3e1cfc38f87f90d52061c0d181ad035e06a43e287a90fba1ee402b80fd01920c543f982f9089a0fb44e1845d0fd20bcc4024315862a11341fa845d10090abe1578a268e3f1aa41bb84d70e3e2784181845d0e521f8c17987f48e530bc417787ea8e470c6c52987228e37015c027871a8e4714d41778a4f0f45146e1bb851a8e3f115422e87fb05e21fbc4e182f30fc91c6614d87c281130594044471394b200e2354c007009911d60b185de880b06bc02642fb8352013212ac4d70601007e242847d09aa29f400ec1a908b6117420940078e52001c02b804f003a1d74389830708c21aa200ec007009e015c00e804b003e036417d8721080a11d412a87190ff1095626a825509b2135c38f83a50d991c7e00f80d700960074003805705f6101423a82250fc2013c39081e688eb007417d8a7d0f6a0b9417482b708121ecc17987ba880b0a8c23087c084ab0bec0038057009e1c8412a87230f860c3423187e505e61fea12ac2fb003e036400e800700ae013c12a847514fa10dc07342fb803e036406b80d5000e013c00e8a7d09ae135426c82fb080a14c43a382250d9a1d2421b84ed0e3e1dec3a84749900e0d643aa47478e8e1f72202c2fb003e036406a80d7000e013c00e8a7d0752101438882250ef61d2438f477b86b21dbe18387248e3f1ff43fc84ed0e3d1d2600e8a7d000e013c00f80d907520bec1bb8719886e201a388c7dd0e3a0ddc3c844058e5a0c1c38843a98f721c641bb8afa85f7007c06c80d5000e015c1d4846106b21f1212ac4610e361f141838a3c803f001c02a804f0e2a0c1c3bf801d14fa1dcc00f81eb886e1e1200fc00700aa1e4a003c01d0e52012c26b801f000e1d944f082a30d5100d63aa87e100be08940554007960e007453e800705f6012c00f84050256065401a8a290f5d001e17d801d006a007c12a81eb14fa02fc0248007145204ac3b7874909ae278421b87ce8edf007c3e64749803a29f43d740078a3e171429580bf09ae02a405380070e920894395c7d90e561f823a4c51f0b8a159c17e85088e5727840f3425789da2bca0f5c01f006a007453e80bf0096135c12b80d501ae03640f6840501ce095411280490a3e148c2e285a30a56157417d81eb13c21cac396c75106ee1d3223ac80706ee07ba0f5ca7d01ce089426b87f70fe60ddc27687ef04b60c040f081ea880b10140c981950fb20a8c3f0440594fa1ec43da82a30809095e583825687cb142418c87bc84af095c1f28ae10ea10f9612b84d706ee0f944f0877f013a1d321f2c01f14e21df212bc01d006a007c12a8a7d01ce02fc26b80e103da) (ReplayFast.packedGroup 6 0x11e004804f06de0024027805504b6007c0f280070076135c26a851b006b13b433c401f88c2002402b800709b2135c01d801f01861efa004c03b000e02a40048047006a03e40958203011e0c74388805d07c903e6140803481e70a2c36040358012001c26b84d5006a05e407c40c3844a197201ac035044a136401d84d70cb902ae56d86aa806b0024054803b006a2b7c04780ab063a0c6409984d70f1d02ae27084d709aa039c40389c105521e141458666811f29243e440358012001c17d808f0a120c5c01a408f863600d609987b8803f0bec3d64009815200ec0c7801f006a04ac101814b0012017626b848508fa135426c865d0cf2112c0a3843713be19d2004c0a9003e00d4101814b0256063c01d80a3000e135c242847d09aa1c443cc8679089619d420b82df0a12141451680090091016e26c803d835e0a1c0f0828305120aba01ac007080a007e02d80350182063c054801f14fa04c4024851d0b86145401e80e7086e1f6c18380c30e3900f602d80350182063c054801f14fa04c4024851f0b8a14e4295803b000e135c26a82250156001402e814d02c205940b1808f0a6600f2047c7370e4e1e5c016804080b700d4054801f14fa1ebc02d87b508ca1024174405b803e29f43d880350182063c05481310092147c2e2852b0076001c27084d709aa016c56d86ab0552270404a874480b729f426b84d503fa0ed42984035803e06b4354401f8182063c26b801f023a012428f85210b8a16cc29585390a6a03cc0da872b007604740608225015600140a681650e4200d453487aa806b030401d82250156016c26c84d709aa1b340038a27149e0784225808f006906d607980c1003e04740c781b50fb21e843d882e909b20fb40dc41b581e6030400f811d009214942c285a5036a1eac3d2813303da1ea20dac0f30182007c08e818f0076135c26a81ef036a0fb41d4844b0cf10ea617487f683df007c0548007036201320dac0490a3a170c29f84d903de11340f080f715b605740b081b481e7030400f811d009214842d985350a3e171429c852b031e0b7c07983a9044a1e8428680e6875311f424284170076135c26a84d90d9a02ac365800500ba112c0a68737075205840b2802f00821c9a079c01f023a03040c784d901e61e843d880e707fa06e6226819381ee05740b08a2081e700ec00f847d090a0b7c20b84d709aa03cc3d581330a061ea2079c03b003e11f424282df082e030408e80490a4216cc29a851d0b8614fc0c784d901e628840dc816115b605740f080f7025903ce16f84d709aa13643de8a6f07fa1b2c12986e4803f0304054801f01e62be41fd87d90f4203f40c989c308ba1f5c17987de87f7012428f85c50a7214ac0c7803b09ae135426c82250d9a02ac002814d02c205940b187870333012429085b30a6a14742e1853f151103ce00380f305f61ec2079c0c1031e001c0c680490a3a170c29f853703722bb414480f30ee5030606480c103320fea00fc01f01522be40c7803b0092147c2e2852b0a72159c3d08225015600143c4814c8acf14842d985350a3a170c29f8a27149e07841fa845d03722b6c3ef401f85be007c178845d0f75063e054803b000e063c2b387c90d46193c38ac711086e1eb2388c1a700991a8e101879b0f92135c242847d05be0ff420b86748d330c1c0c04567831e0a060038404831f02a43df80c905021f240cd80490a4a16142d2818f0f821efc3e4819b02661f140f6c4ed08a20fb4174418f81521efc06482810076063c09981ec850302a43df80c90502063e53e818e850302a43df80c90076001c0b580490a3e171429585670d32193c17d82810f591a6605487bf01920b7c00f818f831e1eb2345c22503d21a8a327c4d71489156e52687c48a6f001c17d41ed85be11f4242841709ae13543df879b0f921f1427683fd0dc9063e0548af90092147c2e2852b028a00ec0038abf0156016c02f81ec829704740c7814a83db02443a140a983da02a2299c4d709aa136411284ed0d9910d602484350a3d00f61da88070f7200f457943fb8192032c3ee42e7949a1fe2054c0a903421aa212bc00709aa068426c8283052e0a6c3bb41ef9496012207cc3b50fb902a6054803b000e135c23080e701f21f644f087db009a067457440f981ce1e8426b848508fa136416f83fd082e1b2c026819d0f6206ec0a38698815300ec00384d709aa02a41da84d708c22b7c403831d06321a2c1fd40a9826600ec00384d709aa136423080a90f521eac27686cd009a089456140a98192118408e80490076135c26a84d901520b7c4f080f903de089412b86cc83df135c4f082df0192001c28d840b0a12067417340f98192012428f85c50ace14ac01d80f9050207ba054c03b000e135c242847d09aa136420b83fb01520ff436586e5044a13b428dc3f70f7102a628f85c50a56032401d80f9044a02a2281c4ed05c61b92140c28105f910d62e2856687f7135c26a84d90fe61fdc27686cd044a1ed41fbc19d00990dbe38e81710f61066626b84d513821de20c7c18f03321e6a151c4d709aa27043ba425b89ae13544e0877302e21c520f2c7bd02e21c9a0d1c1ad0545064e1f6844c807704cc01d40f98a4216cc29a87bd14fa1eac125811d000e1364580819d01f2057c096801303c207a4047875482d706340cb879a8267)) (q (ReplayFast.packedGroup 6 0x2a5c26a84d904fe135c3d781bf0c2e051c2fd40098076068426a84d9050e039454b8008806b00ec23e8487006a083c07081a1009900d6054803b09b2068426a82970506039414d81f9018e00d455e81711462058400386f10de6271c37a86e900be008c0288039014e14542e18528806b001c01a40a9800e00ec0fc86ee811f014c0b48023007100ee01d8a810076289400386ef0de629fc04c86ec806b1be423080348113037c026405b800e1bf201dc055009200ec112805b09ae136432e8007139900ee01d8a7d003d016e00386ff000e1c1401d805b09c20aa453e8007011201740d1870308ba1c3418682ed0e01016e00387050076118453e805c807700ec02ac0070de100ee01d8049800e1bfa01ec1a908b500ee26b84d50076270401e8043000e271c38584ed0d89010e003870e807700f401d816b01921384243847d09aa136415480fd0096010c3d387c30ffa1dfc145805902561fe407182130e9a07a435086af044a113c3db8a8d1445010e07e804b09c200ec154803d090e11f426c804301c6084c024815b00aa1dc43c2873b03d22c4402d405582c2121c23e8213015605ac06480550516016417c8a2280ab121c23e82130f362b2c02a405b81560dc41bc84d509b2016a024c48708fa084c27082a902d6023c02481eb0ee50126055837106f2032426a84d90516016417c80a90092148c2d1855d01e610dc219842d0f3207a435086af09461a32079c0c90f561ef40f48b0a8087138401d82a9007a010c3ba87c901e61f1207ec4e100760aa401e80fd0f861dfc14582e702571ff426a84ed0c4d03f601d803d01fa2934021405b886610b4350805b0d5d010e01d803d09c20aa4021878508161e02021c4d709aa1364145812b0c3e184c02186268257135c55c880681fb138415487750f9203cc2ad40f789c2136451b815a81e7135c26a837709da03ac369405d800e1c3c21b86f8807b03cc01d803d035213640af805d01ee05ac243847d09aa035422d821307da036406a80070dee271c38586ef15b604bc0f4825881e70bec01e405d807600f40d484d902be03dc17d80f9000e1bdc3798a630516191a01ec0f300ba035406c803d003d0176079803b09c2121c23e82a900ba038c109801f044a001c26c86f70df61bcc377828b03d21a82044c4e10302001c37c80890df503ce07780f281f3001c37d40f389ae13541da805c8113001c26c86f301121ba202ec4e100760aa400384d709b21be437d86f3138e0894079403b800e1bc400386ff0076011600387048077118408e803b008a036402e8abd02e2001c38786f30dea1ba418c80230187014452d405d80ba1184243847d0426030c112843709b21eac3aa81e90c09030e26b84d509b21ef43cc874103d2182c30280430c210116243847d00ba084c230800709ae135437b86ef0e1e271c38581e900890176230803b01c6001c387840b0e1500ee1fb803a80b7088c27589bc80ab135426c8611008f18141278606808b13b435c404384460de41b884eb086610b44de403d890e11f4109800709ae136437b86ef0dfe271c345403b803e11840038705006b10dc387401f800e1be2004c3770fa5001e02e801f0186017401d801f0012135c26c80070eb6069c2174007808e00243ae875909ae00ec4f082f7003e121423e80070256105c52e865f0c920c1c51c4007806a010c022801f000e135402d403b80ba011c01a8043008a007c004800709aa13643ac875d007628c40d3815f02c20a0c14380f70aa100ee00480350086011400f800709aa136401d803d0eb500d601a80071456007c02a80c3800e135426c81ab050e07dc004875e80ab030c02e805481cf2ad45418297041d015602b8055003e002455387568187001c0618a2b09b2007c00384d5030e0a0c004875903162a2c3ae40c380ba011c004875d0ece1d64061831702661da2061c009003e001c26a84d9009213d4290803b0eb616cc0d785350629011e00f8009000e121c23e84d509b206841418287052e2a4c107401f8012007c02e8760803f135c00f89e10012001c26c80470eca289405e80630185011e00f84d7000e136402380bd019b00541804047801228cc12a403589ae2784004800704aa005415c8a130ec60bbc3b2401f806a033401a811d008e017400480070eda00ec3ae87670eb20c640738a4d003d039e02b800909b2012428e85210b8616cc29f853501ce1ce40f481930259039e02b84d901ce004c0ae8161036d039e0038090819b29f402e803a81530a343aa408f8f860acc3d640358012001c0478035008e017405440c38e96026c39840a982d6002400384d709aa1d9c3ac83b50012001c17d875b01fa10c421c875d00ae135c26a84d9003e1da4201844d0092066429085b30a6a288451381470952078c366837306da26f2047c00714560024178845d0ed5011e004800709ae1364047804713c20c043b280150179023e004800709ae011c18080150572284c4ee404788c2001c515804680bb001c5154047800e0fdc01dc0090d1d00d60d18a2b0ec9007e06680d10ea228943b44009800e002402b801f006a1c6c1838719080a1c540954035803e002402a8256803f00d4004804f003e00ec38e80e7060e079a01dc4d909ae00ec06180358076002402b801f00aa135c26a804705461efc3e480350f89) (q (ReplayFast.packedGroup 6 0x140a390c1510162013238fc1a701ba013221fc443077a10fa38ec49909f91c6e54e84c28e0b08643e84001831a000235cc48b0e091abe35786b88b97110c2e5438980b20e222b8c4430ae1062603481888e3309444e943a981ca0ea22acc3970ab11c5e0278b0286df090c1b740bb89ae136405d801501720c0406e803a899b037c26647158572063a387c1e7091a276a386c48302651c2e13480048e13004c00681268e0b07e40b5824513e91c0e080813e8e03122c20946ff8c3e213a37ec32903cd1bee06f80868df3123c15e86f78796006237ac10913d91bce2ef81190bd51bc601580408ddf07144de46ed873a063a374c395064a0ce2372c4ef13621302369c12303691b3624a86cb89220d7a362c30509d1147e199848e86b71204246821285f312741ad82f90a3d1b06244818e83230b54360418b8316064442446c1878627a235cc98d05e62662357c2ef05e22642355c4ad03d911d623a801e8013002402245a38b462a42354c5b70a8e166a351c2410b691a861de844307ad1a3e1e18238882b151c0ef4411882a11fc208468d9196026c453468b893213ba33cc5b70ceb151c0ec43db8232111c1ed46678ad6161c1cb83b88a5b0f04296465f895a05e2156c247037e0ab232ec4b1042a05e2147c1c5051d193e2a581d88c8f0264410461f8c3e027404f889e8c3f229404d88c88c17135c50145fb90a2238c04d88ba8a330e5c28c45db89b209141c884e88baf0b541b0456584c6090c154453d8786104a296c4a704aa282a28cc3230a3227fc4f8451980fa1562112c489091a044a0ccc24503f1062606d80908073004400b89a90331001625a82028007042c09d4001844a059400180a5000200140c440038a5e14b429e8519156e000c01c4189831215922e9c2c7091d1746007807e8b9f096c159843a8ae701f4315453989b2090c274446b88a612cc0fb433d859a14e419e846b08de0f642a581da8a7315bc2b9829b063614e22e6c46d03b9172e16685c9877a0f522e2c4b504d207ba2e1c0d70e2117061c983a306f516ee423894305de25122d9c07503b908ee259823a8b6305a444545af895e05e22d6c1d7091d16a61d782228b4f112412582028b4b01f40ed85a38636170426045a187ae152e14d854a8b3707140ed4599892613a22cbc3bd07ad07c625581f08b2b0c6c2b945058a0a10f2288c5110bb5164e18d85928a6b14d419c45938b8212fa2c6c1a5021204f22c2c19f0b09089e22281470b8e154c113458b821e04442474585820204f22c1c10302ad15e620f89a112a20ff44cc4577936e12fa2b8c3bd07b10bf61bb82fc8acb05942b24567805a020a2b2c039155605322b0c1ab0275157e01880188abb0f242adc4b7091d025e06d8069012d1566191833a8aa30ee42a7c3190bb9021e03180b48103021c00680808a9b12244f44285834e0a122a1c329032514e60ee846d07b114de0e2831b03b114d617382828a670e6419481ea8a630ca40c7452b86520b540c7443f84b60acc21f452985aa06d2292c56b074a148e2c383b68a430f1c00c451f8b7e130228ec4990981146e2db84c0877703ac1dd4517878e0f1400c4513865206e2286c1bb0099142e12284e886ff0e541bf450988ae0132283c22d09d11416159825a8a07171c0e3855304511406081815889ff16e42cf44fd953a130227dc5810b72130227ac3bd087d0dfe192837e89d7003409144dd8736078a268c0d90099133e06d8069016913361c189ac88e311c407a40e181c20242238c027010e0e7424a844c889f0b0c160848e889b0a84274443981c20132219c01300fd10c614e84e8881710a410f44098726096213ec0e504f90986130804c8343068453b440381ca10121fdc0e10809081e15e82dc83ff081c0ff848e87d7071c11343e9873a07aa147c1d90a8e157c147434f892213a212bc34f04ad0f9e07283ae87cb0e7427443b5820e04a21d4c4f9035e0a1212ac2f904a90e3e0708094871b0c3c274438b87c6049215ec2bd0576123a108c28306320eda011c18b00a6008c0b48516841308242418210871306345764373800e271a1b8c02d02450dbe26c89e286db16ec2d643578b76165a1aac5bb0aed0d4e2dd85928503172c140423d8b6608f21a8c5c30e790d3e2b08558863715842a643198b1a162a18ac58d0b050be62c6857885cf16342b842b38b4e1682157c5a70b310a8e2d385648537169c2ca42418bae090214bc5d70b350a362c285a4850f174c26e42838ba21372140c5c909b9096e2e784dc84b3173426e42578b6211c212ac5af08e109062d484708017142c005423d8a0e002a11dc4d50a2508e624983e684471354280420389aa13f20fcc4d9047507de26a84fa83df135427f41ed892213320f5c49506a1079e26b838a83cb135c1c641e389ae0e3a0dcc4d7071106de24983ea836b124c1f441a3892a0d5a0ccc49506a5064e24a834e831f12541aa41798922133a0b8c49109a105ae26c82408297136411e413389b208e2004c2f7001104c60038a66825b12bc2a7412b857e0b9207ec0070e1503ce003870881cf001c38040c7800e1bda055c0070de902a600386ec814f001c374405f800e1c32028c24702f900d606a8094801300ec243847d0012289407340098076135426c803504fe150c01d8035152e1d7c01a803b0012) (ReplayFast.packedGroup 6 0x10ea159c6b50d0e1ac4359841b088a0ef408c849b13710abe26085bd055e0ffa12dc25b072e173a12dc5fd0c72183422283c10952071421d859f056627e41b6825b066e076a202c4d9044607dc24084730a0e079a143c2870bcd0f4e0db823905b2148218dc6910e561a4a173c54b03bd0a1e20283d30736124c29c82870c4e17dc1cb831a850f10141e985bf050e0e5c202867905ce0c6e222831986320a0a173c5f3074a1c6418c85dc850f180c2228397050e0a0c18d82e7072e10a433c89e70c220b2439687348b7f10141e98739072e16fc17b8601088a0a0c12d82e705661bfc31f83c3084627a416489e68b7f126426085bf06330c641d283b68e73180c3218397088a0a1c12c8739063616e43928115134d19e621484b10adb0d840f643d3880a0f4c14dc5df072e0464221825b05360b342b843d38bfa0e5c22286f30ae60f4a2a4c67913550f4e2a481de867f110c12c89f90b7215b40ef81db08de11a419f83d3097d1d0e24885388e8312340b545cb8842172a39fc499088a13f239dc4ad03ed1cde2e78259089227e40fb84ad0d6a1cdc34a470f89361c3a39cc641093613f239bc1190e6b07140ec45d3858a174a390c1150e491a6600b80110d311bfe1e0844b08751bbe23c84e88a6f14dc14346d38486073412e81f88d330b1c15c86d2880b1364122801d07221a6412b852d0a1611cc20281f68d3300741c882450d3200741c884d9048a0d3c0a887330c6218bc02687210dfe092c13886ef0c111cce1cb801c8e5f152c0ee472d822a06da395c44b0b9d1c9e16383cc8e4b0f0c21182388e3f0cc405981e68e2b120c1b7470f883612fa386c2730ccf12d40f74569884e15a22acc3a50cce156237fc1e7091a066200ec30500391b6e38681ee819b110c140401d819a091400e86db01ba1bfa36dc2450db604ca066c245003a033437fc9db0db711ec28540cd8db6033405b46eb93aa0f5a33cc1c50cf11b6e00e824507361a6638780b10a1a1a622e7c3bd0886173a367c45d03ed1b261ce830303260cac19483008d8b2a440ed81c50d49196e20f867a8b830e7424a850b89b2142a2c4ca0d0985148e2a783b689eb006403f871487730ee42c484bc89e3091c1a744a5831e1106031807e885f135c1ce84950a150fae2bf852286eb01d40ed4187888613d20b9c4a504a213c2042c0150022020a00ec01d08820212054c3c1093616ac2e04085828a0bdc042843f0c5602141ba82f7028a10fc31980a9154a2784192863d0c32071c0c3863908221064213863b0ae605ca0c3c3c109420faa0b9ca91141a2a52054c1a9085d02162498161085e012c0c381a7033a06a405c8301002a004416382b9010a06d40ba8173060a13a402a80a901fa03e40538a6515be030401087128aaf0c0416382b913d10dd61ba815f034e06a411141118222040c11c44fb893213ec2ab40db81b601a405b45c18b6e12fa2cac9bf0aad15be265882c8ad312bc2064415882a16da2abc3250b81110600e8441060a0c0415c82c702da06d400a8011010a091426c814505ee13a4231843f0ae61cbc37582f30e6914b626c827704ad110600e8153048a136418381850882124c36244418602101e008812684af07bc0b7c47309d100761cd816f03ce0c8423c848109121bfc12b801c87d71654296401d85ee0fac26b839b154a0bfc0a282f709d205cc38f82e5003a105c21f86df0d921b6c1d2840687d7051423581ef03ee092c224865b07d6155c1598441078218b22a9c4290471095e0b786ff0736079c1988489090211e4190855304ad14b61e0844b0881101e0e3852c84af0bfc12b86a30032040c38f425789ae0e6c2038aa505fe051417b82e5003a105c21f86210c7a186412782568aa71bfc1cd81e70912120423c832109ae0bdc0a2846b09d207bc0fb81730496112439281b504720b2420c8429067215bc2b482e70566154c2df844107d6119c1e084bd0d9d1c9621f82578c3218e40e383eb0782129c12b4723859a279a38fc30303691bfe1cd81e708f2135c28546a98d5226aa377ca87136226aa351c2d90c3704840da461393f2076a2cac36d0b3d15e6069804c8a070a042db8a94870f0d042ca81de82df0c1c1c3839b05fe135c0a282f70e420c0c281816f08e611fc2748173036a10fc315416f954a1cdc395871f099e135c37f871f154a1cdc39584cf09ae1ce40b787270e662a9426b84e905ca0d7c392847708c61184207862f0af218b2281c72106061c7c18380a307360bfc26b81450e4611cc23f849705ca13a41238173036a1bbc1af86130c361a8c22185028d471864396863c8c37125c11d85030886186431d8639038e130419183c10d45140e28184fd0c351bbe24b8731096212bc1b086130e76110c2818605077a0c8c377473b8c3218f431c824f05c6261a391caa50e6e1cac38f84cf09ae1c8c37fc49309d2091c0b98727036a06dc24584290dfd1c8e55287370e561c7c267838709ae1ce4393816f0e461cce272858b003201bc37fc21304320d7c37f472389ae13a41af807d0e65184e31087230c2505be24884e90b161cec0b7815f084e1cf60d484648e7306fc39c473b8b160f34247806f00311ce612387248e6f003c006815f009602d2398c4ad03dd1cb612783a513151cae03180848e4f034c0784725830a040c09347238886))))) (q (q (q (ReplayFast.packedGroup 6 0x94c32c4691835a04f2343c3b30ceb012c22d464f89321b92145c95f12ba0a2c4824083805e020a326c3a70d8d190e0328067091d190603682128ab301f42ac454583a2082a0b9c54502e50fae1d183ea8c6b097c130433b859a0cea314c91d126a10dc4974613877a10ea1aec3a706b9183e04588e08bfb17f411d440f896e103a1aec32706b9180e10b817889df09d422b820287af09d42778132822f045c1eb43c987921bda300c2cf031d17f6229846b0bbb068423240a5893e02922ecc4af084e05e22e7c3610d55173610b865e8b8f046432645518aa213ca2a2c5450e6910f61de843c8b2f0464327859686fb0f0434e42af864e0e84157837c8b7f113c175459f835a000a2cac9e90062048a252c4d9094916060368092851f0a3c4d243eb87260fac1bd45258a4a279a29dc36109a513d619383a113e10a164ed828503f108f600980170665053613184f481f703ec11e853b029915f64f584c08ab7124c1e1855a8aef107c33845718a1e04ca2b4c11302aa01322a5c3a50a3114861c985208a5f2384427809b117114b603e88b88a430df41d083ea8a3707e4287c1d303aa0062283c3c7022513d60fc848309e913fe38a846c89f70c04189419d833a056227ac26313fa052c277c1a90405129609989f5091d11b613181ee86eb0c84237837488d3127427e445183860762225c481068a07b220ac2e508250dd61ba818e880b041c09143d9839a09cc0fc4355839a09cc099435389b200640e986f8855f16041aa89f0851f0d542c041dd937216dc2368674822f11a432740cb882a130a00ec01d01960e741808017002a004416284f48197045c00e849506520e640f380cb095a1012065c01d0732045c19481e7092a142c1a9833f003a045c194839903ce0c0c1a9849509b20e6427482310a160c5419480b105ee12940c9800f02560134217872707b2095c24783bd098a0a3c23284490876167c37981dd038a032c308428f85ee06cc379828f0c460abc313428f8be20a3c065c0cb0c1d10be213845508220ffe0cf846487b30bdc31c863d01970e94065435387320ca421482d5036e0a1c25242b393f21732141c4b70796123a08bc2b3022e0a0c221835286af04643254353866e171c2be82f7134a18d2141c01d0b820a0a19bc3930c690a0e159811705ee12a4370869f07261114141431b93b627940fc4315892a0e7429c42b38566045c00e85c105ce110c12c85b913f20f3c19b42e7872617a2159c01d022e0e7424a850b09520cfc319839304b227e42dc831a83bb27e41a981dd062a0f62157c4a3077a112c37f82e3083a167c1ab83fe822f17bc08b801d05ee0abc1cc82d50652063c03a828d09b6079c24a82e7080a0acc2db84c10443126411042b3851a16742f886ff0bd90abe08b82af003a0ca41cc82d5031e01d427e825908d2184a157c445003a0ca41cc81e7022e0b54146818f00ea125415982e7080a17fc30183c10936112c157440589b2141c0f742e788fe125c29484c1022a1052146c3c3084627a2110c49b0c81045e00e832907320acc08b863b0c0204641b381930a660b2403a82e6822f0acc21784db003a088417b828d022e16dc21084c2822f0ef41cc83290b22151c2ce8451030e10ec08b8119023606540a684210a76172416482cb031e08f403a81c903b50a3614684c1141e126431c846b0c790a3626d85b70de616742a383990e3e0ca424a84d905ee077c39a81d900ea183423681c3031e10ec16b8449080a18f437f828d0c7111461cc832908a10b9e173857088a316442a38571062a077a217c2b3067e09644fc85b9066e0c6a19fc443088a17f219bc70f0e3a269c08c8a5708d6180a18dc71d09fa269c31e849b08d6295a18ac2c900ea063a163c1cd04de04ca159c42f00390a3625b86f8850f0e641948079806200b40c7401d850e0a34254828d003a01e414389e10602005c16282c704ae0acc21384af0ad2104c22a813a85670c1417b82b30892173c33742b388a20bdc3188305063611142e382970dfe18b2146c33f0039095e24884d9039a12c4247401d803a0a1c146801d00f20a1c12b870d05ee0acc36c86dd08860e4c39b42b38e1a11ac15982f7093e11442248337088a13f4182c3930c510076143801d09260c14180850b0d31007603c8287062a0072250c1cd02d50c5617b862908860e4c141428f84a20a3a141c283062a269212dc4430aee172200ec28700f21b5c36f86dd07261c74222801d0d21032e37f85d9019501e603c828704b60a3612b84a884b701e412b870d08d60bdc228844904b5095e26c8245051a095c296827500991146111843f84ea0dfe13b804c867727542e4429b80fa0cea03cc28700f212a417b829b0c7a18cc2fe839709fd01e603c833f8922142c146c391003901e614380790e6612a2065c44b094213ba052c1c50b56146a03cc733050e0bdc03c80a5072a13ec29084430b2902961cb8635014a110c38e40a58e7e1a5a03cc2f70a1e190c1928397044218f422185cf087e0cfc12c85c7032a01e42dc857d06f60dfc18f80cb014a14bc146870f08a1143e1cb86e70dc61a6c22181190a1d148634f86e109ff11142ca44a98d320c0220dc3a509dd0abe171841f055d0a1e143839b06da1424202436d816209dc0f3848103dd0cde34886950d26110c1de870f09fe) (ReplayFast.packedGroup 6 0xb241ba80a4894b13443a541d5899a02dc0ea84a48fbf057c3ae81a704051f761cd850a8a570e64295440f826e103a34bc69701211f6e4b7894907fa25ea3bbc21b05551a0613482128a630e6429841e983d22382041c34d010519f625781708b3f19f420e86808827122c2418487091a104c2cf87768edb069c3b647d98c4e0e3c398438789b60e1a080c3c7020208e20b1c16311051f5e12281328fab26a40c747d389ae123c3e8c331065e00623e7c567010606d211bc0dd046e01ba3e6c49507c91f2e13187c9848604ca3e3cac904251de600e85128e9325fc3a4894c8e571de4100469f8d2a1caa2b1c443088a1a7a17ac9e70ac60bd23e2c765091214a2312c0eb0c491f0e06f80b88f830c343c3463180fa18c2389c8ab0132233a05ac06f13f602d2029c0530e251ebe10f87ae8edb120c23d8487091a1a9a373c3a50dcd106e251841a81930bfc3b640ab89b202aa000c0c9000106ae23b81aa8c030e7430046d994721b62028c1bf00a1144e1cc85128ad3074c2b4435d89460d722cbc4450b2d1b1e12386c6829b090c0a6436d87560db2141c1cf0505196e210865a8f7f0adc160818e8e53090c28d45bf805a2812017c07f010200bc2a140d181a213b439441ab88fe122c24285be828306ac0a047bd958a06122a7c3a50a9d1eee229870a8a23022c28847b9837e2b14363451184a6072c28847b7826e044a152c24705491ed603581d68f0f06140bf82450eb902161a68084806f00dc3c3887e8f6713ac2b347b1869602023d7c20d041e06ac37a47ad91fe237404e88468f5706ac0a145d18f360f344fb85d084230e4c108433b88860cea042c02f010a0b7201bc0370f0e23440b488de8f5300dc0b285b085fb0c5c17e47a7807a1a740994761848e1d823d2c4b3095a10aa3d1c39d069d1e8616b86ec8f370054008807e8f1f1e3c44a888702c6223a3ccc481091a0832152c1bf05491e5e435886f09da21623cac24301691e4e06980ee8eaf1d5c482479186ce07aa105c48b08fe082a2a0c1af0a811e3e3c7895702ce249a3c7c16902ca24823c5c1010abd1e2650a82ea8deb042c09e46d1870a0c0235fc15f03320562356c1990dea05aa353c58b02bd08064058879040221ec558887284030bc41798877155e21d2036c201091e0af403689a906651a5e0358696818b03140c68350889f113c172455f857a157a126c6ad0da2093435f424f8d5a094412786a68d7b26ac35e4781848a1e023c3c78702ce058c440478790fa0594469478580fa17e2382c4910e091e0e06e80728f0308fc06e81328c5b01f4316477f8b2a04923bec3970bcd1dee07585e480df01bc05a4211874208423bcc16702ca22ba3bbc483091610323bac7750eee20340b188108eef05940b3883a8e03120c3804775901e20e40b488488ee7005c00a81d68ee30d9c2a146c1873a0b54360476f872e18523b6c015065e1c7626e871d03710e5630b83950c29186e16d861a8e6b0f1c08f85288b27127c2c987348ed701f4317475f88aa1192114c147045113fe214875f08c90e0606c80d309fd0b1616283810601162603a858915211bee26e86fb03711da621385fc8ecf086c1564765873a0b540c946f981be1be2055c4e102fa02aa3b1c8fd11b602744224761892a135c1cc84e88ebf1cec0d08a008dab0e8c34546c3805e064a033c06300ce079a356c6d50d86094c356475d8352057a3adc6af03dd1d661ce81a286af0d5c33e4757909e027447047558b16055a3a2c58b13dd1cbe14984e880ab02ec02a471d81be02d2313c0e30129188e3a2871d102904a6018801905a604a21edc72f07b506960758622821304240d2813a88cf03ac31341dd835a050208bc1dd08ce045a0eec1dd097d04a601881288ea704dc091475184ce0aaa3a6c243029615e4154474b848e2c323a4c3fd07e625ca3a3c10b027d1d1604f809d11391bf61cc86fc8ac715ac2b141e9929207a44af451189461444543473f92f225bc1fa89488133026c04c88368e73071c1204737837e1192360c6c10369184e2218612887b110c21e473389aa1662182c3970609172622185c88a870e642a1454f876e153c279445989661164101423b88d6114c11d84230bb91cb626a84e88d5f09b4135804c8d271abc42f869310d914961cb85248e5707ec2474727878a0b4c4f4400180a6000238ec09f0132207a38cc48b08fe083205ec329065a02f238ac3c7023e08e2088c11102bd060e0c18185036a06ec1e3815e8c8f060c0c281bb02bd0a1606b82848c3f187c4168647102d1b6607c86d9014d1c3e169832b031d1bfe27689288def1bdc4c145b192a616c448e46f981ca07e223ac47512aa224c0b3892488eb11d40b18169111911d64428165123d02ae07c803b08ea02aa37bc98f09da264a372c41f0d051b861d981e48dbf00c44f446dd8096070236cca310bbe059400f4595891604142ca46d781ba02f2275c01309d50ae615c80188d6b1ad44548819013a2282363c1bf03091ad635a8823013e233235ac099013620ca359c1bf02fa0aa4358c1a702bd11d6517847481c3083c070820a8d5706ac09e469d835e116a34dc04b07650a2e10f828a8d270bb4432466d92be25dc276897a8cc712dc34a848e8caf195c331824d0cd9011e34980468d2f01b42474695839e074400c469384a2)) (q (ReplayFast.packedGroup 6 0x147e15e851e866b20cc48682ef121100de01b809b0ee902663318099103502be359833480e702bc03946b38d66215417889808d670bcc17688568d23260c42c82ef130d1a2606480188d030e8437146718766079a337c3a10dcd19b62228a9e833f067c00146638e26027c04e88a287f711940d783fb0f060132328c15f0301026604c88248c9f0f1c0da46418cda0ab2309c5a505550fce1ce831287e30fc41f983f512e90fc64a283f1129d181e48b886d013a23aa292c6710a4a1a0a300c95b12b20bbc42545a5809603ba2b7c967109e0bbc4b7455d906e15bc41942f585c60bd2014c6c105aa0e7438784fb00521f5439a8040879315741e486628b3f06b410145958d820b5439a81210fa9146e222871a832b0b4416c801881f7184c0c3819501f508d6241875d046a080a21ec2c90a61087608f81b4814b029425d821d01ea146c21e40a5814a044c2ca81150b25165607a84bb043a16541b487f88b2b12ec2a4c3670f89029625d821d014a12ec07a84210879029608980a50226090612085e6814b13f41c880a489fb044c221871a8483110c4d585b5093e071412084fc8a5b0bbc42940a9864602a228dc0eb0c0d0b0616081928a1b09c43f544598cb6167a064c39b01910f561e28640846b08d43b6432b865618020d9c2470d6503160d987a880b3016406243bf94621d12165c2cb077e0f52210c0eb0c41029626185b70a8e16441de80a50b910cd64c4885b05de2612120c3bd04b60cd4120441f84ea1162153c095071e03541534415893e126c35d441381620b6c0f2848d0df10b6e05881e284d314340b68780801b091400a800d0ae2146c0a880ad0099093e00e81e4849b093c12641d588f6104a0c8c3970c11034618f80d0826f111422186888227044c20f85ec8247037c0ea41138832044c21085ea8227064403681130e4a04542a485e08227127421081130cde07142d2411380da1084328407f80960eba036c52d00da12d426a8113092612ec20c868102461c540908727026e1a5400c89a9091e0ffc1f082db00c214c403f41378786106439389e9082a04dc16941238d0201b4089852d096a106427585950d2201fe0368113047614b420c8727096a12ec1b38123043e03d403f864e824708ec25a82690b8a276409146c985aa06da348c39910220f8434846818a5a044c16a86c88c830b444f4417d8b1a05f229ec3c30a7a0adc20a452d8a5a01b4089823b04f212d426a84930d020f8401882d10d2a123c3748279096a10640f786fb0666004c1ff86408df70eac026468184f21a04374c27b00991a0613c823b096a07bc20c879101c601322bbc0e3042514b625d835f022601b4340823b083215dc11c87590dd2018410f852c8dd312ec0368113047610641e383ff0916122424982da8d03106411d8239078e0ffc2458279096a09a42e282130f8e023402642db896a135434087ae84f309e422b800485a70b4c16d46e585aa27a2364c419036d1a4e025850082fb04f40cf817c85230a4427442db87860b6c406469188321c9c24989e90912121423f87f2841f023410746738e2a1f040db43ff827a1a441ff4585874a19ca03fc45b00c201fc0168692824710642c289e900621a5409182128b0b122c2c24693883206dc11c82db0a2d153624586fa80db103c25d806d043e1fea22dc84f1172027c482406d80da1b9420c8113081e153424986c903121d7c28e85b70ad61a4c16480f306060c2c21884650bce116c374804b0dc217a2349c9e903561a4a3afc419022601b4207854d010222e420f862c8a9b0b542a687648d9301b4207811309261064364875f01021e44079830b09d20a7c35a412382021a4439b81228f2306dc4f4848b08fe16161e3858504251b2636484190f220b4416c86950c9e11fc11c812302021d7c1044791836e27a42ca847f0c9d1d7e13287ec8eb310641e9c1b705a20f4a37dc59504711b2615684190cdb1cdc2a082a48c9f083c327820c8b0b1a442c284648c9f0404355406d8976044c327828d0e4a00c41e184b70926106416a82d106be105434a81370fa603cc2ad806d01ea2022327c28d0e4a00c41e184b708320b54168835f082a04dc0798123081b091c18585988227044c32d42678f321bd2089c1130102200c18a8113010212dc401875904ce044c3dd87f709760d9c3648477075a103223bc32907321bea089c8030eb2044c25d836908ee036407186b488ef200c3ac826702261eec3fb84bb06d212dc206c40d08921ff4327440d81e6106433684650fea0a74557830b081a11dc2744759883206f43af804c822712ec08983670eb1044e40184bb08320c541ce82d7059e0c3434a87b9024a044c4d4879082270f2c08947b9848e1ee2207c4bb06cd044e09b840f1376044a408c49509ae0ca4247480f80121b62406c4951352198a405c279009920264e886b4900f09bc138804c900b0ecc06f81e2900712ec10f83670ff51ff61d287f68ff703d43fcc77b12091fde210867e8feb1bdc17987968d871b0c0f5457d89320e4c1d1857c8fe716fc0c747ef8312084a3f6c267009905762c5815c8fd7073407180df0d5a084a06dc0db04251fa62278410894b1c2c22b8269094a17123f2c4d50b1f091c3e6443d86ce241214bc58f052e10f23f1c0730f4200623f0c1c70b2d13464e781ee814b) (q (ReplayFast.packedGroup 6 0x4740a8801d058a043c07c82ff09ae061402580e301b205642c5800f09ae100416e818b08560a0c0b4418b898a131c3ab4185823a054400e810f009a0ecc3d284ee82d3029410c835704b1055626b839b023a03e40a884e908f60c6c0aa801d0df201320a8c3850039043e07c811d0276055400e86fb01f2047417f801d058a04ec0aa810f001e135c0268a770df21ca4272858b02a212bc25b8165814a17ba0a8c13b02aa043c01e84650df2090c0e0413b82b2067439e411d81f20e6c26b811d09d208bc115823309ba0ca41978151062604ec16e4151873603e408e84d709d208cc115822f008204ee00789f309ba12041cd81e504061a6c35f411d88f20e6c0dc82db08e611ec272804d07ae0eca07cc11d0736091426b84e9082603e409d8151009904ee23d87d7087e0eca098c2050de9047607c82450736135c1c284e9048a11ec37c81990e22276a07cc01d0736135c12286ef0371039e13c86e90009035e3578a0081a31b741fb40c189120f840c740bf8d221e5c37b82ef132e13b44cd40a780121032050c0970c4e16040f3408f91aa20f404e88f6810713e434e40598712016429f4061900a0eb202bc36b0601015633780510b55013e12d82e480932524423804911fe03bc06a88dd013622d406b80f50b4a0154444879d0f3e0a943d8844d0a7224fc0278717011e059448d85831279013e02488ff01de035c4a0879d01ea1e7c42380d511ba026c45a87b1089a24fc0c68081069a250c4e2894b017e0154444804f0a2a0d44179831f129a11744a74055809223fc0778847061a250c02488ff0f3e02fc06980d901ae0354478894b1282237404d88b508e224fc1838057031a251c1588317086a0bf2029c5270141012642380e91292027c45a87ad00c2020c2dd879b05c90116256873b04fa080a021ca1509d60cca01dc4af03d9009626e801f844a1f42004c485001208e44f4830d060600ec4078a4300b5002626f84d902c2007c5528009023e05b41f181750d621d74189811d05ee04c4073805501f2029c021831d004a0304029400989b2007c55284e1090a06d418681850606002200fc4e101a20c1c00f804508ba0122068c4630301033e1cd8598818f01f41c3833c804315cc028876a8037006c010881a81570e94291841a806b078404580c709960ba4055803515322194486809f1181031e17480ab006a2a6448888c3013e21a2055c8e90996239201bc03702d2198a02ec00f086500561b583ac80230da445c4007802a005c26c84d509ae001c09d80c7002200ec022800904fe1ac436b80f90512062c0558a1502c201740d784030a8210e407e80cf14c60c5c5114049886e010a008c0c709c2135c242847d09aa13640088015002e0bdc4f082b90262039c176830700be118c22e80f90db2010c20b8a6500920ff412680d10552270407e413b89ae135409f8561154204ec1f68049007603e402581ad14ca010c1d880d101f9156607585588537151c2b581db08de0a6a308c121023e0062302c2170962087a2e8c2490efe05aa039c08d00e5041608287b4805700c401586468b8721344288377104d165e2cb82ed05e620c20cac0e30d2d00ce0ca8032847b08f408345ab874a1a02023c0470cad165e48382f1105d151620e85ec850b0a140cc41dd8282077450045179132204c177889684b31c3c4954027804e09621e5c5d1091d054e0a983ca85eb19a417a86648a0716343558132806700cc0da449f89ce05ec18944478e2a006409083d2843b0f1c10e44078912186c4d440398f3600e21dec4d7073613c21dcc4b7051a108c392853d00621d4a143c32909ae1254143840486eb06ac4e189e8806700cc28b426785a20b6434a4241876606e205ec9b5017908262238240840312c42488267041105a6100872b02d222da195c79b0f7d0ace34b89f70121096e3cd832a84b301041f9424182320902129c0df0765090612c82b30dd505be23e816e83671c4c3f84191802e101a028c0510149061e25d842a80a3044c0288191092a0e740c389d70366061c0c8839d092a275c02883bd04b60b2425f85b70a8e0e741ba85ab038a18420c3c191062a061a0d9c49f0c210646120844303221c6a0c3c187038a165c2ef41878be61f843024051952a16dc2c886a1022a1cb43a28a950b6e1644350811508861cb4123859d097601443638145030e0bdc18781b30f9a00ec2e1876683672a542da89af0b6e140c2a282470932135c274847903721c741cf801309e606cc12980e90ede0ee2281c1910a051d1626c824700a21b1c0a8830f09d218d423d874b0af207e239ac21b05491cb654a85938b6e16441e786f30d4115161828280846b1bcc2c94213821e08d20e8c1d104250f2e1e58544816b02ec05a454f86561f8a068c19b01a1128e251854e8e270bbc3f3470f907a0bbc49645d38ee6174a373c09b11951b8e19187388c870c9c39c45a78c861f3a2a2c1cf0f6d14162a28ac90411036e06d8198842712d410943358ef60cd214bc39b0e5908a613d880a842709ec0468212844f0a5c35041cb839608a20a3c147044e169c282425589560952295c4d50b161f7a12ac25509e900a629580288b3f169415443e78e760f9c500414382861eac2cf46bb937628bc10140dd86d21ad205cc0b901ba037c0f746b3943613ea331c72b1159) (ReplayFast.packedGroup 6 0xbe4279868b05be092c224819900e2147c05f41c38e420ee4392811f07861a8c11782250b6e151c5428493096e15ac03684bb03b211bc0e187d3072a08ec211828d0c3a0d7c1d682c9133e0ce4326422f877208942db8547078614a408a8493096e047c203822f09be1144247422f878614a408f8115044a16dc2a3806d080e08bc211805e845f0f0c24984b705a6123c24681c30b66063a115ca9d044b01b426142098926169a0f9c96b0a5a25ca0f8c49307c9079623b8530838b107411241c1870215920a3c445038e051a0dec4570379044638a81110eba06f60dd8464832f12fc2db8547150a185a0b3c07d053505262b384950b7d03162d880c502ce248a05bc0b70f2a05220b6c3ab03790526239829682830e8433b412f92fa0fd44b84127843e00ee04080f50c4a00ea086c6d304ba1e4c3a540ff88be0aaa074c2650c25022e1cd89d680f705b4358859f02bd01de03c812680771dac4524035874a0792005ca070bc2022c00580751532017401a837111b21bcc01d82090bd900d650385e10116002c54c874f0b1e08aa005c0e9140e17840e2822b0a6617a4117807b00ee022c25584f5038205042bd82b5021a07c40f9819701fe002c0a4812f07da0fe41f78034845f14cc2f485e10116228431383a1118908ae0748a070102067c2f085e7011614642a588a1073e17c45368730844b0e5c19d420d80fa1822104c08b05c60ba44728a99118103a6074867d05d215ba074c67d138603a4171896e81d3134c214817109020894115820d0cfa134c0748419041219ea115c39103261df2074c171092e11f433e89cb0d06192412383a5069e0ab4152839101d2092c2a842258cfa089432484d308520b2410684190cfa281c329867b038a04641ed4225848e05c423e830b069d08360b8807509020fa40cf420b86560b92103c21f0a5d081625a824507b209cc1aa870d01be0bec10141fd84b61aca0f2c3a10c6d0706157814106f209520d8c587077506be07585f6818f0b34063419187aa06420d6c1ed0c0a134a006c4290cba00320cfc07d0bcd05462cb8150833b11fc3724073866201ca091c1230f8506363eb803d82da00f4232410f84fe09143d3810e814f0c44363400d8e6e19040df8247092600241ea87cd088e029c10d808109e227a41878489091611fc0c083fb03520034353418b8926275a0c2c3d5088d05a61ce859482ab20a4176882a82a3244448582ef106d050614784f48277000418041318a120eac3ad403b884a00ea08ec70d014a1594131845f0445043e13484648207027c37340f985e222f2072c6df0471036e0e680da81c71e2406cc2eb13860b0c0da40b38dfe24c2018c3f10e91000e171863e800303e41cd84d70002049427584930b3214e4018801d0ef2093c0dc80030f6608c4116848107c61e2c0c4835b06c207b410c852e8063000407c84d7073604942cc80b300060f8c249853900622b0406c836d0a12013427f827902c90366030838314121742059c39b09ae000407c81250b32124c29c8a150da20b1405983df085205940e6848f096a0ecc349811c816702cc2e88a0904e6043a059c1030275000e322831280030e6c00084930a72000c06c80b307a610a40b240d98002000c1cd84930a7202942f784290aa606dc244803386061372017c679043d000e001839b0002124c29c802f036a06dc403840b041500be0e6839b09ae00042cc830305a20b6401784dd046602cc2838018805f0e6c26b80010b320c0c16882d9006603e42408489070614342b483b3005e09e40ac40338e3e07940dc801904660892001c39b0002135c39280f90b1a000c01780b1016603640dc851309121f3c0da804d061a04d401940d987361334026827900c100be1cd81e509420394137804c800716342498699003a1b4416284a104de04c2000c4d70736036401782ff003a1b4407185390002047400e82c502ca038c0018483095e05040b540038006067c3a381ad084e119209cc5c70cfd000606c802f003a0bfc3688001023b201c250400180020e6c06c802f003a0bfc36880e30a72013408e845d08c617540d8411d821e05ac24184ef0765043e1d485dc80030364017839b003a0bfc36880e301ca128407c85390dba0c1c10b86f311de24a448e89230002220a017c0d9073600bc02580b1021e29dc0f2402f81b203e41cd804d005e047420f824309ca115426b86e1046208b40a88139096e06c423187e882a311540a8842f095e113a0a8c0a504320d5c314411d81b2135c1cd80f9069e13a4163811d04be086405283570f1900be02680d909ae0e6c07c81510dc200bc23d823109d100be1cd80f901b2135c026815102aa1b840c2816908ba118c2158491069e08b40d8802f027e1d1c00783290082081c189402f87361b8426b834f045a117407c80d901e202cc0c5820d099600bc35a418b83fa1bcc314416981f203640c2839b009a05440aa86e102d2201c3f7813507fd061631a87c882d303641cd80f9009a05440aa80a502d2180c22c416982d2085c49941698c060d5a0aac4810481054613c84ef09061e9425687cb04321164052835712650476274847b0265043e058874105b5038e272847b13b503660aa822f09ca04740a8801d021e036416283030736135c0c985310ee2109c26283ca81b30554121822f09ca)))) (q (q (ReplayFast.packedGroup 6 0x13542498a030736275c0198481000a004414a89c503dd0046031839b09aa124c50184bb01020da401984810082028403382910022183c1064041852605b40f7403380ca0f7403184bb06d20e6c26a8493140600cc25a80a100820a741508756808312ec249806309aa280c1cd806506d20f7401986af096a0b6429c808113ae019c14f80410b4a056c23a87850021019e25d877680670e6c03184bb00ca0da416c84930a72032426a89d7091e1a5410980330e5e08dc26e830908ea17cc3c286a8806701941cd84930a7207bc1d5806f0065019603184bb036a11fc1b186af03de0194080862680cb01940808aba80cb06d423f83c3078e020425d8719028607a4106801080c70e640c5802680770d84005403190ce239c04e890e801310a4004800b03590026004839d06c10026214800907aa00c426485d7036e27a42758489090a05240608360806310a40bc819d0a750026004803100e611fc2b6403180e601ec0d686e506c100be25386e280130034039872700121e8c16a8169036e0e740c2817b00ce13ea006c00d0076124c30583ac801b08ec00683af0076124c14b400d80e600d438a83ff022200ec399802f00f60eac04380a500ca01a40c0800d08fe018a006c0730e2a0ffc26a807b092627a44e18031091e101c0064069861e1cca032c715036e0c44323403b806a01cc2738111007608e40db848908fe00f4186817f00c7118406e403d8606018201dc07302ee119401d83c30d0e01cc0de803d0df6155a01ec03b07c2127a01dc07302ee119427384e1005e124c4f483030076123c27b8060807701cc0bb8aaf00f6119409084e1005e1c542498481080e1f442af83ad00fe0ebc229813d03a20294006c00d00c500be0178073091608e424684e713d20c0c030807b006a1c54133810500c900be01d823b00e6120c06e80830e2a122c0de813d006a039403d8493007a019434a85050e4e00ba032c21703ae003403283670a5d00f62458483090e065201dc3ad090e033a01ac08b00e601ec06c823913d200d401d853d095e12dc55780a5022a104422486550cd605cc342403b81b201cc11c808b0076064401e406384320d7c39f863e807b091403980e5047200f42b8403b80f600ec03980d901ca08e404581910a1e043a01dc07301b227a404584d900f6124c0e6803b00c61c9c15d82bd04ae07fc0fd835f0211018e13881cd00e6039411c84d900f6124c308811f047e01c403480630d3e036a08fc073007a08e2084c0f50ead00ee0e6807301b208e4045818c806b01cc1228715006a04fc0e68502806b01cc07289e9048a1c5401a8561021204cc2b882b703a900d6039823913d2136438a807b0926073425b80350ab60b4c2af80710d5a290c2ec803a81b30f0c045824509161e9c03984930a161194134830b036d022e03981bd0116047c245847f01b20dfc0f740d9848a036208fc07313d2124c185850a81bb04bc232408b89261f72039c15f01ee01ca043c4b5038501ce214807b010e057c0a983e3023e048404580c90ee21a2434a87d100e6087c040801080e70e6c03a80730ce2133c03a80f501b9022e0ba8423044210a4043811502be08942db854702a616d44d7857f083205f43be808b045607640cb846f07461b54216837a82fb047c20381a082a7057c0ba82250b6e151c0048087022a10a403d8245040a07340a9817d03e20d7a0bec1df00ea087c22d4175885217ba0afc42901e301ec0b240db81e2187a06cc6f9075d021e03d842902ca021c12280d9036a11fc211821d02fa000440380da82a709144e4857901e20a1413881f8810f021c32780d9859205d40d381530852108c03d846308ba03640bf83670b1a149410f87da810f05d40a9842900f60d9c0d481b5030612241e284e709f6118c0bf815f009619c404384cf040d06a62318175059210a40d3836708461df420c807b02fe057c35882f513920a2a0d3c4290a9105d6211830d036a06ac0ba41a186ce1d920bac30d085201ec1b3821f0add054e07b842902a61f1403d80a5024d04361d5866681ef1174073408b844a16dc2a38a850c3901ee07b8209043a022c08681bf048e124c004838d0d8e01ec0c040f78116043439b8715037e091c0d0807b0ce5022e0d081a70e6e06a404581bf048e124c339817501ee13a4185804d051a19d20d3c4290e6a06840d3822f04c228d2117c209048e124c36381b5090a0e32104c3e3061a1b1a0d0c247037e060424980090719022e249808b017e124c4eb81bf048e0c2c026830f043a07043284101894a0012006c4290cbe000c0068216800708ec002802706ea173c1af821b12f225bc0898002800b0684080827b08ba0012080c4b5020215340d081c384f615dc33341a184f20132080c10104760ffa0a0c461025f080c0d081f6806f0bc41768860806312cc256863f096a08643818031009213dc0a0812e804f0b54013402d806e177a013c0270a8600b40a9c42906cd00b624980270a620ca437281b708fe00b40a94027895200a401383f282a7135420240bf809609ac22b85a8806b070c26c8493078612dc0e6848f006a0ee405f8406806b0ee40e18493078612dc0e684bb0d4602fc3e9820506be00d205fc11f02a500d61d684d9041202fc01a8631118902fe1d68035093a136424981cd091e0c8411285b5135e) (ReplayFast.packedGroup 6 0x49418680850059010e14c84d0807f009c256801f007e09b41d786ce807f002c26584ad1402134407f40258076009a00fc027003e12b409880d6803f007c12480da803f009c1cd84d509e2007c0dd84610089007e013839b09aa13c425680c1008600240ee805108ba1cec1d5806f02fe00fc183801f016a0092037c4ad09aa01bc194807900ed01be10b8361139501461cd84d509e21732021c027095a032c19486bb0fbe053c1de804508ba15b2013c02700860592013c0c101f60f04028802708b2001407c80e30b42031a028c0c101f60f043be804100de051c02840c7950a01ba060c76900e1029e060820280f71704080804381ca01ec002824706d203cc03380cd0102010c06382cd022a029c45f40e58ec2041425283ad01ca091c07e87cc820b06fc12387610e6a1f942f48a110f9a02ec51c830706e50016002863a80e700140394101800a049a07dc0050c7d03e6002835681cb001433740e3800a158a066c0050ed501d6002833680e300142f7406f800a1982028c0050c95010e002862e805f0ca42f44011821a0132002c06f002200bc0028042805f00bc2f84011802200d4037402f802215f4071401180a217ac0178011044a16dc2a385e3150a0454038402f8bc600bc24c819f0b4500be01785f080df01442f5406d8a6217a2028c051044a16dc06680f900de014411285b70b3a151c2c8806d01f2058407284fd09b60b2c08b811b0b920b2408081050a62079403a82f703b6072407d41058202014411285b70b22172c30a410180a208942db84fd00da16442e482c901ca151c54880750a621df2072c051044a16dc2a385b50bd2178c54282e701ca0f4423440f980a201b42c9822481e306e42f440e78dfa17a2072c49d0c85038e00085e880cb25a44b2837711e500de30f84cb0132054401b82f3013e03e201bc065006e0ddc0aa4037806e219a032c85d05da218a02ac05500c9036e02a829681b3015415940cf80aa1bd2065c0550a55032602a83c8818b015414840c180aa048a05fc05502b902d602a80b4816f01541df40b380aa1d52054c05506a5029602a828281470154218408b80aa042a043c055057901e602a810680cf0154274404980aa123a019c1f50e0100a610581f280470e6c2f440118022008c25d80f102261df4019871a80470044033802700f2108c25d80a505120b540148a1b07e6118c07184a9010e193c10d813f0092096428b80230c01021e25c828680f30154008872700ce1b2427580790912121423f85bf005101e6372801080cf004425d80f080230144008406380aa01e41da40118022018c306401180ce014400880870b6e151c2b9859b0c19019e0338051002218f2033c08b0a3a019c2da857506ba17a2050c0550a71022e0288011010e16dc2a3808b15221aa400086a481170ca41cc8075081e07aa043c51d0d79020e17589c3058101fe02a850a80e3044c2c486c080df01542ed406383c2029202ac07f00de01543668aaf0fcd015603782f30d9a200422e80550d9a138c23984790256018c030406f80de1b340d9406f89221254037849505e21b2c02a84e308f22004181806108ba11cc031c06301ee1c1202ac4e3092611cc248847900fe020c366807103660b2418181b90fe20bc4400845d03ee01542d5866f044a16dc2c885c880e31b34041807f09c6124c239849508f22abc038845d05ca07dc15f81b90fce16ac166858481071b343ff407f892212541b1870680e714dc32a40718fce0bcc400406f86ca1fc202ac49309220152034c0b3126900be037802f008600360028279001a1ba4333402f808608942da85b700d21df431586390782126c140833f00e20004017861880e318cc1928739040a1862034c069008501be2f38043044a16dc2b5877d0e4501a622980e680cf01443064041896a0104021c0110149010625685ee804316c4062816311210046010807b002100ce22285de802300440338021022601040218305047600ca021c39d0d820b540fe4041804213ac0208aad0051010603380210082124c008806900860f7c001406982020082033c0210082124c008824304c611b40a681230405010e27584d5047a010c2d64041802202fc24180210082090c0a687cb0006056400980b707021be408e404182260084013877d096600ce019871a804301bc03381bf0e6e06f403884a500d2044c12384bb09aa1f341b380410042231a038c2630e9a070417d406f80d201bc0288415098216e432d82350022014435b8137081101be033806d081e0494379893a80d317f4033c1870966114c031406589aa174c180404180a2105403a84bd0b6e151c362401180820eac284804102da2864008870b00a2127403284bd0b7a0a8c306806309661aa431c8075087a268a032c77d00820eac008839b0226019424e833f153d0196123816f0a12018e3578202808301041cd89d708e61d6a020c39b0082018c22486af04450106008811303ce0cfc020406388d6171400080510022028c1cd833f0226105425e85b70b3a155402081b90c1a186417b81cb06fa10ea020c3290efa1c6a019c033088a17d2019c1c7088a17e405485fe8023018c008811509260e6c4eb80330226032a019c1130efa146c3c2401180c61df424984bb02260e6c4eb808106d2004434788c70c5a1e1424d866c8023)) (q (ReplayFast.packedGroup 6 0x5c00c801b0042013c0044021872601f419380ab063210b41f5401b8016005c00c80150726004c1a6834904160c34018802100fa0e8425180ab11362674290819b063a006c0614021802a24641d185f0803300bc00880170016006401e8061025601ea00cc03f0256005c0058019069a01ea00cc03f060601b200bc00b073a005c017803503261b0c01e844101cd005e00a85f107260e8c1db886b122a161c04f80eb0a8e2a44010400580ca0012009cab1000900360068004801f014401d4005800200a4002805f005a0d8402d8013002e0d14007804b019e0b3c16b80190d2a083a007c00f002e00b402d83cf010a00cc30f800500be036200bc02d05d2002c03d4013800a00b4174805b06c2017c0098017039e0384045813506860d140178067002a00ac0448023000a08b405e402b8312008e02b8038801f01442f8802d06c2001402f8023002a1a6c007802f019e282428240238cf60e9417482e312e1001603780970c4e16040288001071e024c0358709000a11742f880690056011c011402b83321bca002c06f071e00042f880050bc209440214005805200144b14023804600aa023c0470be20e8c4b0406f805200b4037800b00e21e6c1a682eb00f7020c00440718016187a037c361005b0154016848100f617c4174856f06160c0c0308977074e03c2003c055000d000e001806e80830104038408d80060692023c003008d02261008070810f000c210408380061dea03ec00308cd01ee4e5807080f3000c36e4077889601c203ac25700e101ce0f6807080cb131c038405f896201c2026c4af00e1010e00185e48077000c3104033800603b2016c17100e100860018658801b000c10b400b800603d2004c07102a21064265800d0aba0bbc4804007873a020a001c0710076001c004830d000500260108071000e1bc4025800b0012132c2648349068a00c402f8315069e00b4059829d0f1e177a016c4eb00f204a2010c071001208540058095000e132c1a4834d0062017c1a7829f01310026003830d0042000e038800b000e0d241238009037e1ef4050800280531764038402180e2001c005805b00620d241a28009024a00a426284630e8600b415580b7004100b6038800b000e0d243a1834d068a169407780b301aa00b2014c1250de624ca003c071008601b400080150016001c265805b005200241ce84f101de049406a8032805301c401480710016001c265846305560e3c026404380e2002c02185a5000e0d2c02e84cb00b60c5427884631436055c1b880218042177a021c00700862a64026c0710016132c00482ad024a1bcc047404380e200a600580070996118c07487510099001e038800b0cba001c23f84ad095e1324320802909ce00441a589e9054e00540928033808617ec1d1813880530014014400780e205e4003829f09ce1974032820b048e002409286f300661d8a003c0710cba001c3e64065953216040c7403380660bcc1768840800f135400780bb000e005402b8372800b0014038403980720192037c245035d014e03e816700a5016621380708073170c177803880ab04b40384051801201c2022c071001603d419a403f805e00fa021c83d11aa026c458403992e223d41bb896c806f021c01c403391f220fc04e88d6806301c4004803100660d141a48001007900ce038812d006d00c601980e700620c0c1b9403180620e740388419006e16bc32e80a1018a1cc42f085e30a2217c2019c071083200dc25780bb0062062400585af068a0d2427880a1014602fc0224031883201c401b84af000207b42258349060600c40138253007d00c60388419006e12bc0f68aaf01ea0d340008015006606243bd8031008620c41ac881c80870bc4346403180620bc441a403380e200dc20c84af000200540f68303155e17641a6844b05ae0dcc0218217083200cc05280c9011a153a021c071006e2abc020c42f009900fe00880f0806f001416a8458800b15140024035805e00440f5402b83ce17a2013c1e30bd1009605885e8803f0bfc2f44011873217a2007c4d70bd1000e007802a8003004400f800100060f9c00881650022007c012814d04c6090c0008041014e11b2012c025096a12b403d801e804b004400f84ef00060dfc101400388ba000a008c0f70005003648184cb1219000e0068003000b00242f5400380060014006c443002208442f440038006003400f40118006007c13c8011000608a400f4003804e09dc001807f006a091402580c10082080c0f7844908c2022437c814b03a605141878787022a00942f54003804e09dc0018731007e12b428681790382085a001c003004e00fc2328277006e139c1b6807500a213dc286804280a301040f7403784ee012c26a806713fa00dc1c880df13ea140438682390087038c07c8072807f009c13b846104460374241804b011205ac1b780d0806f09dc02589fd01be1b6a013c04d08ae09d41118001075d00962a28226803f0094013801f08ba0f9a012c027095a05e410b801f004e12b401287d9007e0154028826d075e12b40bc80430bd202e400584ad01820ba40bc805909aa00dc1a580c480b313541a480c480a3009c256801f004a00fc0bc804300aa28043a589bb0282002c3ec80c105d200243a58125008a0fcc0a880af14361bcc311805905c2210408188b2808b) (q (ReplayFast.packedGroup 4 0xc166877d08860c8c29a40018002001c00740018006014400080070c56156431e4007800607142f34005868215ac0d8400380060034004839d00fe01e2001c00d00060014008804d000e002426c825b0f421bb4054850f08ca02b402483fb0d7100361ce801104160102001c00500220134039834d001a0a34005834b0416054404380090006046426c8007048a018c3cd8001027601f4030803f074e0082006c00500220134039834b001900461748011001600140c480130062006c303401185d200440008015001600140098017060600c448c891306ee23b200bc011000200540288005011a021c1d082e3083a2672009c00100a20044005800500320544046841d010d004600e80070022004c0138009003e04ea009c009004a00041d9400d801213640334007801600142408073068600bc03b80010416005c00c4005800a004c0034005804600141a3801300890016006805d000a00240e684d9002600dc1ce807503260f7402a83cc8047004c011802901a6062435a40298016004c1ce81a3001200340e6802304e206641c580510de6020c47d402380260e740f5832d012200cc35a4021926e210c1778938803b002400e803e80130004004401b80260d340188098803300541d0899d132a0bbc43840178062020c0a840098016) (ReplayFast.packedGroup 1 0x14400180070efa000431c80590016010c31585730102021c02988ab05e60012003c0030bce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20014 : (runProg 6 (evenMask 217) (s20014,get4 s20014 0) p20014).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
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
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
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
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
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
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h20 h28 h30 h64 h76 h78 h84 h90 h102 h104 h107 h117 h120 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u102 Z2059 102) 104) 120)
  have u100 := (R u120 (R u104 (R u102 Z2068 102) 104) 120)
  have u112 := (R u120 (R u104 (R u102 Z2070 102) 104) 120)
  have u72 := (R u120 (R u104 (R u102 Z2072 102) 104) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4049 u14 14) u20 20) u78 78) u84 84)
  have u67 := (R (R (R (R Z4050 u14 14) u20 20) u78 78) u84 84)
  have u5 := (R (R (R (R Z4051 u14 14) u20 20) u78 78) u84 84)
  have u69 := (R (R (R (R Z4052 u14 14) u20 20) u78 78) u84 84)
  have u12 := (R (R (R (R (R Z4733 u14 14) u20 20) u76 76) u78 78) u84 84)
  have u26 := (R (R (R (R (R Z4905 u14 14) u20 20) u78 78) u84 84) u90 90)
  have u36 := (R (R (R (R (R Z4909 u14 14) u20 20) u78 78) u84 84) u100 100)
  have u43 := (R (R (R (R (R Z4912 u14 14) u20 20) u78 78) u84 84) u107 107)
  have u48 := (R (R (R (R (R Z4914 u14 14) u20 20) u78 78) u84 84) u112 112)
  have u53 := (R (R (R (R (R Z4917 u14 14) u20 20) u78 78) u84 84) u117 117)
  have u68 := (R (R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84) u100 100)
  have u44 := (R u48 (R u43 (R u36 Z2247 36) 43) 48)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s20014 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6694 u44 44),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1381,Z2642,(R (R Z4935 u14 14) u78 78)⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),Z6906,(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,Z1602,(R u121 Z2956 121),(R (R Z5185 u20 20) u84 84)⟩,⟨⟨(R u65 Z840 65),(R Z7445 u28 28),(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R (R Z1923 u69 69) u103 103) u117 117),(R Z3261 u128 128),(R Z6000 u68 68)⟩,⟨⟨(R Z1126 u118 118),Z7769,(R Z1126 u118 118),(R Z1126 u118 118)⟩,Z2332,Z3737,Z6340⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z6754 u28 28) u68 68),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1447,(R u36 Z2680 36),(R (R Z4985 u14 14) u78 78)⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u44 44),(R Z7049 u44 44),(R (R (R u12 Z572 12) u28 28) u44 44),(R (R (R u12 Z572 12) u28 28) u44 44)⟩,Z1646,(R u57 Z3029 57),Z5418⟩,⟨⟨Z909,Z7510,Z909,Z909⟩,Z2083,Z3385,Z6076⟩,⟨⟨(R u71 Z1163 71),(R Z7851 u44 44),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u48 (R u43 Z2402 43) 48),Z3806,Z6416⟩⟩,⟨⟨⟨(R (R (R Z294 u69 69) u72 72) u78 78),(R Z6799 u68 68),(R (R (R Z294 u69 69) u72 72) u78 78),(R (R (R Z294 u69 69) u72 72) u78 78)⟩,Z1499,(R (R u53 Z2745 53) u61 61),(R (R Z5050 u14 14) u78 78)⟩,⟨⟨(R u7 Z707 7),(R Z7154 u44 44),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u65 Z1700 65),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z5513⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z7588 u28 28),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,(R (R Z2162 u44 44) u58 58),Z3546,Z6188⟩,⟨(R (R Z1229 u72 72) u84 84),(R u57 (R u53 Z2518 53) 57),Z3864,Z6508⟩⟩,⟨⟨⟨(R u65 Z415 65),(R Z6860 u68 68),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1582,(R u120 (R u104 Z2914 104) 120),(R (R Z5113 u20 20) u84 84)⟩,⟨⟨(R u71 Z748 71),(R (R Z7253 u28 28) u44 44),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u43 (R u36 Z1770 36) 43),(R u126 Z3199 126),Z5826⟩,⟨⟨Z1076,(R Z7738 u28 28),Z1076,Z1076⟩,(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112),Z3620,Z6260⟩,⟨Z1341,Z2596,(R (R (R (R Z4906 u14 14) u20 20) u78 78) u84 84),Z6600⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6712,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1388,Z2649,(R (R Z4956 u14 14) u78 78)⟩,⟨⟨Z493,(R Z6961 u28 28),Z493,Z493⟩,Z1606,(R u121 Z2961 121),Z5216⟩,⟨⟨(R u65 Z849 65),(R Z7464 u44 44),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u102 Z1957 102),Z3322,(R (R Z6016 u44 44) u68 68)⟩,⟨⟨(R u7 Z1132 7),Z7780,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2342,Z3760,Z6356⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6771 u68 68),(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z1472 u30 30) u61 61),(R u120 Z2703 120),(R (R Z5013 u14 14) u78 78)⟩,⟨⟨(R (R Z623 u5 5) u14 14),(R Z7078 u44 44),(R (R Z623 u5 5) u14 14),(R (R Z623 u5 5) u14 14)⟩,(R Z1656 u128 128),(R u57 Z3033 57),Z5430⟩,⟨⟨(R Z915 u90 90),(R Z7522 u28 28),(R Z915 u90 90),(R Z915 u90 90)⟩,(R u121 Z2115 121),Z3441,Z6104⟩,⟨(R u71 Z1171 71),(R u43 Z2418 43),Z3833,Z6440⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z6818 u68 68),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R (R Z1547 u78 78) u90 90),Z2825,(R (R Z5068 u20 20) u84 84)⟩,⟨⟨(R u7 Z719 7),(R Z7192 u28 28),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1712,Z3107,Z5545⟩,⟨⟨(R u53 Z1038 53),(R (R Z7593 u28 28) u44 44),(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2173,Z3566,Z6204⟩,⟨(R u57 (R u26 Z1245 26) 57),(R u121 Z2547 121),Z3874,Z6532⟩⟩,⟨⟨⟨(R u65 Z424 65),(R Z6867 u68 68),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1586,(R u57 Z2941 57),(R (R Z5122 u20 20) u84 84)⟩,⟨⟨Z758,Z7276,Z758,Z758⟩,(R (R (R (R Z1816 u67 67) u100 100) u103 103) u107 107),(R (R u126 (R Z3210 u118 118) 126) u128 128),(R Z5956 u68 68)⟩,⟨⟨Z1088,(R Z7745 u28 28),Z1088,Z1088⟩,(R (R (R Z2294 u76 76) u100 100) u112 112),Z3707,Z6284⟩,⟨Z1358,(R Z2611 u118 118),(R (R (R (R Z4913 u14 14) u20 20) u78 78) u84 84),Z6620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6720 u68 68),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1392,Z2662,(R (R Z4965 u14 14) u78 78)⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R Z6982 u28 28),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,Z1633,(R u126 (R u121 Z2992 121) 126),Z5271⟩,⟨⟨(R u65 Z856 65),Z7472,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u102 Z1968 102),Z3333,Z6036⟩,⟨⟨(R u7 Z1141 7),(R Z7813 u44 44),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2348,Z3776,Z6368⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6786 u68 68),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1479,(R u53 Z2729 53),(R (R Z5020 u14 14) u78 78)⟩,⟨⟨Z641,(R Z7085 u28 28),Z641,Z641⟩,(R u1 Z1666 1),(R u121 Z3048 121),Z5467⟩,⟨⟨(R (R Z942 u3 3) u20 20),(R Z7528 u28 28),(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,(R u121 Z2128 121),Z3488,Z6144⟩,⟨Z1177,(R (R Z2451 u103 103) u112 112),Z3841,Z6460⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z6845 u28 28) u68 68),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1560,(R Z2850 u56 56),(R (R Z5096 u20 20) u84 84)⟩,⟨⟨(R u7 Z725 7),Z7203,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u102 Z1744 102),(R Z3120 u128 128),Z5580⟩,⟨⟨Z1051,(R Z7628 u44 44),Z1051,Z1051⟩,Z2185,Z3579,Z6224⟩,⟨(R u121 Z1277 121),Z2567,Z3878,(R (R Z6554 u28 28) u44 44)⟩⟩,⟨⟨⟨(R u65 Z431 65),(R Z6881 u68 68),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1591,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5152 u20 20) u84 84)⟩,⟨⟨(R (R (R Z808 u72 72) u78 78) u112 112),(R Z7322 u28 28),(R (R (R Z808 u72 72) u78 78) u112 112),(R (R (R Z808 u72 72) u78 78) u112 112)⟩,(R u36 Z1828 36),(R (R Z3233 u61 61) u64 64),(R Z5968 u68 68)⟩,⟨⟨Z1105,(R Z7751 u28 28),Z1105,Z1105⟩,Z2304,Z3713,Z6300⟩,⟨(R Z1364 u28 28),Z2619,(R (R (R (R Z4920 u14 14) u20 20) u78 78) u84 84),(R Z6638 u44 44)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z6744 u44 44) u68 68),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R (R Z1442 u84 84) u90 90),Z2666,(R (R Z4973 u14 14) u78 78)⟩,⟨⟨(R u12 Z547 12),(R Z6994 u28 28),(R u12 Z547 12),(R u12 Z547 12)⟩,Z1638,(R u57 Z3019 57),Z5287⟩,⟨⟨(R u26 Z882 26),Z7486,(R u26 Z882 26),(R u26 Z882 26)⟩,(R u7 Z1993 7),Z3376,Z6056⟩,⟨⟨(R u7 Z1148 7),(R Z7828 u44 44),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u126 Z2380 126),Z3789,Z6404⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u14 14),(R Z6794 u68 68),(R (R Z268 u5 5) u14 14),(R (R Z268 u5 5) u14 14)⟩,Z1495,(R u53 Z2738 53),(R (R Z5042 u14 14) u78 78)⟩,⟨⟨(R (R Z649 u69 69) u78 78),(R (R Z7133 u28 28) u44 44),(R (R Z649 u69 69) u78 78),(R (R Z649 u69 69) u78 78)⟩,(R u65 Z1692 65),(R Z3069 u107 107),Z5487⟩,⟨⟨Z961,Z7549,Z961,Z961⟩,(R (R Z2157 u44 44) u58 58),Z3519,Z6172⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R u48 (R Z2477 u44 44) 48) u64 64),Z3860,Z6484⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R Z6852 u44 44) u68 68),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1578,Z2869,(R (R Z5102 u20 20) u84 84)⟩,⟨⟨(R u71 Z740 71),(R Z7211 u44 44),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u102 Z1757 102),(R u126 (R u121 Z3157 121) 126),Z5766⟩,⟨⟨(R (R Z1072 u69 69) u117 117),(R Z7689 u28 28),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,(R u43 Z2207 43),Z3596,Z6244⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z2585 u58 58),Z3882,Z6576⟩⟩,⟨⟨⟨(R u26 Z450 26),(R Z6897 u44 44),(R u26 Z450 26),(R u26 Z450 26)⟩,Z1597,(R u121 Z2952 121),(R (R Z5171 u20 20) u84 84)⟩,⟨⟨(R u1 Z814 1),Z7403,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u53 Z1885 53),Z3257,(R Z5984 u68 68)⟩,⟨⟨Z1114,(R (R Z7764 u28 28) u44 44),Z1114,Z1114⟩,Z2313,Z3722,Z6316⟩,⟨Z1373,Z2629,(R (R Z4927 u14 14) u78 78),Z6664⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z6700 u44 44),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1384,Z2645,(R (R Z4936 u14 14) u78 78)⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z6949 u28 28),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,Z1603,(R u121 Z2957 121),(R (R Z5186 u20 20) u84 84)⟩,⟨⟨(R u65 Z843 65),(R Z7446 u28 28),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u104 (R u102 Z1951 102) 104),Z3318,(R Z6004 u68 68)⟩,⟨⟨(R Z1127 u118 118),(R Z7772 u44 44),(R Z1127 u118 118),(R Z1127 u118 118)⟩,Z2334,Z3739,Z6344⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z6760 u44 44) u68 68),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1459,(R u120 Z2693 120),(R (R Z4986 u14 14) u78 78)⟩,⟨⟨Z599,Z7051,Z599,Z599⟩,Z1649,(R u57 (R u43 Z3030 43) 57),Z5423⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z7512 u28 28),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u57 (R u43 Z2086 43) 57),Z3386,Z6080⟩,⟨(R u71 Z1165 71),(R u48 Z2404 48),Z3823,Z6420⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z6803 u68 68),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u126 Z1530 126),(R u62 (R u53 Z2777 53) 62),(R (R Z5056 u14 14) u78 78)⟩,⟨⟨(R u7 Z710 7),Z7156,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u65 Z1701 65),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z5516⟩,⟨⟨(R Z969 u67 67),(R Z7589 u28 28),(R Z969 u67 67),(R Z969 u67 67)⟩,Z2163,Z3547,Z6192⟩,⟨Z1235,(R u121 Z2535 121),Z3866,Z6512⟩⟩,⟨⟨⟨(R u65 Z418 65),(R Z6863 u68 68),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1583,(R u120 (R u104 Z2923 104) 120),(R (R Z5114 u20 20) u84 84)⟩,⟨⟨(R u71 Z749 71),(R Z7254 u28 28),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u43 (R u36 Z1773 36) 43),(R u126 Z3205 126),Z5827⟩,⟨⟨Z1077,(R Z7739 u28 28),Z1077,Z1077⟩,(R (R (R Z2291 u76 76) u107 107) u112 112),Z3653,Z6264⟩,⟨Z1352,Z2602,(R (R (R (R Z4907 u14 14) u20 20) u78 78) u84 84),Z6604⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z6713 u68 68),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,Z1389,Z2658,(R (R Z4958 u14 14) u78 78)⟩,⟨⟨(R u43 (R u12 Z503 12) 43),(R Z6972 u28 28),(R u43 (R u12 Z503 12) 43),(R u43 (R u12 Z503 12) 43)⟩,Z1614,(R u121 Z2962 121),Z5222⟩,⟨⟨(R u65 Z851 65),Z7466,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u104 (R u102 Z1961 102) 104),Z3325,(R Z6020 u68 68)⟩,⟨⟨(R u7 Z1135 7),(R Z7791 u44 44),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2344,Z3762,Z6360⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6772 u68 68),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1475,(R (R Z2716 u84 84) u100 100),(R (R Z5015 u14 14) u78 78)⟩,⟨⟨(R Z625 u5 5),Z7080,(R Z625 u5 5),(R Z625 u5 5)⟩,(R Z1657 u128 128),(R u57 (R u43 Z3034 43) 57),Z5435⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z7523 u28 28),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R u121 Z2117 121),Z3443,Z6112⟩,⟨(R u71 Z1172 71),Z2443,Z3835,Z6448⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z6829 u28 28) u68 68),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1553,(R u53 Z2836 53),(R (R Z5071 u20 20) u84 84)⟩,⟨⟨(R u7 Z720 7),Z7195,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u36 Z1715 36),Z3117,Z5561⟩,⟨⟨(R u53 Z1041 53),(R Z7594 u28 28),(R u53 Z1041 53),(R u53 Z1041 53)⟩,Z2175,Z3568,Z6208⟩,⟨(R u57 Z1248 57),(R u121 Z2548 121),Z3875,(R Z6536 u28 28)⟩⟩,⟨⟨⟨(R u65 Z427 65),(R (R Z6878 u44 44) u68 68),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1588,(R u57 Z2945 57),(R (R Z5125 u20 20) u84 84)⟩,⟨⟨(R u48 (R u12 Z777 12) 48),(R Z7288 u44 44),(R u48 (R u12 Z777 12) 48),(R u48 (R u12 Z777 12) 48)⟩,(R (R (R Z1817 u67 67) u103 103) u107 107),Z3229,(R Z5958 u68 68)⟩,⟨⟨Z1089,(R Z7746 u28 28),Z1089,Z1089⟩,Z2295,Z3708,Z6288⟩,⟨Z1359,(R Z2612 u118 118),(R (R (R (R Z4915 u14 14) u20 20) u78 78) u84 84),Z6624⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z6721 u28 28) u68 68),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1393,Z2663,(R (R Z4966 u14 14) u78 78)⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R Z6988 u44 44),(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,Z1634,(R u126 (R u121 Z2996 121) 126),Z5272⟩,⟨⟨Z859,Z7477,Z859,Z859⟩,(R (R u102 Z1975 102) u118 118),Z3339,Z6040⟩,⟨⟨(R u7 Z1143 7),(R Z7814 u44 44),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u62 (R u48 Z2351 48) 62),Z3778,Z6380⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z6789 u44 44) u68 68),(R Z87 u68 68),(R Z87 u68 68)⟩,Z1481,(R u53 Z2731 53),(R (R Z5030 u14 14) u78 78)⟩,⟨⟨Z644,Z7088,Z644,Z644⟩,(R u1 Z1677 1),(R u121 Z3055 121),Z5468⟩,⟨⟨(R Z943 u3 3),(R Z7529 u28 28),(R Z943 u3 3),(R Z943 u3 3)⟩,(R Z2131 u107 107),Z3498,(R Z6154 u44 44)⟩,⟨Z1182,(R (R (R Z2452 u103 103) u107 107) u112 112),Z3854,Z6464⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z6846 u28 28) u68 68),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1566,(R u120 Z2856 120),(R (R Z5097 u20 20) u84 84)⟩,⟨⟨(R u71 Z733 71),Z7204,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1746,(R Z3123 u128 128),Z5631⟩,⟨⟨Z1054,(R Z7633 u28 28),Z1054,Z1054⟩,Z2186,Z3589,Z6228⟩,⟨(R u121 Z1279 121),Z2576,Z3879,(R Z6560 u28 28)⟩⟩,⟨⟨⟨Z436,(R Z6891 u28 28),Z436,Z436⟩,Z1592,(R u121 Z2949 121),(R (R Z5156 u20 20) u84 84)⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u112 112),(R Z7354 u28 28),(R (R (R Z809 u72 72) u76 76) u112 112),(R (R (R Z809 u72 72) u76 76) u112 112)⟩,(R u36 Z1834 36),(R (R Z3234 u61 61) u64 64),(R Z5972 u68 68)⟩,⟨⟨Z1107,(R Z7752 u28 28),Z1107,Z1107⟩,Z2306,Z3715,Z6304⟩,⟨(R Z1365 u28 28),Z2620,(R (R Z4922 u14 14) u78 78),Z6644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6746 u68 68),(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R (R Z1444 u76 76) u84 84) u90 90),Z2668,(R (R Z4977 u14 14) u78 78)⟩,⟨⟨(R u12 Z548 12),Z7034,(R u12 Z548 12),(R u12 Z548 12)⟩,Z1640,(R u57 Z3020 57),Z5291⟩,⟨⟨(R u26 Z884 26),(R Z7491 u28 28),(R u26 Z884 26),(R u26 Z884 26)⟩,(R u7 Z1995 7),Z3378,Z6060⟩,⟨⟨(R u7 Z1149 7),(R Z7829 u44 44),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u126 (R u102 Z2382 102) 126),Z3801,Z6408⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u14 14) u38 38),(R Z6795 u68 68),(R (R (R Z269 u5 5) u14 14) u38 38),(R (R (R Z269 u5 5) u14 14) u38 38)⟩,Z1496,(R (R u53 Z2740 53) u61 61),(R (R Z5045 u14 14) u78 78)⟩,⟨⟨(R (R Z650 u69 69) u78 78),(R Z7134 u28 28),(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,(R u65 Z1694 65),Z3071,Z5494⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z7562 u44 44),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,(R (R Z2159 u44 44) u58 58),Z3521,Z6176⟩,⟨(R u120 Z1212 120),(R (R u48 (R (R Z2480 u40 40) u44 44) 48) u64 64),Z3861,Z6488⟩⟩,⟨⟨⟨Z387,(R Z6854 u68 68),Z387,Z387⟩,Z1579,(R (R Z2877 u103 103) u117 117),(R (R Z5105 u20 20) u84 84)⟩,⟨⟨(R u71 Z742 71),Z7213,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1758,(R u62 Z3191 62),Z5774⟩,⟨⟨(R (R Z1073 u69 69) u117 117),(R Z7690 u28 28),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,(R (R u43 Z2210 43) u44 44),Z3609,Z6248⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z2586 u58 58),Z3883,Z6580⟩⟩,⟨⟨⟨(R u26 (R u12 Z454 12) 26),Z6899,(R u26 (R u12 Z454 12) 26),(R u26 (R u12 Z454 12) 26)⟩,Z1598,(R u121 Z2953 121),(R (R Z5178 u20 20) u84 84)⟩,⟨⟨(R u1 Z817 1),(R Z7407 u44 44),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u53 Z1888 53),(R Z3258 u128 128),(R Z5988 u68 68)⟩,⟨⟨Z1119,(R (R Z7765 u28 28) u44 44),Z1119,Z1119⟩,(R Z2316 u61 61),Z3724,Z6320⟩,⟨Z1374,Z2631,(R (R Z4929 u14 14) u78 78),Z6668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6704,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1385,Z2646,(R (R Z4952 u14 14) u78 78)⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z6955 u44 44),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,Z1604,(R u121 Z2958 121),(R (R Z5192 u20 20) u84 84)⟩,⟨⟨(R u65 Z845 65),(R (R Z7449 u28 28) u44 44),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u104 (R u102 Z1952 102) 104),Z3320,(R Z6008 u68 68)⟩,⟨⟨(R Z1128 u118 118),Z7774,(R Z1128 u118 118),(R Z1128 u118 118)⟩,Z2336,Z3756,Z6348⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6762 u68 68),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1461,Z2694,(R (R Z4989 u14 14) u78 78)⟩,⟨⟨(R (R Z620 u5 5) u14 14),(R Z7072 u28 28),(R (R Z620 u5 5) u14 14),(R (R Z620 u5 5) u14 14)⟩,(R Z1654 u128 128),(R u57 Z3031 57),Z5425⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z7518 u44 44),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R u57 Z2089 57),Z3388,Z6092⟩,⟨(R u71 Z1167 71),(R u48 (R u43 Z2407 43) 48),Z3824,Z6424⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z6804 u68 68),(R u7 Z314 7),(R u7 Z314 7)⟩,(R u126 Z1535 126),(R u62 (R u53 Z2781 53) 62),(R (R Z5059 u20 20) u84 84)⟩,⟨⟨(R u7 Z713 7),(R Z7167 u44 44),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u65 Z1703 65),Z3105,Z5520⟩,⟨⟨Z1023,(R Z7590 u28 28),Z1023,Z1023⟩,Z2164,Z3563,(R Z6196 u28 28)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R u121 Z2541 121),Z3868,Z6524⟩⟩,⟨⟨⟨(R u65 Z421 65),(R (R Z6865 u44 44) u68 68),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1584,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R Z5117 u20 20) u84 84)⟩,⟨⟨(R u71 Z751 71),(R Z7274 u44 44),(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R (R (R Z1813 u67 67) u100 100) u103 103) u107 107),(R u126 Z3206 126),Z5831⟩,⟨⟨Z1079,(R Z7742 u28 28),Z1079,Z1079⟩,(R (R (R Z2292 u76 76) u100 100) u107 107),Z3656,Z6268⟩,⟨Z1353,(R Z2607 u118 118),(R (R (R (R Z4908 u14 14) u20 20) u78 78) u84 84),Z6608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6717 u68 68),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1390,Z2660,(R (R Z4960 u14 14) u78 78)⟩,⟨⟨Z531,(R Z6978 u44 44),Z531,Z531⟩,(R (R Z1627 u28 28) u30 30),(R u121 Z2963 121),Z5234⟩,⟨⟨(R u65 Z853 65),(R Z7470 u44 44),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u104 (R u102 Z1963 102) 104),Z3326,(R Z6024 u68 68)⟩,⟨⟨(R u7 Z1137 7),(R Z7799 u44 44),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2345,Z3763,(R Z6362 u28 28)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z6783 u28 28) u68 68),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1476,(R u53 Z2722 53),(R (R Z5016 u14 14) u78 78)⟩,⟨⟨Z637,Z7083,Z637,Z637⟩,(R Z1658 u128 128),(R u121 Z3045 121),Z5438⟩,⟨⟨(R (R Z938 u3 3) u20 20),(R Z7524 u28 28),(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,(R u121 Z2119 121),Z3446,Z6124⟩,⟨(R u71 Z1174 71),(R (R (R Z2448 u103 103) u107 107) u112 112),Z3837,Z6452⟩⟩,⟨⟨⟨(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u72 72) u103 103),(R (R Z6842 u28 28) u68 68),(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u72 72) u103 103),(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u72 72) u103 103)⟩,Z1554,(R u53 Z2837 53),(R (R Z5072 u20 20) u84 84)⟩,⟨⟨(R u7 Z722 7),(R Z7198 u44 44),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u36 Z1726 36),(R Z3118 u128 128),Z5565⟩,⟨⟨(R Z1044 u5 5),(R Z7595 u28 28),(R Z1044 u5 5),(R Z1044 u5 5)⟩,Z2177,Z3570,Z6212⟩,⟨(R u121 Z1274 121),(R Z2556 u117 117),Z3876,(R Z6544 u28 28)⟩⟩,⟨⟨⟨(R u65 Z428 65),(R (R Z6879 u44 44) u68 68),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1589,(R u57 Z2946 57),(R (R Z5126 u20 20) u84 84)⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u78 78),Z7305,(R (R (R Z805 u72 72) u76 76) u78 78),(R (R (R Z805 u72 72) u76 76) u78 78)⟩,(R u36 Z1821 36),Z3231,(R Z5960 u68 68)⟩,⟨⟨Z1103,(R Z7748 u28 28),Z1103,Z1103⟩,Z2297,Z3710,Z6292⟩,⟨Z1360,Z2613,(R (R (R (R Z4916 u14 14) u20 20) u78 78) u84 84),Z6628⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6737 u68 68),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1427,Z2664,(R (R Z4969 u14 14) u78 78)⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),Z6990,(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z544 u67 67) u76 76) u107 107)⟩,Z1635,(R u126 (R u121 Z2997 121) 126),Z5275⟩,⟨⟨Z864,(R Z7483 u44 44),Z864,Z864⟩,(R u7 Z1990 7),Z3372,Z6044⟩,⟨⟨(R u7 Z1145 7),Z7815,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u62 Z2354 62),Z3780,Z6392⟩⟩,⟨⟨⟨(R u12 Z152 12),(R Z6790 u68 68),(R u12 Z152 12),(R u12 Z152 12)⟩,Z1484,(R u53 Z2732 53),(R (R Z5034 u14 14) u78 78)⟩,⟨⟨(R (R Z646 u69 69) u78 78),(R Z7097 u28 28),(R (R Z646 u69 69) u78 78),(R (R Z646 u69 69) u78 78)⟩,(R u1 Z1678 1),(R u121 Z3057 121),Z5471⟩,⟨⟨Z954,(R Z7530 u28 28),Z954,Z954⟩,Z2141,Z3501,Z6162⟩,⟨(R Z1203 u20 20),(R (R Z2453 u103 103) u107 107),Z3858,Z6468⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z6848 u68 68),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1574,(R u120 Z2858 120),(R (R Z5100 u20 20) u84 84)⟩,⟨⟨(R u71 Z736 71),(R Z7205 u28 28),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u102 Z1755 102),(R u126 (R u121 Z3151 121) 126),Z5646⟩,⟨⟨Z1060,(R Z7639 u44 44),Z1060,Z1060⟩,Z2187,Z3591,Z6232⟩,⟨(R u121 Z1280 121),(R Z2581 u58 58),Z3880,(R Z6568 u28 28)⟩⟩,⟨⟨⟨Z440,Z6893,Z440,Z440⟩,Z1594,(R u121 Z2950 121),(R (R Z5167 u20 20) u84 84)⟩,⟨⟨(R (R (R (R Z810 u72 72) u76 76) u78 78) u112 112),(R Z7355 u28 28),(R (R (R (R Z810 u72 72) u76 76) u78 78) u112 112),(R (R (R (R Z810 u72 72) u76 76) u78 78) u112 112)⟩,(R (R (R u36 Z1839 36) u40 40) u44 44),(R (R Z3235 u61 61) u64 64),(R Z5976 u68 68)⟩,⟨⟨Z1108,(R Z7753 u28 28),Z1108,Z1108⟩,Z2308,Z3716,Z6308⟩,⟨Z1369,Z2623,(R (R Z4923 u14 14) u78 78),Z6648⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z6749 u68 68),(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1445 u76 76) u84 84),(R u36 Z2669 36),(R (R Z4978 u14 14) u78 78)⟩,⟨⟨(R u12 Z551 12),Z7042,(R u12 Z551 12),(R u12 Z551 12)⟩,Z1643,(R u57 (R u43 Z3021 43) 57),Z5298⟩,⟨⟨(R Z887 u20 20),(R Z7502 u28 28),(R Z887 u20 20),(R Z887 u20 20)⟩,(R u7 Z1996 7),Z3382,Z6068⟩,⟨⟨(R u71 Z1158 71),Z7830,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u126 (R u102 Z2391 102) 126),Z3803,(R Z6410 u28 28)⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u14 14) u38 38),(R (R Z6796 u28 28) u68 68),(R (R (R Z271 u5 5) u14 14) u38 38),(R (R (R Z271 u5 5) u14 14) u38 38)⟩,Z1497,(R (R u53 Z2741 53) u61 61),(R (R Z5046 u14 14) u78 78)⟩,⟨⟨(R Z651 u69 69),Z7145,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u65 Z1695 65),(R (R (R Z3092 u44 44) u58 58) u64 64),Z5498⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z7568 u28 28),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,(R (R Z2160 u44 44) u58 58),Z3524,Z6180⟩,⟨(R u120 Z1217 120),(R u57 (R u53 Z2512 53) 57),Z3862,Z6492⟩⟩,⟨⟨⟨(R u1 Z392 1),(R Z6857 u68 68),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1580,(R u120 (R u104 Z2910 104) 120),(R (R Z5107 u20 20) u84 84)⟩,⟨⟨(R u71 Z745 71),(R Z7217 u28 28),(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z1762 u100 100),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),Z5777⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R (R Z7693 u28 28) u44 44),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,(R (R u43 Z2212 43) u44 44),Z3610,Z6252⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z2589,Z3885,Z6592⟩⟩,⟨⟨⟨(R u26 (R u12 Z456 12) 26),Z6903,(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,Z1600,(R u121 Z2954 121),(R (R Z5181 u20 20) u84 84)⟩,⟨⟨(R u1 Z823 1),Z7409,(R u1 Z823 1),(R u1 Z823 1)⟩,(R (R Z1893 u5 5) u38 38),(R Z3259 u128 128),(R (R Z5992 u28 28) u68 68)⟩,⟨⟨(R Z1124 u118 118),(R Z7766 u28 28),(R Z1124 u118 118),(R Z1124 u118 118)⟩,(R Z2318 u61 61),Z3733,Z6324⟩,⟨Z1375,Z2632,(R (R Z4931 u14 14) u78 78),Z6672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z6708,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1386,Z2647,(R (R Z4953 u14 14) u78 78)⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),Z6957,(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,Z1605,(R u121 Z2960 121),Z5212⟩,⟨⟨(R u65 Z847 65),Z7461,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u104 (R u102 Z1954 102) 104),Z3321,(R (R Z6014 u44 44) u68 68)⟩,⟨⟨Z1129,(R Z7778 u44 44),Z1129,Z1129⟩,Z2339,Z3759,Z6352⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z6769 u28 28) u68 68),(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z1469 u30 30) u61 61),(R u120 Z2697 120),(R (R Z4990 u14 14) u78 78)⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z7075,(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,(R Z1655 u128 128),(R u57 (R u43 Z3032 43) 57),Z5426⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z7520,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R u57 (R u43 Z2095 43) 57),Z3433,Z6100⟩,⟨(R u71 Z1169 71),(R u43 Z2413 43),Z3830,Z6428⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z6808 u28 28) u68 68),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u126 Z1541 126),(R u62 Z2790 62),(R (R Z5065 u20 20) u84 84)⟩,⟨⟨(R u7 Z716 7),(R Z7168 u44 44),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u65 Z1704 65),Z3106,Z5543⟩,⟨⟨(R u53 Z1032 53),(R Z7591 u28 28),(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2171,Z3564,Z6200⟩,⟨(R u57 (R u26 Z1242 26) 57),(R u121 Z2542 121),Z3873,Z6528⟩⟩,⟨⟨⟨(R u65 Z422 65),(R Z6866 u68 68),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1585,(R u57 Z2939 57),(R (R Z5119 u20 20) u84 84)⟩,⟨⟨Z754,Z7275,Z754,Z754⟩,(R (R (R Z1814 u67 67) u100 100) u103 103),(R u126 Z3209 126),Z5837⟩,⟨⟨Z1082,(R (R Z7744 u28 28) u44 44),Z1082,Z1082⟩,(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112),Z3663,Z6272⟩,⟨Z1355,(R Z2608 u118 118),(R (R (R (R Z4911 u14 14) u20 20) u78 78) u84 84),(R Z6614 u44 44)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6719 u68 68),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1391,Z2661,(R (R Z4961 u14 14) u78 78)⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z6980,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u121 Z2964 121),Z5246⟩,⟨⟨(R u65 Z854 65),Z7471,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u104 (R u102 Z1965 102) 104),Z3331,(R Z6028 u68 68)⟩,⟨⟨(R u7 Z1139 7),(R Z7812 u44 44),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2346,Z3775,(R Z6364 u28 28)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6785 u68 68),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1478,(R u53 Z2723 53),(R (R Z5019 u14 14) u78 78)⟩,⟨⟨Z638,Z7084,Z638,Z638⟩,Z1659,(R u121 Z3046 121),Z5442⟩,⟨⟨(R (R Z940 u3 3) u20 20),(R Z7525 u28 28),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,(R u121 Z2126 121),Z3447,Z6138⟩,⟨(R u71 Z1175 71),(R (R (R Z2449 u103 103) u107 107) u112 112),Z3840,(R Z6456 u28 28)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R (R Z6844 u28 28) u44 44) u68 68),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1557,(R u53 Z2839 53),(R (R Z5088 u20 20) u84 84)⟩,⟨⟨(R u7 Z723 7),Z7200,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u102 Z1743 102),(R Z3119 u128 128),Z5579⟩,⟨⟨Z1050,(R Z7596 u28 28),Z1050,Z1050⟩,Z2183,Z3575,(R Z6220 u44 44)⟩,⟨(R u121 Z1276 121),Z2560,Z3877,(R Z6548 u28 28)⟩⟩,⟨⟨⟨(R u65 Z430 65),(R (R Z6880 u44 44) u68 68),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1590,(R u57 Z2947 57),(R (R Z5151 u20 20) u84 84)⟩,⟨⟨(R (R (R (R Z806 u72 72) u76 76) u78 78) u112 112),(R Z7310 u28 28),(R (R (R (R Z806 u72 72) u76 76) u78 78) u112 112),(R (R (R (R Z806 u72 72) u76 76) u78 78) u112 112)⟩,(R u36 Z1822 36),(R (R Z3232 u61 61) u64 64),(R Z5964 u68 68)⟩,⟨⟨Z1104,(R (R Z7750 u28 28) u44 44),Z1104,Z1104⟩,Z2299,Z3712,Z6296⟩,⟨Z1361,Z2617,(R (R (R (R Z4919 u14 14) u20 20) u78 78) u84 84),Z6632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z6738 u28 28) u68 68),(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R (R Z1441 u76 76) u84 84) u90 90),Z2665,(R (R Z4971 u14 14) u78 78)⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R Z6993 u28 28),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,Z1637,Z3018,Z5286⟩,⟨⟨(R u26 Z873 26),(R Z7484 u44 44),(R u26 Z873 26),(R u26 Z873 26)⟩,(R u7 Z1992 7),Z3373,Z6052⟩,⟨⟨(R u7 Z1146 7),(R Z7827 u44 44),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u62 (R u48 Z2360 48) 62),Z3787,Z6400⟩⟩,⟨⟨⟨Z247,(R Z6791 u68 68),Z247,Z247⟩,Z1485,(R u53 Z2735 53),(R (R Z5035 u14 14) u78 78)⟩,⟨⟨(R (R Z647 u69 69) u78 78),Z7107,(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,(R u65 Z1689 65),(R u121 Z3059 121),Z5482⟩,⟨⟨Z958,Z7543,Z958,Z958⟩,Z2143,Z3505,Z6168⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R u48 (R (R Z2475 u40 40) u44 44) 48) u64 64),Z3859,Z6472⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z6849 u68 68),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1577,(R u120 Z2860 120),(R (R Z5101 u20 20) u84 84)⟩,⟨⟨(R u71 Z739 71),Z7207,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u102 Z1756 102),(R u126 (R u121 Z3156 121) 126),Z5762⟩,⟨⟨(R Z1070 u69 69),Z7641,(R Z1070 u69 69),(R Z1070 u69 69)⟩,Z2188,Z3594,Z6236⟩,⟨(R Z1282 u90 90),(R Z2582 u58 58),Z3881,Z6572⟩⟩,⟨⟨⟨(R u26 (R u12 Z443 12) 26),Z6894,(R u26 (R u12 Z443 12) 26),(R u26 (R u12 Z443 12) 26)⟩,Z1595,(R u121 Z2951 121),(R (R Z5170 u20 20) u84 84)⟩,⟨⟨Z811,(R Z7401 u28 28),Z811,Z811⟩,Z1871,Z3254,(R Z5980 u68 68)⟩,⟨⟨Z1113,(R (R Z7763 u28 28) u44 44),Z1113,Z1113⟩,Z2310,Z3719,(R Z6312 u28 28)⟩,⟨Z1372,Z2626,(R (R Z4924 u14 14) u78 78),Z6652⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z6753 u68 68),(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R (R Z1446 u76 76) u84 84) u90 90),(R u36 Z2674 36),(R (R Z4983 u14 14) u78 78)⟩,⟨⟨(R u12 Z557 12),(R Z7043 u28 28),(R u12 Z557 12),(R u12 Z557 12)⟩,Z1644,(R u57 Z3022 57),Z5301⟩,⟨⟨Z897,(R Z7508 u44 44),Z897,Z897⟩,(R u7 Z1997 7),Z3384,Z6072⟩,⟨⟨(R u71 Z1161 71),(R Z7849 u44 44),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2401,Z3805,(R Z6412 u28 28)⟩⟩,⟨⟨⟨(R u102 Z292 102),(R Z6798 u68 68),(R u102 Z292 102),(R u102 Z292 102)⟩,Z1498,(R (R u53 Z2744 53) u61 61),(R (R Z5049 u14 14) u78 78)⟩,⟨⟨Z705,(R Z7148 u44 44),Z705,Z705⟩,(R u65 Z1698 65),(R (R (R Z3093 u28 28) u58 58) u64 64),Z5502⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z7578 u28 28),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,(R Z2161 u58 58),Z3545,Z6184⟩,⟨(R u120 Z1223 120),(R u57 Z2515 57),Z3863,Z6500⟩⟩,⟨⟨⟨(R u1 Z398 1),(R (R Z6859 u44 44) u68 68),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1581,(R u120 Z2911 120),(R (R Z5110 u20 20) u84 84)⟩,⟨⟨(R u71 Z746 71),Z7227,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1765,(R u126 Z3198 126),Z5778⟩,⟨⟨(R (R Z1075 u69 69) u117 117),(R (R Z7737 u28 28) u44 44),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,(R (R (R Z2289 u100 100) u107 107) u112 112),Z3615,(R Z6256 u28 28)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z2590,(R (R (R (R Z4904 u14 14) u20 20) u78 78) u84 84),Z6596⟩⟩,⟨⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),Z6905,(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,Z1601,(R u121 Z2955 121),(R (R Z5182 u20 20) u84 84)⟩,⟨⟨(R u1 Z827 1),(R Z7413 u28 28),(R u1 Z827 1),(R u1 Z827 1)⟩,(R u102 Z1902 102),(R Z3260 u128 128),(R Z5996 u68 68)⟩,⟨⟨(R Z1125 u118 118),(R Z7768 u28 28),(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R Z2320 u61 61),Z3735,Z6328⟩,⟨Z1379,Z2634,(R (R Z4932 u14 14) u78 78),(R Z6690 u44 44)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20014 ok20014)
